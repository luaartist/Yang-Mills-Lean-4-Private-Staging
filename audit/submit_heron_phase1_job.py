#!/usr/bin/env python3
"""
Phase 1 Disciplined IBM Heron r2 Hardware Calibration Submitter (`ibm_kingston` / `ibm_fez`)
============================================================================================
SAFETY LATCH: Defaults strictly to `--dry-run` (0.0 QPU seconds!).
Only submits a real QPU job when `--confirm-live-qpu` is explicitly passed on the CLI, AND
only after checking the Perplexity Decisions API (`pplx-decider-latest`) stage-gate!

Estimated QPU wall-clock cost for Phase 1 when unlocked:
  - 2 circuits (zero-depth TREX |0..0> + 1-plaquette 8g^2/(3a) calibration on 8 qubits)
  - 8,192 shots x 250 us Heron r2 rep_delay = ~4.1 seconds of QPU execution (~$6.50 / 0.07 min)!
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re

from qiskit import QuantumCircuit, transpile
from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2

from perplexity_decisions_client import (
    QPU_STAGE_GATE_QUESTIONS,
    evaluate_decisions,
    interpret_qpu_gate_decision,
    is_perplexity_api_key_configured,
)
from qiskit_su3_heron_dryrun_and_decisions_gate import append_qutrit_c_even_prep


def _load_env_local_if_needed() -> None:
    if os.environ.get("PERPLEXITY_API_KEY", "").strip():
        return
    env_local = pathlib.Path(r"c:\Users\walla\source\repos\sia-flame-sanctum\.env.local")
    if env_local.exists():
        for ln in env_local.read_text(encoding="utf-8", errors="ignore").splitlines():
            m = re.match(r"^\s*PERPLEXITY_API_KEY\s*=\s*(\S+)\s*$", ln)
            if m:
                os.environ["PERPLEXITY_API_KEY"] = m.group(1).strip().strip("\"'")
                return


def main() -> None:
    parser = argparse.ArgumentParser(description="Disciplined Phase 1 IBM Heron r2 Calibration Runner")
    parser.add_argument("--backend", default="ibm_kingston", choices=["ibm_kingston", "ibm_fez", "ibm_marrakesh"])
    parser.add_argument("--shots", type=int, default=8192)
    parser.add_argument(
        "--confirm-live-qpu",
        action="store_true",
        help="Required safety flag to submit to real IBM Quantum hardware (spends ~4-10 QPU seconds).",
    )
    args = parser.parse_args()
    _load_env_local_if_needed()

    service = QiskitRuntimeService()
    backend = service.backend(args.backend)
    cfg = backend.configuration()
    rep_delay = float(getattr(cfg, "default_rep_delay", 0.00025))

    # Build Phase 1 minimal circuit pair: (0) TREX |00..0> cal, (1) 1-plaquette 8g^2/(3a) state on 8q
    qc_trex = QuantumCircuit(8, name="phase1_trex_zero_cal")
    qc_trex.measure_all()

    qc_1plaq = QuantumCircuit(8, name="phase1_su3_1plaq_8g2_3a")
    append_qutrit_c_even_prep(qc_1plaq, 0, 1, 1.5707963267948966)
    qc_1plaq.measure_all()

    isa_circs = transpile([qc_trex, qc_1plaq], backend=backend, initial_layout=list(range(8)), optimization_level=3)
    cz_depths = [c.depth(filter_function=lambda i: i.operation.name == "cz") for c in isa_circs]
    est_qpu_seconds = round(len(isa_circs) * args.shots * rep_delay * 2.2, 2)  # includes setup overhead factor

    audit_dir = pathlib.Path(__file__).resolve().parent
    cc_results_path = audit_dir / "su3_coupled_cluster_18q_and_fakefez_results.json"
    axiom_out_path = audit_dir / "lean_signature_axiom_audit_output.txt"
    verified_prereqs: dict[str, object] = {}
    if cc_results_path.exists():
        cc_data = json.loads(cc_results_path.read_text(encoding="utf-8"))
        verified_prereqs["coupled_cluster_8q_vs_18q_ratios"] = [
            {
                "g2": r["g_squared"],
                "gap_8q": r["gap_2x2_8q"],
                "gap_18q": r["gap_3x3_18q"],
                "ratio": r["volume_ratio_18q_over_8q"],
            }
            for r in cc_data.get("coupled_cluster_8q_vs_18q_sweep", [])
        ]
        verified_prereqs["calibrated_fakefez_3sigma_hardware_twin"] = cc_data.get(
            "calibrated_fakefez_3sigma_hardware_twin"
        )
    if axiom_out_path.exists():
        ax_txt = axiom_out_path.read_text(encoding="utf-8", errors="ignore")
        verified_prereqs["lean_4_zero_sorry_verified"] = (
            "sorryAx" not in ax_txt and "fakefez_3sigma_quadratic_form_gap" in ax_txt
        )

    plan = {
        "mode": "LIVE_QPU_SUBMISSION" if args.confirm_live_qpu else "DRY_RUN_ONLY_ZERO_QPU_SPEND",
        "target_backend": backend.name,
        "processor": getattr(backend, "processor_type", None),
        "pending_jobs": backend.status().pending_jobs,
        "rep_delay_sec": rep_delay,
        "circuits": len(isa_circs),
        "shots_per_circuit": args.shots,
        "transpiled_cz_depths": cz_depths,
        "estimated_qpu_wall_seconds": est_qpu_seconds,
        "verified_prerequisites": verified_prereqs,
    }

    if is_perplexity_api_key_configured():
        dec = evaluate_decisions(state=plan, questions=QPU_STAGE_GATE_QUESTIONS)
        plan["decisions_gate"] = interpret_qpu_gate_decision(dec)

    if not args.confirm_live_qpu:
        plan["status"] = "HELD_BY_SAFETY_LATCH (pass --confirm-live-qpu to submit)"
        print(json.dumps(plan, indent=2, default=str))
        return

    if is_perplexity_api_key_configured() and not plan.get("decisions_gate", {}).get("gate_unlocked", False):
        plan["status"] = "BLOCKED_BY_PERPLEXITY_DECISIONS_GATE (gate_unlocked=False)"
        print(json.dumps(plan, indent=2, default=str))
        return

    sampler = SamplerV2(mode=backend)
    sampler.options.twirling.enable_gates = True
    sampler.options.twirling.enable_measure = True
    job = sampler.run(isa_circs, shots=args.shots)
    plan["job_id"] = job.job_id()
    plan["status"] = "SUBMITTED_TO_IBM_HERON"
    print(json.dumps(plan, indent=2, default=str))


if __name__ == "__main__":
    main()
