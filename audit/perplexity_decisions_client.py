#!/usr/bin/env python3
"""
Perplexity Decisions API Client (`POST https://api.perplexity.ai/v1/decisions`)
===============================================================================
Structured probabilistic classification (`noul`), routing (`choice`), and rubric
scoring (`score`) via `pplx-decider-latest` over `httpx`.

Security & Protocol Invariants:
  - Resolves `PERPLEXITY_API_KEY` strictly from the environment; never logs,
    prints, or serializes the secret.
  - Sends `Authorization: Bearer <key>` to `https://api.perplexity.ai/v1/decisions`
    (no trailing slash, never `x-api-key`).
  - Sets `model: "pplx-decider-latest"` and a 30.0s client timeout.
  - Checks HTTP status (`raise_for_status()`) BEFORE parsing JSON (404/405 have
    empty bodies; 504 can return HTML; 429 surfaces `Retry-After`).
  - Captures `x-request-id` when present (absent on 401, 404, 504).
"""

from __future__ import annotations

import logging
import os
from dataclasses import dataclass
from typing import Any, Dict, Mapping, Optional

import httpx

logger = logging.getLogger(__name__)

DECISIONS_ENDPOINT = "https://api.perplexity.ai/v1/decisions"
DEFAULT_DECIDER_MODEL = "pplx-decider-latest"
DEFAULT_TIMEOUT_SECONDS = 30.0


class DecisionsConfigError(RuntimeError):
    """Raised when PERPLEXITY_API_KEY is missing or request validation fails."""


class DecisionsAPIError(RuntimeError):
    """Raised on non-2xx HTTP responses from the Perplexity Decisions API."""

    def __init__(
        self,
        status_code: int,
        message: str,
        request_id: Optional[str] = None,
        retry_after: Optional[str] = None,
    ) -> None:
        super().__init__(message)
        self.status_code = status_code
        self.request_id = request_id
        self.retry_after = retry_after


@dataclass(frozen=True)
class DecisionsResult:
    status_code: int
    model: str
    answers: Dict[str, Dict[str, Any]]
    input_tokens: int
    output_tokens: int
    request_id: Optional[str]


def is_perplexity_api_key_configured(env: Optional[Mapping[str, str]] = None) -> bool:
    source = env if env is not None else os.environ
    val = source.get("PERPLEXITY_API_KEY", "").strip()
    return len(val) > 0


def _validate_questions(questions: Mapping[str, Mapping[str, Any]]) -> None:
    if not (1 <= len(questions) <= 128):
        raise DecisionsConfigError(f"questions must contain 1..128 entries, got {len(questions)}.")
    for name, q in questions.items():
        q_type = q.get("type")
        if q_type not in ("noul", "choice", "score", "locate"):
            raise DecisionsConfigError(f"Question '{name}' has unsupported type '{q_type}'.")
        if q_type == "noul":
            if not q.get("instructions") and not q.get("criteria"):
                raise DecisionsConfigError(f"noul question '{name}' requires instructions, criteria, or both.")
        elif q_type == "choice":
            crit = q.get("criteria")
            if not isinstance(crit, Mapping) or not (1 <= len(crit) <= 255):
                raise DecisionsConfigError(f"choice question '{name}' requires criteria mapping 1..255 options.")
        elif q_type == "score":
            crit = q.get("criteria")
            if not isinstance(crit, list) or not (2 <= len(crit) <= 10):
                raise DecisionsConfigError(f"score question '{name}' requires criteria list of 2..10 levels.")


def evaluate_decisions(
    state: Any,
    questions: Mapping[str, Mapping[str, Any]],
    *,
    model: str = DEFAULT_DECIDER_MODEL,
    timeout_seconds: float = DEFAULT_TIMEOUT_SECONDS,
    transport: Optional[httpx.BaseTransport] = None,
    env: Optional[Mapping[str, str]] = None,
) -> DecisionsResult:
    """Send a structured Decisions API request and return typed probability answers."""
    source = env if env is not None else os.environ
    api_key = source.get("PERPLEXITY_API_KEY", "").strip()
    if not api_key:
        raise DecisionsConfigError(
            "PERPLEXITY_API_KEY is not set in the environment. "
            "Create a key in https://console.perplexity.ai and export PERPLEXITY_API_KEY in your terminal."
        )
    if not model or not model.strip():
        raise DecisionsConfigError("model must be non-empty (default: 'pplx-decider-latest').")

    _validate_questions(questions)

    payload = {
        "model": model,
        "state": state,
        "questions": dict(questions),
    }

    with httpx.Client(timeout=timeout_seconds, transport=transport) as client:
        response = client.post(
            DECISIONS_ENDPOINT,
            headers={
                "Authorization": f"Bearer {api_key}",
                "Content-Type": "application/json",
            },
            json=payload,
        )

    request_id = response.headers.get("x-request-id")
    retry_after = response.headers.get("retry-after")
    logger.info(
        "Perplexity Decisions API HTTP %s (x-request-id=%s)",
        response.status_code,
        request_id or "absent",
    )

    try:
        response.raise_for_status()
    except httpx.HTTPStatusError as exc:
        status = response.status_code
        if status == 401:
            detail = "401 Unauthorized: check PERPLEXITY_API_KEY in https://console.perplexity.ai."
        elif status == 429:
            detail = f"429 Rate Limited (Retry-After={retry_after or 'unspecified'})."
        elif status in (404, 405):
            detail = f"{status} error with empty body (verify exact POST {DECISIONS_ENDPOINT} URL)."
        elif status == 504:
            detail = "504 Gateway Timeout (upstream returned timeout/HTML; check state/image tile size)."
        else:
            snippet = response.text[:240] if response.text else ""
            detail = f"HTTP {status}: {snippet}"
        raise DecisionsAPIError(
            status_code=status,
            message=detail,
            request_id=request_id,
            retry_after=retry_after,
        ) from exc

    body = response.json()
    usage = body.get("usage") or {}
    return DecisionsResult(
        status_code=response.status_code,
        model=str(body.get("model", model)),
        answers=dict(body.get("answers") or {}),
        input_tokens=int(usage.get("input_tokens", 0)),
        output_tokens=int(usage.get("output_tokens", 0)),
        request_id=request_id,
    )


QPU_STAGE_GATE_QUESTIONS: Dict[str, Dict[str, Any]] = {
    "approve_qpu_calibration_spend": {
        "type": "noul",
        "instructions": (
            "Should this SU(3) lattice & Qiskit Aer dry-run checkpoint be approved to spend "
            "Phase 1 IBM Heron QPU calibration minutes?"
        ),
        "criteria": {
            "true": (
                "Electric-only 8*g^2/(3*a) calibration passes (< 3% error after |11> post-selection), "
                "CZ depth is under 80, QWC Pauli grouping is active, and volume scaling is O(L^0) without "
                "unmitigated global-CI Fock starvation."
            ),
            "false": (
                "Calibration error exceeds 3%, circuit depth exceeds 80 CZ layers, or the run relies on "
                "unmitigated weak-coupling global-CI Fock starvation that grows with sqrt(V)."
            ),
        },
    },
    "execution_route": {
        "type": "choice",
        "instructions": "Which execution lane should handle this checkpoint next?",
        "criteria": {
            "submit_heron_phase1": "Ready for 4-to-8 qubit IBM Heron r2 calibration with TREX + Pauli twirling.",
            "submit_heron_phase2_18q": "Phase 1 already calibrated; ready for 18-qubit 3x3 head-to-head Gram/Hamiltonian batch.",
            "refactor_to_coupled_cluster": "Exhibits global-CI sqrt(V)/g^2 vacuum starvation; switch to size-extensive coupled-cluster or 4D GEVP before QPU spend.",
            "hold_for_local_debugging": "Failed electric calibration, excessive CZ depth, or missing formal bounds.",
        },
    },
    "readiness_level": {
        "type": "score",
        "instructions": "Rate the formal and hardware readiness of this checkpoint.",
        "criteria": [
            "Exploratory concept without calibration or formal proof",
            "Synthetic benchmark only (no SU(3) Haar/qutrit calibration)",
            "Classical SU(3) calibration passed, but vacuum or circuit not hardware-ready",
            "Lean 4 conditional bridge + local Qiskit Aer noisy |11>-filtered dry run passed",
            "Full hardware-ready package: Lean 4 zero-sorry bounds + shallow QWC Heron circuit + O(L^0) scaling",
        ],
    },
}


def interpret_qpu_gate_decision(result: DecisionsResult) -> Dict[str, Any]:
    """Apply explicit threshold margins (allowing ~0.03 margin for decider variance)."""
    p_approve = float(result.answers["approve_qpu_calibration_spend"]["noul"])
    route_ans = result.answers["execution_route"]
    score_ans = result.answers["readiness_level"]
    expected_score = float(score_ans["score"])
    chosen_route = str(route_ans["choice"])

    # Require >= 0.72 approval probability AND >= 2.75 readiness score to unlock QPU spend
    gate_unlocked = (
        p_approve >= 0.72
        and expected_score >= 2.75
        and chosen_route in ("submit_heron_phase1", "submit_heron_phase2_18q")
    )
    return {
        "gate_unlocked": gate_unlocked,
        "approve_probability": round(p_approve, 4),
        "approval_threshold": 0.72,
        "recommended_route": chosen_route,
        "route_confidence": round(float(route_ans.get("confidence", 0.0)), 4),
        "readiness_score_0_to_4": round(expected_score, 4),
        "readiness_threshold": 2.75,
        "input_tokens": result.input_tokens,
        "request_id": result.request_id,
    }
