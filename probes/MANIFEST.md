# Wilson RP Probe Provenance Log

This directory contains **read-only research probes** for Wilson Reflection
Positivity (Route A: Osterwalder–Seiler factorization). Probes are NOT part of
the main `lake build` graph — they are executed standalone via:

```bash
lake env lean probes/attempts/<Probe>.lean
```

## Discipline

* **Every probe is saved**, success or failure — provenance protects against
  losing partial work.
* On **failure**, copy the file to `probes/errors/<Probe>_<date>.lean`,
  capture the compiler output verbatim in `probes/errors/<Probe>_<date>.err`,
  then escalate to the `yang-mills-proof-verifier` subagent for diagnosis
  written to `probes/diagnoses/<Probe>_<date>.md`.
* **Do not give up.** If a probe fails, check:
  1. Existing warnings/hooks in `WarningPuzzleBench.lean` and friends — the
     fix may already exist as a connected endpoint we forgot.
  2. Prior Lean attempts in `external_repos/` (especially `pphi2-main`,
     `OSreconstruction-1-main`, `QFTFramework-main`).
  3. `Studyformulae/`, `addons/`, and the worktree dirties — partial work
     may already be staged.
  4. Confirm with the project lead before discarding any hypothesis.

## Status table

| Probe | Purpose | Status | Last error |
|---|---|---|---|
| `BridgeLinkSetProbe` | Define bridge-link `Finset`, prove nonempty + disjoint from positive half | ✅ green | — (hand-built `Fintype` for `FiniteTorus4`/`LatticeDirection`/`LatticeLink` since structures derive only `DecidableEq`) |
| `FubiniSplitProbe` | Use `MeasurableEquiv.sumPiEquivProdPi` to split `∫ over LinkField L` as `∫ bridge ∫ rest` | ✅ green (2 intentional `sorry`s on proof bodies, signatures elaborate) | — (pushforward + Fubini iterated integral type-check) |
| `SquaredModulusProbe` | Prove `∫ |g|² dμ ≥ 0` for the post-bridge-integration function shape | ✅ green (only style warnings) | — (`integral_nonneg ∘ sq_nonneg` for both ℝ- and ℂ-valued shapes) |
| `BridgePlaquetteSetProbe` | Classify plaquettes into four candidate classes (Bridge / Pos / Neg / ZeroTimeSpatial) | ✅ green | — **FINDING**: `ZeroTimeSpatial` is provably nonempty for all `L ≥ 1` and disjoint from bridge plaquettes. Brainstorm Step 1's three-class split (`S = S₊ + S_bridge + θ(S₊)`) is **incomplete as stated** — fourth class exists |
| `BridgePlaquetteSetProbe_AbsorbVariant` | Test absorb mitigation: extend `IsBridgePlaquette` to include `time = 0` plaquettes | ✅ green with 1 intentional `sorry` | — **SECOND FINDING**: absorb-variant cleanly partitions the lower reflection plane, but the periodic lattice has a **second reflection plane at `time = L/2`**. The `sorry` at L158 marks the `k = L/2` upper-bridge gap as a known structural concern |
| `ThetaLinkLiftProbe` | Lift `θ` to `LinkField L` with SU(3) inverse on temporal links; prove involutivity + measurability | ✅ green (sub-goals 1–4 fully proved; sub-goal 5 measure-preservation stated with `sorry`). **Sub-goals 1–4 promoted to source** at `src/YangMills/WilsonThetaLift.lean` (WILSONRP-0002 Stage A, tag `wilsonrp-0002a-theta-lift-equiv`). Sub-goal 5 remains as Stage B obligation. | — (uses `reflected_involutive` + `inv_inv` + `measurable_pi_apply`/`Measurable.inv`) |
| `OSReflectionPositivityAxiomProbe` | Postulate OS-RP as axiom overlay; classify pass/break and catalog literature fillers | ✅ green | — **VERDICT**: PASS GREEN, axiom does NOT override constructive probes; fillers catalog'd (Seiler 1982 Lemma 3.1; Osterwalder–Seiler 1978; Driver 1989) |

## Outcome

**Route A has a clear path with two known structural concerns surfaced and contained.**  All seven probes elaborate without unintended type errors.

### Original three preflight probes (still green)
* `BridgeLinkSetProbe` — bridge-link `Finset` is well-formed, nonempty for
  `0 < L`, disjoint from strictly-positive-time links.
* `FubiniSplitProbe` — `MeasurableEquiv.sumPiEquivProdPi ∘
  MeasurableEquiv.piCongrLeft ∘ Equiv.sumCompl` composes to give
  `LinkField L ≃ᵐ BridgeField L × RestField L`; the pushforward and Fubini
  iterated-integral signatures both elaborate (proof bodies left as `sorry`
  pending real WilsonRP module).
* `SquaredModulusProbe` — `∫ ‖g‖² dμ ≥ 0` is a one-liner via
  `MeasureTheory.integral_nonneg`, both for ℝ- and ℂ-valued post-bridge
  functions.

### Brainstorm verification probes (4, 4b, 5, 5b) — findings

* **Probe 4 finding**: brainstorm Step 1's three-class plaquette split
  (`S = S₊ + S_bridge + θ(S₊)`) is **incomplete as stated**.  The
  `ZeroTimeSpatial` class (purely spatial plaquettes based on `time = 0`) is
  provably nonempty and disjoint from bridge plaquettes for all `L ≥ 1`.

* **Probe 4b finding**: the absorb-mitigation (extend `IsBridgePlaquette` to
  include all `time = 0` plaquettes) gives a clean three-class partition for
  the **lower** reflection plane, but the periodic lattice has a **second
  reflection plane at `time = L/2`**.  The intentional `sorry` at
  `BridgePlaquetteSetProbe_AbsorbVariant.lean:158` marks the `k = L/2`
  upper-bridge gap.  Mitigation will need to either (a) double-extend bridge
  to cover both `time = 0` AND `time = L/2`, OR (b) restrict to lattices
  where `L/2` does not coincide with a plaquette basepoint (e.g., odd `L`).

* **Probe 5 finding**: the θ-lift `θLift` with SU(3) inverse on temporal
  links is **provably involutive and measurable** (sub-goals 1–4 green).
  Sub-goal 5 (measure-preservation) is stated as
  `θLift_measure_preserving_OBLIGATION` with `sorry`; the path forward is
  `MEASURE-0001`'s right-invariance + `Measure.pi` reindexing via the
  `LatticeLink.reflected` bijection.

* **Probe 5b finding**: postulating OS-RP as a black-box axiom **does NOT
  override or invalidate** the constructive probes (4 + 5).  Axiom and
  probes coexist as safety net + scaffold.  Filler catalog: Seiler (1982)
  Lemma 3.1 for SU(N) Haar inv-invariance; Osterwalder–Seiler (1978) for
  bridge factorization; Driver (1989) for full lattice OS gluing.  All
  fillers are valid `axiom`-style escape hatches if the constructive route
  hits a wall.

### Fallback formula hook

The user's `G'(t) = S - α(G(t)) + ΔM + U - F` master equation (from
`/mnt/doscratch/Work/AMD_COMPETITION_MVP/torchlean4physics_128_study_2G_internal/gauss_render_archive/AwarenessEnabledMetadataIntegrity System.txt`)
is a **conceptual hook** for absorb-style mitigations: `F` acts as a
threshold halt-switch that absorbs runaway growth.  If the four-class
plaquette partition becomes intractable, the `F`-controlled absorption
pattern suggests treating `time = 0` AND `time = L/2` spatial slices as
"controlled-absorption" pieces of `S_bridge`.  **Not used directly in any
Lean proof**; logged here as a back-pocket formal-modeling inspiration.

**Next milestone**: open `src/YangMills/WilsonReflectionPositivity.lean`
documenting **both** RP conventions in the header (per user choice),
mirroring the seven-probe structure into 8–14 named lemmas.  Address the
`time = L/2` upper-bridge concern explicitly in the file's preamble.

## Outstanding diagnostic queue

* **CONCERN-PLAQ-4CLASS** = `WILSONRP-0001` (✅ CLOSED at tag
  `wilsonrp-0001-bridge-extended`): bridge classification on `ZMod L` lives
  in `src/YangMills/WilsonBridgeSet.lean` with `IsBridgeTime t := t = -t`,
  `IsPositiveBulkTime`/`IsNegativeBulkTime` using `2 * t.val < L` (parity
  clean), and the exhaustive coverage theorem `time_classification_covers`.
  Bundled `LatticeLink.reflectedEquiv` is ready for WILSONRP-0002 B3.
  Verifier (yang-mills-proof-verifier) audit: PASS, no mandatory fixes.
  Probe `BridgePlaquetteSetProbe_AbsorbVariant.lean` now carries an
  addendum `WilsonRPProbe.BridgePlaquetteAbsorb.Closure` that re-runs
  the coverage test against the source API (`source_partition_covers`)
  with **no sorries** — concrete validation of WILSONRP-0001. The
  original `sorry` in the historical `absorb_partition_covers` is
  retained on purpose as a documented witness to the original gap.
* **CONCERN-THETA-MUPRES** = `WILSONRP-0002` (Stage 2A ✅ CLOSED, Stage 2B active):
  Stage 2A (B1–B3) closed at tag `wilsonrp-0002a-theta-lift-equiv`:
  `θLift`, `θLift_involutive`, `θLift_measurable`, `θLiftEquiv` promoted
  to source at `src/YangMills/WilsonThetaLift.lean`.  Verifier audit:
  **PASS WITH DISTINCTION**, no mandatory fixes. Stage 2B (B4–B7,
  measure-preservation under product Haar) remains: path forward is
  `MEASURE-0001` right-invariance + an `invInvariant` field on
  `SU3HaarMeasureData` + `MeasureTheory.measurePreserving_piCongrLeft`.
  See `docs/WILSON_RP_ROADMAP.md §1`.

## Preflight decisions locked

| # | Decision | Value |
|---|---|---|
| 1 | Concrete `H` | `LinkField L → ℝ` (real cylinder functions; upgrade to L² later) |
| 2 | Inner product carrier | Real subspace, real inner product `∫ f * g dμ` |
| 3 | Bridge-link set | `IsBridgeLink e := e.direction = .time ∧ IsBridgeTime e.source.time` where `IsBridgeTime t := t = -t`. Covers `t = 0` (always) and `t = L/2` (when `L` even). See `WilsonBridgeSet.lean`, WILSONRP-0001. |
| 4 | Partition function | Probability measure (`su3OptionAHaarMeasureData.probability`) |
| 5 | β sign | `wilsonPlaquetteTerm β U p μ ν = -β * (plaquetteTrace).re`; Boltzmann weight `exp(-S) = exp(β · Σ Re tr U_P)`; β > 0 |
| 6 | Plaquette trace | `Re tr U_P` (standard Wilson; sign is folded into β convention above) |
| 7 | Observable algebra | Linear combinations of cylinder functions only (not products) |

## Honest unknowns resolved (preflight)

| # | Question | Answer |
|---|---|---|
| 1 | Fubini decomposition shape | `MeasurableEquiv.sumPiEquivProdPi` + `measurePreserving_sumPiEquivProdPi` (`Mathlib/MeasureTheory/Constructions/Pi.lean:775–789`) + `integral_prod` (`Mathlib/MeasureTheory/Integral/Prod.lean:494`) |
| 2 | L² inner product API | `L2.innerProductSpace : InnerProductSpace 𝕜 (α →₂[μ] E)` with `inner_def : ⟪f, g⟫ = ∫ a, ⟪f a, g a⟫ ∂μ` (`Mathlib/MeasureTheory/Function/L2Space.lean:138, 191`). Takes a `Measure μ` (not `MeasureSpace`). |
| 3 | `SU3HaarMeasureData.measureSpace.volume` universe match | _to be verified by `FubiniSplitProbe` — concrete construction call site_ |
