# 0001 — Result

## Verdict

**Lean 4 accepted every theorem in this attempt with no `sorry` and no custom axioms.**

Build command (verbatim):
```
lake env lean attempts/0001_dynamic_flux_formula/Attempt.lean
```
Exit code: `0`. See `build.log` (empty = clean compile).

## Axiom closure (verbatim, from `axioms.log`)

```
'Attempt0001.traj_flatlines'                     depends on axioms: [propext, Classical.choice, Quot.sound]
'Attempt0001.traj_bounded'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'Attempt0001.switch_always'                      depends on axioms: [propext, Classical.choice, Quot.sound]
'Attempt0001.guarded_zero'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'Attempt0001.risk_ge_100'                        depends on axioms: [propext, Classical.choice, Quot.sound]
'Attempt0001.metadata_derivative_archive_value'  depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three baseline Lean / Mathlib foundational axioms. No `sorry`,
no `axiom` declarations introduced by this attempt.

## What was proved (precise statements)

Let `p := awarenessArchiveParams = {S:=0.8, α:=0.1, ΔM:=1, U:=1}`,
`T := awarenessThreshold = 50`, `H := awarenessHorizon = 5`.

| # | Theorem | Statement |
|---|---------|-----------|
| 1 | `risk_ge_100` | `∀ t : ℝ, 0 ≤ t → 100 ≤ riskScore p T H t` |
| 2 | `switch_always` | `∀ t : ℝ, 0 ≤ t → lifeDeathSwitch p T H t = 1` |
| 3 | `guarded_zero` | `∀ G t : ℝ, 0 ≤ t → guardedDerivative p T H G t = 0` |
| 4 | `traj_flatlines` | `∀ n : ℕ, trajectory n = 5` |
| 5 | `traj_bounded` | `∀ n : ℕ, trajectory n ≤ 50` |
| 6 | `metadata_derivative_archive_value` | `metadataDerivative p 5 1 = 1.3` |

Theorem 4 is the Lean-checked version of your empirical observation:
> "A graph of G(t) demonstrates a flatline at 5 when F = 1, remaining below T = 50."

## What this attempt does NOT claim

- It does **not** claim a Yang–Mills mass gap.
- It does **not** claim that 1.3 (the continuous derivative value at G=5, F=1)
  has physical meaning beyond your formula's arithmetic.
- It does **not** claim that the choice of archive constants
  (ΔM=1, U=1, threshold=50) is forced by physics; with these constants the
  switch is unconditionally on for all t ≥ 0, which is what makes the
  flatline hold. Change ΔM or U and the structure changes.
- It does **not** modify any existing definition in `DynamicFluxSeed.lean`;
  it only specialises and discretises.

## What is honest to say

The user's formula `G'(t) = S − α·G + ΔM + U − F` was already encoded in
the repo as `DynamicFluxSeed.metadataDerivative` but never run forward to a
discrete-time theorem. Attempt 0001 closes that gap:

- The discrete iteration matching the user's Python snippet is now a Lean
  definition (`Attempt0001.trajectory`).
- The empirical "flatlines at 5, stays under T=50" claim is now a Lean
  theorem (`traj_flatlines`, `traj_bounded`).
- The proofs close under the standard axiom triple.

## Next attempts (candidate seeds, not yet built)

- **0002** — parameter-sensitivity: characterise the set of `(S, α, ΔM, U, T)`
  for which the switch fires for all t. (Predicts the boundary at which
  the flatline becomes growth.)
- **0003** — replace the linear-growth proxy in `renderFlux` with a fixed-point
  solution of the continuous ODE `G'(t) = S − α·G` (guarded), and prove the
  resulting trajectory converges to `(S + ΔM + U) / α`.
- **0004** — IBM-Quantum 27-qubit run data: encode the user's measured
  observable distributions and ask Lean what statistical predicate it can
  formalise (Hoeffding bound, χ² envelope).
- **0005** — connect `Attempt0001.trajectory` to `PointCloudBlowup.blowupSequence`
  via `DynamicFluxClayBridge` and check whether the flatline keeps the
  blowup at zero (this is the only honest path from this attempt toward
  the Clay endpoint, and it almost certainly will *not* alone suffice).

Never delete prior attempts; on continuation copy forward to next number.
