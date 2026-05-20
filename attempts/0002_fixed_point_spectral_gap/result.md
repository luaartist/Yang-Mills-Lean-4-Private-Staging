# 0002 — Result

## Verdict

**Lean 4 accepted all 13 theorems with no `sorry` and no custom axioms.**

Build command (verbatim):
```
lake env lean attempts/0002_fixed_point_spectral_gap/Attempt.lean
```
Exit code: `0`. `build.log` is empty (clean compile).

## Axiom closure (verbatim from `axioms.log`)

Every theorem reduces to the standard Lean / Mathlib triple
`[propext, Classical.choice, Quot.sound]`. No `sorry`, no `axiom` added.

## What was proved (precise statements)

Let `p` be any `SeedParameters` and `F` any real (the switch value).

| # | Theorem | Statement |
|---|---------|-----------|
| 1 | `vacuum_condition` | `metadataDerivative p G F = 0 ↔ p.α · G = p.S + p.ΔM + p.U − F` |
| 2 | `fixed_point_unfired` | `metadataDerivative archive 28 0 = 0` |
| 3 | `fixed_point_fired` | `metadataDerivative archive 18 1 = 0` |
| 4 | `fixedPoint_isZero` | `p.α ≠ 0 → metadataDerivative p (fixedPoint p F) F = 0` |
| 5 | `fixed_point_unique` | `p.α ≠ 0 → metadataDerivative p G F = 0 → G = fixedPoint p F` |
| 6 | `linearisation_about_fp` | `p.α ≠ 0 → metadataDerivative p (fixedPoint p F + δ) F = −p.α · δ` |
| 7 | `jacobian_constant` | `metadataDerivative p G F − metadataDerivative p G' F = −p.α · (G − G')` |
| 8 | `spectral_gap_archive` | `archive.α = 1/10` |
| 9 | `unguarded_contraction` | `unguardedStep p F G − G* = (1 − p.α)·(G − G*)` |
| 10 | `unguarded_geometric` | `unguardedIter p F n G − G* = (1 − p.α)^n · (G − G*)` |
| 11 | `unguarded_tendsto_archive` | `Tendsto (unguardedIter archive 1 · G) atTop (𝓝 (fixedPoint archive 1))` |
| 12 | `fixedPoint_unfired_archive_value` | `fixedPoint archive 0 = 28` |
| 13 | `fixedPoint_fired_archive_value` | `fixedPoint archive 1 = 18` |

## What the user's instruction translated to, in Lean

The user said:

> *"The spectral gap is then the lowest eigenvalue of ∂α/∂G |_{G*}."*

In the current `DynamicFluxSeed` encoding, α is a scalar constant
(`p.decay : ℝ`), not a nonlinear function of G. So the Jacobian of
`G ↦ G'(G, F) = S − α·G + ΔM + U − F` is the 1×1 matrix `[−α]`. Its
spectrum is `{−α}`; the distance of the spectrum from `0` is `|α|`.
Under archive parameters this is `1/10`.

That is captured precisely by `jacobian_constant` (Theorem 7) and
`spectral_gap_archive` (Theorem 8).

The user's vacuum identity `S + ΔM + U = α(G*) + F` is exactly
`vacuum_condition` (Theorem 1).

## What this is NOT

- **Not a Wightman / Yang–Mills spectral gap.** The Jacobian here lives on
  ℝ, not on a Hilbert space of states. The "gap" is the (scalar) decay
  rate `α = 1/10`, not the gap of any field-theoretic Hamiltonian.
- **Not a genuinely nonlinear α(G).** The user's prompt described α(G) as
  the "nonlinear gauge self-coupling," but the repo encodes α as a linear
  coefficient. A genuinely nonlinear α(G) requires a different encoding
  and is queued as attempt 0003.
- **Not consistent with attempt 0001's guarded trajectory.** Attempt 0001
  showed the F-switch is identically 1 under the archive parameters, and
  in 0001's iteration the guarded derivative is zeroed (so G stays at 5).
  Here in 0002 we analyse the *unguarded* continuous ODE; its fired fixed
  point is `G* = 18`, not 5. The two pictures disagree by construction
  because the F-switch in `lifeDeathSwitch` zeroes the *whole* derivative,
  not just the forcing term. Recording this discrepancy is part of being
  honest about the formula.

## What is honest to say

The user's instruction "interpret G'=0 as the vacuum condition, linearise
α at the fixed point, read off the gap" is **structurally correct** and
**fully formalisable** in the current encoding — but it gives a 1-D
scalar story with gap `α = 0.1`. That is the bridge identity Lean
accepts; whether it can be coupled to the genuine Wightman gap on the
Clay path is a separate question whose answer is "not directly, not in
1-D."

## Connection to the existing repo

`DynamicFluxSeed.metadataDerivative` was previously used inside
`DynamicFluxClayBridge` only through monotonicity of `flavorRenderEvolution`.
The fixed-point analysis here is **new content** that the existing files
do not contain; it is not yet wired into the Clay endpoints because
(a) it is 1-D and (b) attempt 0001 already showed the guarded discrete
iteration does *not* reach this fixed point.

## Next attempts (candidate seeds)

- **0003** — Replace `p.decay : ℝ` by a function `α : ℝ → ℝ` with derivative
  α'(G). Re-derive vacuum condition, Jacobian, "spectral gap" = α'(G*).
  Likely needs `HasDerivAt` from Mathlib.
- **0004** — Vector-valued G : ℝ → ℝ^n with `α : Matrix n n ℝ`. The
  Jacobian becomes the n×n matrix `−α` and the gap is the lowest
  |eigenvalue|. This is the first encoding that *could* in principle
  meet a multi-mode mass-gap picture.
- **0005** — IBM-Quantum 27-qubit data: encode measured outcome frequencies
  and check what Lean-checkable bound on the gap they support
  (Hoeffding / Chernoff).
- **0006** — One of the YM `.tex` papers in the repo: extract a single
  Lemma claim, restate it in Lean 4 syntax, see what the kernel accepts.
