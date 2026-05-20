# 0005 — Result (Cartan / log route)

## Verdict

**Lean 4 accepted all 8 theorems with no `sorry` and no custom axioms.**
Axiom closure (verbatim from `axioms.log`): `[propext, Classical.choice, Quot.sound]` on every theorem.

Build: `lake env lean attempts/0005_cartan_flux_gap/Attempt.lean` → exit 0, `build.log` empty.

## What was proved

| # | Theorem | Statement (informal) |
|---|---------|----------------------|
| 1 | `cartan_vacuum_condition` | `cartanFluxDeriv α s H = 0 ↔ α·H = s` |
| 2 | `cartan_jacobian_constant` | `cartanFluxDeriv α s H − cartanFluxDeriv α s H' = −α·(H − H')` |
| 3 | `cartan_linearisation_about_fp` | `α·H* = s → cartanFluxDeriv α s (H* + δ) = −α·δ` |
| 4 | `archiveCartanAlpha_mulVec` | `(archiveCartanAlpha · δ) i = (1/10) · δ i` |
| 5 | `archive_cartan_quadratic_lower_bound` | **`(1/10) · Σ δᵢ² ≤ Σ δᵢ · (α·δ)ᵢ`** on Cartan |
| 6 | `archive_cartan_gap_exists` | `∃ Δ > 0, Δ · Σ δᵢ² ≤ Σ δᵢ · (α·δ)ᵢ` |
| 7 | `archive_cartan_gap_value` | `(1/10 : ℝ) = 0.1` (numeric bridge to 0002 / 0004) |
| 8 | `cartan_to_torus_angle_type_eq` | `CartanVec = (Fin 2 → ℝ)` (type identification with repo `TorusAngle`) |

## What the user's Step 2 ("Cartan / log route") translated to

The SU(3) Cartan subalgebra has dimension 2 (rank of SU(3)). Picking the
Gell-Mann-orthonormal basis `{iλ₃, iλ₈}`, the Killing form restricted to the
Cartan is the 2×2 identity. The archive instance `archiveCartanAlpha = diag(0.1, 0.1)`
is therefore the smallest honest gauge-algebra lift of attempts 0002 / 0004:

- Domain is the *actual SU(3) Cartan dimension*, not a generic ℝⁿ.
- Domain is *defeq* to the repo's `MassGapB4DVortex.TorusAngle`, the input
  type of `SU3.diagonalTorus` (the Cartan exponential).
- Gap value `Δ = 0.1` matches both prior attempts.

## Research scoop summary

Reused (by type identification, no code import needed):
- `MassGapB4DVortex.TorusAngle = Fin 2 → ℝ` — defined at
  `src/YangMills/TorusPrimitives.lean:23`.
- `SU3.diagonalTorus : TorusAngle → SU3` — defined at
  `src/YangMills/SU3DiagonalTorus.lean:85`. Recipient of the Cartan
  exponential bridge that 0006 will provide.

Available for 0005b / 0006 (not consumed in 0005):
- `SU3.gellMannMatrix` and the Gell-Mann normalisation `Tr(λ_a λ_b) = 2 δ_ab` —
  needed for the Cartan-orthonormality of `{iλ₃, iλ₈}`.
- `SU3Simplicity.iGellMannBasis k` for `k : Fin 8` — the skew-Hermitian
  generators, indices 2 and 7 are the Cartan.
- `SU3AdjointLemmas.adjointAction` — the off-Cartan extension.
- `SU3.diagonalTorus_norm_preserving` — the unitarity that makes the
  Cartan exponential bridge norm-isometric, needed downstream for
  Hilbert-space gap statements.

## What this is NOT

- Not yet a covariant Laplacian. α is a constant 2×2 matrix, not the
  linearisation of a gauge-covariant derivative at a connection.
- Not yet a Wightman gap on a Hilbert space.
- Does not cover the six off-Cartan root-space directions; reserved for
  **0005b** (full `su(3) ≃ ℝ⁸` extension).

## Bridge state after 0005

| Attempt | Domain | Gap value | Notes |
|---------|--------|-----------|-------|
| 0002 | `ℝ` (scalar) | `0.1` | 1-D fixed-point linearisation |
| 0004 | `Fin 3 → ℝ` | `0.1` | matrix diagonal, smallest mode = 0.1 |
| 0005 | `Fin 2 → ℝ` ≡ `TorusAngle` | `0.1` | **SU(3) Cartan dimension** |

The gap value is preserved across the lift chain by construction
(`archive_cartan_gap_value` together with `archive_gap_value` of 0004
and `spectral_gap_archive` of 0002). The dimension chain
1 → 3 → 2 reflects that 0004 used a generic 3-D illustration while 0005
constrains itself to the actual gauge-theoretic Cartan.

## Next attempt

**0006 — covariant Laplacian on the Cartan at the trivial connection.**
Replace the constant `archiveCartanAlpha` by the symbol of the
covariant Laplacian `−Δ_A` evaluated at `A = 0` (the trivial
connection), restricted to the Cartan. For the trivial connection
this is just `|k|²` in Fourier space, so the gap statement upgrades
to an inhomogeneous one (lowest mode is at `k = 0`, which is the
zero mode — physically the gap *comes from* the structure of the
ground state of the QFT, not from the symbol at zero). The honest
2-step gap programme is:

  0006a: covariant-Laplacian symbol on Cartan at A=0.
  0006b: zero-mode subtraction + lowest-non-zero-mode estimate.

This is where the bridge starts genuinely touching QFT content. The
existing repo files `SU3Connected`, `GaugeCovariance`, and the
research artefact `Studyformulae/` material on covariant derivatives
become directly relevant.

## 0005b (deferred) — full adjoint route

Lift α from a 2×2 Cartan matrix to a Hermitian 8×8 matrix on
`su(3) ≃ ℝ⁸`, with the Cartan as the diagonal 2×2 block.
Same gap value by Courant-Fischer; the work is producing the
Hermitian-spectral-decomposition lemma. Repo files
`SU3AdjointLemmas`, `SU3NormalSubgroupLieIdeal`, `SU3Simplicity`
already supply most of the algebra; the missing piece is the
positive-definiteness of the Killing form on the compact real
form, which is standard but not yet packaged in the repo as a
direct `Matrix.IsHermitian` + `posDef` certificate.
