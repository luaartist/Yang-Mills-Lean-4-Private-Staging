# 0005 — Cartan-typed flux on the SU(3) Cartan subalgebra (log route)

## Seed (verbatim from user, Step 2 of bridge sequence)

> *"0005 should lift `Fin 3 → ℝ` to the SU(3) Lie algebra (or its Cartan)."*
>
> *"The Cartan path gets you to a clean 0005 commit today. The full adjoint path is the honest physics but takes longer. lets take the log route and make sure to scoop any cartan research"*

## Why "log / Cartan route" is the right honest move

The full SU(3) adjoint Laplacian is an operator on `su(3) ≃ ℝ⁸` with structure
constants `f^{abc}` and a non-trivial off-diagonal Killing form before
normalisation. That's the right physics target but the Lean cost is large
(8-component bracket, 56 non-trivial structure constants, Killing-form
positivity on the Cartan as a separate theorem).

The **Cartan subalgebra** `𝔥 ⊂ su(3)` is the maximal abelian subalgebra:

  𝔥 = ℝ · (iλ₃)  ⊕  ℝ · (iλ₈),   dim 𝔥 = rank(SU(3)) = 2.

On 𝔥:
  - the Lie bracket is identically zero (`[H₁, H₂] = 0`);
  - the Killing form **restricted to 𝔥** is positive-definite (Cartan is
    a real form of the *compact* SU(3));
  - with the standard Gell-Mann normalisation `Tr(λ_a λ_b) = 2 δ_{ab}`,
    the Cartan basis `{iλ₃, iλ₈}` is **orthogonal** under
    `⟨X, Y⟩_𝔥 := −(1/2) Tr(XY)`, with `⟨iλ_a, iλ_a⟩_𝔥 = 1`.

So the Cartan gramian is the 2×2 identity, *by choice of basis*, and the
"covariant Laplacian on the Cartan" at the trivial connection reduces to
a positive-definite 2×2 matrix on `Fin 2 → ℝ`. This is the **smallest
honest gauge-algebra lift** of the matrix Jacobian gap from 0004.

## What this attempt proves

1. `CartanVec := Fin 2 → ℝ` — the SU(3) Cartan coordinate space, aliased
   so it is *defeq* to `MassGapB4DVortex.TorusAngle` (the existing repo
   type from `SU3DiagonalTorus`). This is the integration hook into
   `SU3DiagonalTorus`, `SU3TorusConnector`, and `BranchToSU3DiagonalCompat`.
2. `cartanFluxDeriv α s H := s − α · H` — flux equation on the Cartan.
3. Parametric vacuum / Jacobian / linearisation lemmas (carbon copies of
   0004 retyped at `n = 2`).
4. `archiveCartanAlpha := (1/10) • (1 : Matrix (Fin 2) (Fin 2) ℝ)` — the
   honest minimal Cartan instance: smallest scalar diagonal that matches
   the 1-D / 3-D archive gap = 0.1.
5. `archive_cartan_quadratic_lower_bound`: `0.1 · ‖δ‖² ≤ ⟨δ, α·δ⟩`.
6. `archive_cartan_gap_exists`: `∃ Δ > 0, …`.
7. `archive_cartan_gap_value`: `0.1 = 0.1` numeric bridge — same Δ as
   0002 (scalar) and 0004 (3×3 diagonal), now lifted to a 2-dim space
   *that is the actual SU(3) Cartan dimension*.
8. `cartan_to_torus_angle_eq`: `CartanVec = MassGapB4DVortex.TorusAngle`,
   so any Cartan vector that this attempt produces is immediately the
   input type of `SU3.diagonalTorus`. (The connection between Cartan
   coordinates and torus angles is the exponential map; recording the
   type-level identity is the cheap honest half. The exponential
   correspondence itself is repo file `SU3ExponentialMap`.)

## Honest limits of this attempt (carry forward)

- The Cartan gap is NOT yet the *Yang–Mills* covariant-Laplacian gap on a
  Hilbert space of connections. It is the gap of a positive-definite
  symmetric matrix on the 2-dim Cartan.
- α here is constant on the Cartan, not the linearisation of any actual
  Lie-algebra-valued force. The "covariant Laplacian at the trivial
  connection" identification requires the next attempt's gauge-covariant
  derivative (0006).
- Off-Cartan modes (the six root-space directions iλ₁, iλ₂, iλ₄, iλ₅,
  iλ₆, iλ₇) are NOT covered here. The full `su(3)` adjoint case is
  reserved for **0005b** (or rolled into 0006).
- Choice of basis: the 2×2 identity gramian uses the Gell-Mann
  orthonormalisation. Different physics-conventional normalisations
  (e.g. the Killing form `K(X,Y) := 6 Tr(XY)` for SU(3) in the
  fundamental) would rescale the gap but not change the existence.

## Research scoop (what existing repo material we are reusing)

- **Type reuse**: `MassGapB4DVortex.TorusAngle` from
  `src/YangMills/SU3DiagonalTorus.lean` line 55 — already `Fin 2 → ℝ`.
- **Cartan exponential**: `SU3.diagonalTorus` (same file, line 85) gives
  the exponential map `𝔥 → T ⊂ SU(3)`. We do not invoke it
  computationally here; we only record that our `CartanVec` is the
  *domain* of that map.
- **Gell-Mann basis**: `src/SU3Simplicity.lean` defines
  `iGellMannBasis k : SU3LieAlgebraModel` for `k : Fin 8`. The Cartan
  generators are `iGellMannBasis 2` and `iGellMannBasis 7` (the
  zero-based indices for λ₃ and λ₈ in the Mathlib `gellMannMatrix`
  numbering used in `SU3.gellMannMatrix`). We do **not** require those
  identities in 0005 — they would be the bridge for an off-diagonal
  gramian, which is exactly the work 0005b would do.
- **Adjoint action**: `src/YangMills/SU3AdjointLemmas.lean` provides
  `adjointAction` and `gellMannSum_adjointAction_expand`. These are the
  hooks the off-Cartan extension would use.
- **Branch compat**: `src/BranchToSU3DiagonalCompat.lean` already lifts
  `TorusAngle` to `SU3.diagonalTorusMatrix`. This is the existing
  surface our Cartan vectors slot into.

The 0005 commit does NOT depend on any of those theorems being correct
— it only records the **type identification** so that 0006 can plug a
gauge-covariant derivative into Cartan coordinates without inventing a
new domain type.
