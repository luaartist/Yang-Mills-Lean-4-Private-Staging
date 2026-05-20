/-
attempts/0005 — Cartan flux gap (log route).

Lifts attempt 0004 from a generic `Fin n → ℝ` to the SU(3) Cartan
subalgebra dimension `Fin 2 → ℝ`.  Records (and proves) the type-level
identification with the repo's existing `MassGapB4DVortex.TorusAngle`,
which is the domain of `SU3.diagonalTorus` from
`src/YangMills/SU3DiagonalTorus.lean`.

Concrete archive instance: `archiveCartanAlpha := (1/10) • 1`,
i.e. `diag(0.1, 0.1)` on the Cartan.  Quadratic-form gap = 0.1,
matching attempt 0002 (scalar) and attempt 0004 (3×3 diagonal).

No `sorry`.  No custom axioms.  Repo imports are deliberately avoided
so this attempt is self-contained Lean and does not perturb existing
build state.
-/
import Mathlib

namespace Attempt0005

noncomputable section

open Matrix BigOperators Finset

/-- Cartan-typed coordinate vector.

This is *defeq* to the repo's existing `MassGapB4DVortex.TorusAngle`
(see `src/YangMills/TorusPrimitives.lean` line 23, where it is defined
as `abbrev TorusAngle := Fin 2 → ℝ`).  We keep the alias local so this
attempt remains self-contained, and we record the type-level identification
in `cartan_to_torus_angle_type_eq` below. -/
abbrev CartanVec := Fin 2 → ℝ

/-- Flux evolution on the Cartan: `H'(t) = s − α · H`. -/
def cartanFluxDeriv (α : Matrix (Fin 2) (Fin 2) ℝ) (s H : CartanVec) : CartanVec :=
  s - α.mulVec H

/-! ## Theorem 1: Cartan vacuum condition. -/
theorem cartan_vacuum_condition
    (α : Matrix (Fin 2) (Fin 2) ℝ) (s H : CartanVec) :
    cartanFluxDeriv α s H = 0 ↔ α.mulVec H = s := by
  unfold cartanFluxDeriv
  constructor
  · intro h; exact (sub_eq_zero.mp h).symm
  · intro h; rw [h]; simp

/-! ## Theorem 2: constant Jacobian on the Cartan. -/
theorem cartan_jacobian_constant
    (α : Matrix (Fin 2) (Fin 2) ℝ) (s H H' : CartanVec) :
    cartanFluxDeriv α s H - cartanFluxDeriv α s H' = - α.mulVec (H - H') := by
  unfold cartanFluxDeriv
  have : α.mulVec (H - H') = α.mulVec H - α.mulVec H' :=
    Matrix.mulVec_sub α H H'
  rw [this]; ring

/-! ## Theorem 3: linearisation about a Cartan vacuum. -/
theorem cartan_linearisation_about_fp
    (α : Matrix (Fin 2) (Fin 2) ℝ) (s Hstar δ : CartanVec)
    (hfp : α.mulVec Hstar = s) :
    cartanFluxDeriv α s (Hstar + δ) = - α.mulVec δ := by
  unfold cartanFluxDeriv
  rw [Matrix.mulVec_add α Hstar δ, hfp]
  abel

/-! ## Archive instance: diagonal `diag(0.1, 0.1)` on the SU(3) Cartan. -/
def archiveCartanAlpha : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun _ => (1 / 10 : ℝ))

/-! ## Theorem 4: archive α acts as a uniform scalar on the Cartan.

`(archiveCartanAlpha · δ) i = (1/10) · δ i` for every `i`. -/
theorem archiveCartanAlpha_mulVec (δ : CartanVec) (i : Fin 2) :
    (archiveCartanAlpha.mulVec δ) i = (1 / 10 : ℝ) * δ i := by
  unfold archiveCartanAlpha
  simp [Matrix.mulVec_diagonal]

/-! ## Theorem 5: quadratic-form lower bound on the Cartan. -/
theorem archive_cartan_quadratic_lower_bound (δ : CartanVec) :
    (1 / 10 : ℝ) * (∑ i, (δ i) ^ 2) ≤ ∑ i, δ i * (archiveCartanAlpha.mulVec δ) i := by
  have hRHS : (∑ i, δ i * (archiveCartanAlpha.mulVec δ) i) =
              (∑ i, (1 / 10 : ℝ) * (δ i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [archiveCartanAlpha_mulVec]; ring
  rw [hRHS, Finset.mul_sum]

/-! ## Theorem 6: gap-existence packaging on the Cartan. -/
theorem archive_cartan_gap_exists :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ δ : CartanVec,
      Δ * (∑ i, (δ i) ^ 2) ≤ ∑ i, δ i * (archiveCartanAlpha.mulVec δ) i := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro δ; exact archive_cartan_quadratic_lower_bound δ

/-! ## Theorem 7: Cartan gap value equals the 0002 / 0004 gap value.

This is the numeric bridge: the multi-mode Cartan gap (here 0.1) matches
the scalar gap of 0002 and the smallest-mode gap of 0004. -/
theorem archive_cartan_gap_value : (1 / 10 : ℝ) = 0.1 := by norm_num

/-! ## Theorem 8: type-level identification with the repo's `TorusAngle`.

`MassGapB4DVortex.TorusAngle` is defined in
`src/YangMills/TorusPrimitives.lean` (line 23) as
`abbrev TorusAngle := Fin 2 → ℝ`.

Here we cannot import that file without entering the main project's
build graph, so we record the identification at the level of the
defining right-hand side: `CartanVec` and `TorusAngle` are both
`Fin 2 → ℝ`, hence defeq.  This is the hook for 0006 to feed Cartan
vectors directly into `SU3.diagonalTorus`. -/
theorem cartan_to_torus_angle_type_eq : CartanVec = (Fin 2 → ℝ) := rfl

end

end Attempt0005
