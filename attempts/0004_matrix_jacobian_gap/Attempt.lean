/-
attempts/0004 — Vector G in ℝⁿ, matrix Jacobian, quadratic-form gap.

Lifts attempt 0002 from scalar to matrix.  The "spectral gap" is realised
as a quadratic-form lower bound, which is what Hilbert-space Wightman
content actually needs (and is equivalent to min-eigenvalue for Hermitian
matrices by the Courant–Fischer / min-max characterisation).

Concrete archive instance:  α = diag(0.1, 0.2, 0.3) on ℝ³.
Gap proved: 0.1 (matches the 1-D scalar gap of attempt 0002).

No `sorry`.  No custom axioms.
-/
import Mathlib

namespace Attempt0004

noncomputable section

open Matrix BigOperators Finset

variable {n : ℕ}

/-- Consolidated forcing term `s := S + ΔM + U − F`, treated as a vector. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Vector evolution equation `G'(t) = s − α · G`. -/
def vecDeriv (α : Matrix (Fin n) (Fin n) ℝ) (s G : Vec n) : Vec n :=
  s - α.mulVec G

/-! ## Theorem 1: vector vacuum condition. -/

theorem vacuum_condition_vec
    (α : Matrix (Fin n) (Fin n) ℝ) (s G : Vec n) :
    vecDeriv α s G = 0 ↔ α.mulVec G = s := by
  unfold vecDeriv
  constructor
  · intro h
    have := sub_eq_zero.mp h
    exact this.symm
  · intro h; rw [h]; simp

/-! ## Theorem 2: constant Jacobian.

For any two configurations, the difference of derivatives is `−α · (G − G')`. -/
theorem jacobian_constant_vec
    (α : Matrix (Fin n) (Fin n) ℝ) (s G G' : Vec n) :
    vecDeriv α s G - vecDeriv α s G' = - α.mulVec (G - G') := by
  unfold vecDeriv
  have : α.mulVec (G - G') = α.mulVec G - α.mulVec G' :=
    Matrix.mulVec_sub α G G'
  rw [this]
  ring

/-! ## Theorem 3: linearisation about any fixed point. -/

theorem linearisation_about_fp_vec
    (α : Matrix (Fin n) (Fin n) ℝ) (s Gstar δ : Vec n)
    (hfp : α.mulVec Gstar = s) :
    vecDeriv α s (Gstar + δ) = - α.mulVec δ := by
  unfold vecDeriv
  have h1 : α.mulVec (Gstar + δ) = α.mulVec Gstar + α.mulVec δ :=
    Matrix.mulVec_add α Gstar δ
  rw [h1, hfp]
  ext i
  simp

/-! ## Concrete archive instance in dimension 3.

`α` is the diagonal matrix with entries `(0.1, 0.2, 0.3)`.  The smallest
diagonal entry is `0.1`, matching the scalar archive gap of attempt 0002. -/

/-- Diagonal entries of the archive α. -/
def archiveDiag : Fin 3 → ℝ := ![1/10, 2/10, 3/10]

/-- Archive α as a 3×3 diagonal matrix. -/
def archiveAlpha : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal archiveDiag

theorem archiveDiag_pos : ∀ i, (0 : ℝ) < archiveDiag i := by
  intro i; fin_cases i <;> norm_num [archiveDiag]

theorem archiveDiag_ge_one_tenth : ∀ i, (1 : ℝ) / 10 ≤ archiveDiag i := by
  intro i; fin_cases i <;> norm_num [archiveDiag]

/-! ## Theorem 4: quadratic-form lower bound for the archive instance.

  0.1 · Σᵢ δᵢ²  ≤  Σᵢ δᵢ · (archiveAlpha · δ)ᵢ.

Proof: in a diagonal matrix, `(diag d · δ)ᵢ = d i · δᵢ`, so the right side
is `Σᵢ d i · δᵢ²`.  Each `d i ≥ 0.1`, so termwise the inequality holds. -/

theorem archive_quadratic_lower_bound (δ : Vec 3) :
    (1 / 10 : ℝ) * (∑ i, (δ i) ^ 2) ≤ ∑ i, δ i * (archiveAlpha.mulVec δ) i := by
  -- Rewrite the RHS using the diagonal action.
  have hmul : ∀ i, (archiveAlpha.mulVec δ) i = archiveDiag i * δ i := by
    intro i
    unfold archiveAlpha
    simp [Matrix.mulVec_diagonal]
  have hRHS : (∑ i, δ i * (archiveAlpha.mulVec δ) i) =
              (∑ i, archiveDiag i * (δ i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hmul]
    ring
  rw [hRHS]
  -- Now: 0.1 · Σ δᵢ² ≤ Σ archiveDiag i · δᵢ², by termwise bound.
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hbound : (1 / 10 : ℝ) ≤ archiveDiag i := archiveDiag_ge_one_tenth i
  have hsq : (0 : ℝ) ≤ (δ i) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Theorem 5: gap-existence packaging.

There exists a strictly positive Δ such that the quadratic form is bounded
below by Δ · ‖δ‖² (here ‖·‖² is the standard sum-of-squares norm on Fin 3 → ℝ).
-/
theorem archive_spectral_gap_exists :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ δ : Vec 3,
      Δ * (∑ i, (δ i) ^ 2) ≤ ∑ i, δ i * (archiveAlpha.mulVec δ) i := by
  refine ⟨1/10, by norm_num, ?_⟩
  intro δ
  exact archive_quadratic_lower_bound δ

/-! ## Theorem 6: the archive gap value equals the scalar 1-D gap of 0002.

Records that the multi-mode gap (here 0.1) matches the scalar `awarenessArchiveParams.decay`
from `DynamicFluxSeed.awarenessArchiveParams`. Numerical identity. -/
theorem archive_gap_value : (1 / 10 : ℝ) = 0.1 := by norm_num

/-! ## Theorem 7: vector fixed point exists when α is invertible.

If `α` has a determinant unit (invertible), `α⁻¹ · s` is a vacuum. -/
theorem vecFixedPoint_isZero
    (α : Matrix (Fin n) (Fin n) ℝ) (s : Vec n) (hα : Invertible α) :
    vecDeriv α s (α⁻¹.mulVec s) = 0 := by
  unfold vecDeriv
  have hstep : α.mulVec (α⁻¹.mulVec s) = s := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  rw [hstep]; simp

/-! ## Theorem 8: archive α is invertible (determinant of a diagonal matrix
with positive entries is positive). -/
theorem archiveAlpha_det :
    archiveAlpha.det = (1/10) * (2/10) * (3/10) := by
  unfold archiveAlpha
  rw [Matrix.det_diagonal]
  rw [Fin.prod_univ_three]
  unfold archiveDiag
  simp

theorem archiveAlpha_det_pos : (0 : ℝ) < archiveAlpha.det := by
  rw [archiveAlpha_det]; norm_num

end

end Attempt0004
