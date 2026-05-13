import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.Semisimple.Defs
import SU3AdjointLemmas
import SU3

open Matrix Complex

/-!
# SU(3) Simplicity Infrastructure

This module provides concrete bracket computations and ideal propagation lemmas
toward proving that the Lie algebra `su(3)` is simple. We define the skew-Hermitian
Gell-Mann basis `iλ_k = i · λ_k`, prove they lie in `su3LieSubalgebra`, compute
7 key Lie brackets connecting the basis elements, and show that if `iλ_0` belongs
to an ideal `I`, then `iλ_0,...,iλ_6` all belong to `I`.

## Strategy
1. Define `iGellMannBasis k : SU3LieAlgebraModel` — the 8 skew-Hermitian basis elements.
2. Compute brackets: `[iλ_0, iλ_2] = 2·iλ_1`, `[iλ_0, iλ_1] = -2·iλ_2`, etc.
3. Show ideal propagation: `iλ_0 ∈ I ⟹ iλ_k ∈ I` for `k = 0,...,6`.
4. Remaining: reach `iλ_7` and show ANY nonzero `X ∈ I` generates a basis element.
-/

noncomputable section

namespace SU3Simplicity

open SU3Assumptions

-- Matrix entry computations (fin_cases × ring) need generous heartbeats
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 80000

/-- The skew-Hermitian Gell-Mann basis element `iλ_k = i · λ_k`. -/
def iGellMann (k : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • SU3.gellMannMatrix k

/-- Each Gell-Mann matrix is Hermitian. -/
theorem gellMannMatrix_conjTranspose (k : Fin 8) :
    (SU3.gellMannMatrix k).conjTranspose = SU3.gellMannMatrix k := by
  ext i j
  simp only [conjTranspose_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, star_zero, star_one, star_neg,
      star_mul', star_inv₀, Complex.conj_I, Complex.conj_ofReal,
      star_natCast, star_ofNat] <;>
    ring

/-- Each `iλ_k` is skew-Hermitian: `(iλ_k)† = -iλ_k`. -/
theorem iGellMann_skew_hermitian (k : Fin 8) :
    (iGellMann k).conjTranspose = -(iGellMann k) := by
  unfold iGellMann
  rw [Matrix.conjTranspose_smul, gellMannMatrix_conjTranspose,
    show star I = -I from Complex.conj_I, neg_smul]

/-- Each `iλ_k` is traceless: `tr(iλ_k) = 0`. -/
theorem iGellMann_trace_zero (k : Fin 8) :
    Matrix.trace (iGellMann k) = 0 := by
  simp [iGellMann, Matrix.trace_smul, SU3.gellMannMatrix_trace_zero]

/-- Each skew-Hermitian Gell-Mann basis element lies in `su3LieSubalgebra`. -/
theorem iGellMann_mem_su3 (k : Fin 8) :
    iGellMann k ∈ su3LieSubalgebra := by
  rw [mem_su3LieSubalgebra_iff]
  exact ⟨iGellMann_skew_hermitian k, iGellMann_trace_zero k⟩

/-- The `iλ_k` as elements of `SU3LieAlgebraModel`. -/
def iGellMannBasis (k : Fin 8) : SU3LieAlgebraModel :=
  ⟨iGellMann k, iGellMann_mem_su3 k⟩

/-! ### Bracket computations (verified by brute-force matrix multiplication)

Each bracket theorem is proved by expanding into 3×3 matrix entries via
`fin_cases i <;> fin_cases j` then closing each entry with `simp + ring`.

The brackets are chosen so that the "known" element appears on the RIGHT,
allowing `I.lie_mem` to apply directly in ideal propagation proofs.
-/

/-- `[iλ_5, iλ_0] = 1 · iλ_4` (reversed: iλ_0 on right for I.lie_mem). -/
theorem bracket_iGellMann_5_0 :
    ⁅iGellMannBasis 5, iGellMannBasis 0⁆ = (1 : ℝ) • iGellMannBasis 4 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- `[iλ_3, iλ_0] = 1 · iλ_6`. -/
theorem bracket_iGellMann_3_0 :
    ⁅iGellMannBasis 3, iGellMannBasis 0⁆ = (1 : ℝ) • iGellMannBasis 6 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- `[iλ_6, iλ_0] = -1 · iλ_3`. -/
theorem bracket_iGellMann_6_0 :
    ⁅iGellMannBasis 6, iGellMannBasis 0⁆ = (-1 : ℝ) • iGellMannBasis 3 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- `[iλ_4, iλ_0] = -1 · iλ_5`. -/
theorem bracket_iGellMann_4_0 :
    ⁅iGellMannBasis 4, iGellMannBasis 0⁆ = (-1 : ℝ) • iGellMannBasis 5 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- `[iλ_5, iλ_3] = 1 · iλ_1` (uses iλ_3 on right). -/
theorem bracket_iGellMann_5_3 :
    ⁅iGellMannBasis 5, iGellMannBasis 3⁆ = (1 : ℝ) • iGellMannBasis 1 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- `[iλ_1, iλ_0] = 2 · iλ_2` (uses iλ_0 on right). -/
theorem bracket_iGellMann_1_0 :
    ⁅iGellMannBasis 1, iGellMannBasis 0⁆ = (2 : ℝ) • iGellMannBasis 2 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- `[iλ_3, iλ_4] = -iλ_2 - √3·iλ_7`.
    This is the key multi-term bracket that finally connects to the second Cartan
    generator iλ_7. The √3 coefficient is unavoidable from the structure constants
    of A₂; we keep it explicit rather than hiding it behind a `norm_num` black box.
-/
theorem bracket_iGellMann_3_4 :
    ⁅iGellMannBasis 3, iGellMannBasis 4⁆ =
      (-1 : ℝ) • iGellMannBasis 2 + (-Real.sqrt 3) • iGellMannBasis 7 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  -- Compute both sides entrywise; the off-diagonal blocks give -iλ₂,
  -- the (2,2) diagonal gives the -√3·iλ_7 term after field simplification.
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply] <;>
    ring_nf
  all_goals
    -- Remaining diagonal entries: cancel the explicit `√3 * (√3)⁻¹` factor.
    have h_sqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
    field_simp [h_sqrt] <;> ring

/-! ### Ideal propagation

From `iλ_0 ∈ I`, we propagate membership through brackets:
- `iλ_0 → iλ_4` (via `[iλ_5, iλ_0] = 1·iλ_4`)
- `iλ_0 → iλ_6` (via `[iλ_3, iλ_0] = 1·iλ_6`)
- `iλ_0 → iλ_3` (via `[iλ_6, iλ_0] = -1·iλ_3`)
- `iλ_0 → iλ_5` (via `[iλ_4, iλ_0] = -1·iλ_5`)
- `{iλ_3, iλ_5} → iλ_1` (via `[iλ_5, iλ_3] = 1·iλ_1`)
- `{iλ_0, iλ_1} → iλ_2` (via `[iλ_1, iλ_0] = 2·iλ_2`)
-/

/-- If `iλ_0 ∈ I`, then `iλ_4 ∈ I`. -/
theorem ideal_contains_0_implies_4 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 4 ∈ I := by
  have h := I.lie_mem h0 (x := iGellMannBasis 5)
  rw [bracket_iGellMann_5_0] at h
  simpa using h

/-- If `iλ_0 ∈ I`, then `iλ_6 ∈ I`. -/
theorem ideal_contains_0_implies_6 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 6 ∈ I := by
  have h := I.lie_mem h0 (x := iGellMannBasis 3)
  rw [bracket_iGellMann_3_0] at h
  simpa using h

/-- If `iλ_0 ∈ I`, then `iλ_3 ∈ I`. -/
theorem ideal_contains_0_implies_3 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 3 ∈ I := by
  have h := I.lie_mem h0 (x := iGellMannBasis 6)
  rw [bracket_iGellMann_6_0] at h
  -- h : (-1 : ℝ) • iGellMannBasis 3 ∈ I, i.e., -iGellMannBasis 3 ∈ I
  rw [neg_one_smul] at h
  exact neg_mem_iff.mp h

/-- If `iλ_0 ∈ I`, then `iλ_5 ∈ I`. -/
theorem ideal_contains_0_implies_5 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 5 ∈ I := by
  have h := I.lie_mem h0 (x := iGellMannBasis 4)
  rw [bracket_iGellMann_4_0] at h
  rw [neg_one_smul] at h
  exact neg_mem_iff.mp h

/-- If `iλ_0 ∈ I`, then `iλ_1 ∈ I` (via `iλ_3, iλ_5`). -/
theorem ideal_contains_0_implies_1 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 1 ∈ I := by
  have h3 := ideal_contains_0_implies_3 I h0
  have h := I.lie_mem h3 (x := iGellMannBasis 5)
  rw [bracket_iGellMann_5_3] at h
  simpa using h

/-- If `iλ_0 ∈ I`, then `iλ_2 ∈ I` (via `[iλ_1, iλ_0] = 2·iλ_2`). -/
theorem ideal_contains_0_implies_2 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 2 ∈ I := by
  have h1 := ideal_contains_0_implies_1 I h0
  -- We need [iλ_1, iλ_0] ∈ I. Use I.lie_mem with iλ_0 ∈ I on the right:
  have h := I.lie_mem h0 (x := iGellMannBasis 1)
  rw [bracket_iGellMann_1_0] at h
  -- h : (2 : ℝ) • iGellMannBasis 2 ∈ I
  have h_inv := I.toSubmodule.smul_mem (2⁻¹ : ℝ) h
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at h_inv

/-- If `iλ_0 ∈ I`, then `iλ_7 ∈ I` (via the multi-term bracket `[iλ_3, iλ_4] = -iλ_2 - √3·iλ_7`).
    This is the step that finally reaches the second Cartan generator.
-/
theorem ideal_contains_0_implies_7 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) : iGellMannBasis 7 ∈ I := by
  have h4 := ideal_contains_0_implies_4 I h0
  -- [iλ_3, iλ_4] = -iλ_2 - √3·iλ_7 ∈ I (ideal closed under bracket)
  have h34 := I.lie_mem h4 (x := iGellMannBasis 3)
  rw [bracket_iGellMann_3_4] at h34
  -- Scale the whole expression by -1 so the iλ₂ coefficient becomes +1
  have h34_pos := I.toSubmodule.smul_mem (-1 : ℝ) h34
  -- Explicit normalization so sub_mem sees the reduced form
  have h34_pos' : iGellMannBasis 2 + Real.sqrt 3 • iGellMannBasis 7 ∈ I := by
    have h_eq : (-1 : ℝ) • ((-1 : ℝ) • iGellMannBasis 2 + -(Real.sqrt 3) • iGellMannBasis 7) = iGellMannBasis 2 + Real.sqrt 3 • iGellMannBasis 7 := by
      simp [smul_add]
    rwa [h_eq] at h34_pos
  have h2 := ideal_contains_0_implies_2 I h0
  -- Subtract the known iλ₂ component
  have h_sub := I.toSubmodule.sub_mem h34_pos' h2
  have h_simp : (Real.sqrt 3) • iGellMannBasis 7 ∈ I := by
    have h_eq : iGellMannBasis 2 + Real.sqrt 3 • iGellMannBasis 7 - iGellMannBasis 2 = Real.sqrt 3 • iGellMannBasis 7 := by
      exact add_sub_cancel_left (iGellMannBasis 2) (Real.sqrt 3 • iGellMannBasis 7)
    rwa [h_eq] at h_sub
  -- Now √3 • iλ_7 ∈ I
  have h_inv := I.toSubmodule.smul_mem ((Real.sqrt 3)⁻¹) h_simp
  have h_eq2 : (Real.sqrt 3)⁻¹ • Real.sqrt 3 • iGellMannBasis 7 = iGellMannBasis 7 := by
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : Real.sqrt 3 ≠ 0), one_smul]
  rwa [h_eq2] at h_inv

/-- A concrete proof that su(3) is non-abelian. -/
theorem su3_non_abelian : ¬ IsLieAbelian SU3LieAlgebraModel :=
  SU3LieAlgebraModel_non_abelian

/-- If `iλ_0 ∈ I`, then `iλ_k ∈ I` for all `k ∈ {0,...,7}` (now including iλ_7). -/
theorem ideal_contains_0_implies_0_through_7 (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h0 : iGellMannBasis 0 ∈ I) (k : Fin 8) : iGellMannBasis k ∈ I := by
  fin_cases k
  · exact h0
  · exact ideal_contains_0_implies_1 I h0
  · exact ideal_contains_0_implies_2 I h0
  · exact ideal_contains_0_implies_3 I h0
  · exact ideal_contains_0_implies_4 I h0
  · exact ideal_contains_0_implies_5 I h0
  · exact ideal_contains_0_implies_6 I h0
  · exact ideal_contains_0_implies_7 I h0

/-- Multiplying a skew-Hermitian traceless element by `-i` gives a Hermitian matrix. -/
lemma skew_smul_negI_isHermitian (A : SU3LieAlgebraModel) :
    (((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ))).IsHermitian := by
  change (((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ))).conjTranspose =
    ((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ))
  rw [Matrix.conjTranspose_smul]
  have hA := ((mem_su3LieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ)).1 A.property).1
  rw [hA]
  simp [Complex.conj_I]

/-- Multiplying a traceless element by `-i` remains traceless. -/
lemma skew_smul_negI_trace_zero (A : SU3LieAlgebraModel) :
    Matrix.trace (((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ))) = 0 := by
  rw [Matrix.trace_smul]
  have hA := ((mem_su3LieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ)).1 A.property).2
  rw [hA]
  simp

/-- The sum of real coefficients against `iλ_k` is `i` times the Hermitian Gell-Mann sum. -/
lemma sum_iGellMannBasis_eq_i_gellMannSum (v : EuclideanSpace ℝ (Fin 8)) :
    (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel) =
      ⟨(Complex.I : ℂ) • gellMannSum v, by
        rw [mem_su3LieSubalgebra_iff]
        constructor
        · change (((Complex.I : ℂ) • gellMannSum v).conjTranspose =
            -((Complex.I : ℂ) • gellMannSum v))
          rw [Matrix.conjTranspose_smul, (gellMannSum_isHermitian v).eq]
          simp [Complex.conj_I]
        · rw [Matrix.trace_smul, gellMannSum_trace_zero]
          simp⟩ := by
  apply Subtype.ext
  change (↑(∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel) :
      Matrix (Fin 3) (Fin 3) ℂ) = (Complex.I : ℂ) • gellMannSum v
  ext a b
  change (∑ k : Fin 8, (↑(v k • iGellMannBasis k : SU3LieAlgebraModel) :
      Matrix (Fin 3) (Fin 3) ℂ) a b) =
    ((Complex.I : ℂ) * (∑ k : Fin 8, (((v k : ℝ) : ℂ) • SU3.gellMannMatrix k) a b))
  simp only [iGellMannBasis, iGellMann, Matrix.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The eight skew-Hermitian Gell-Mann matrices span the concrete `su(3)` model. -/
theorem span_iGellMannBasis_eq_top :
    Submodule.span ℝ (Set.range iGellMannBasis) = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro A _
    let H : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ)
    let v : EuclideanSpace ℝ (Fin 8) := WithLp.equiv 2 _ |>.symm (fun i => projectGellMann H i)
    have h_reconstruct : gellMannSum v = H := by
      dsimp [v, H]
      exact project_gellMann_basis H (skew_smul_negI_isHermitian A) (skew_smul_negI_trace_zero A)
    have hsum_mem :
        (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel) ∈
          Submodule.span ℝ (Set.range iGellMannBasis) := by
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    convert hsum_mem using 1
    rw [sum_iGellMannBasis_eq_i_gellMannSum]
    apply Subtype.ext
    dsimp [H] at h_reconstruct ⊢
    rw [h_reconstruct]
    simp [smul_smul]

/-- If an ideal contains all eight basis elements, it is the whole algebra. -/
theorem ideal_contains_all_basis_implies_top (I : LieIdeal ℝ SU3LieAlgebraModel)
    (h : ∀ k, iGellMannBasis k ∈ I) : I = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range iGellMannBasis) ≤ I.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact h k
  rw [span_iGellMannBasis_eq_top] at hspan
  exact eq_top_iff.mpr hspan

/-! ### Coordinate extraction from a nonzero ideal element -/

/-- Coordinates of a skew-Hermitian traceless element in the skew Gell-Mann basis. -/
noncomputable def su3Coords (A : SU3LieAlgebraModel) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.equiv 2 _ |>.symm
    (fun i => projectGellMann ((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ)) i)

/-- Reconstruct a concrete `su(3)` element from its skew Gell-Mann coordinates. -/
lemma sum_iGellMannBasis_su3Coords (A : SU3LieAlgebraModel) :
    (∑ k : Fin 8, su3Coords A k • iGellMannBasis k : SU3LieAlgebraModel) = A := by
  rw [sum_iGellMannBasis_eq_i_gellMannSum]
  apply Subtype.ext
  change (Complex.I : ℂ) • gellMannSum (su3Coords A) =
    (A : Matrix (Fin 3) (Fin 3) ℂ)
  unfold su3Coords
  have h_reconstruct :
      gellMannSum (WithLp.equiv 2 (Fin 8 → ℝ) |>.symm
        (fun i => projectGellMann
          ((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ)) i)) =
        (-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ) := by
    exact project_gellMann_basis
      ((-Complex.I : ℂ) • (A : Matrix (Fin 3) (Fin 3) ℂ))
      (skew_smul_negI_isHermitian A) (skew_smul_negI_trace_zero A)
  rw [h_reconstruct]
  simp [smul_smul]

/-- A nonzero element has at least one nonzero skew Gell-Mann coordinate. -/
lemma exists_nonzero_su3Coord_of_ne_zero (A : SU3LieAlgebraModel) (hA : A ≠ 0) :
    ∃ k : Fin 8, su3Coords A k ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hsum := sum_iGellMannBasis_su3Coords A
  have hzero :
      (∑ k : Fin 8, su3Coords A k • iGellMannBasis k : SU3LieAlgebraModel) = 0 := by
    simp [hnone]
  exact hA (by simpa [hzero] using hsum.symm)

/-- The coordinate action of `ad(iλ₂)`. -/
noncomputable def ad2Vec (v : Fin 8 → ℝ) : Fin 8 → ℝ
  | 0 => 2 * v 1
  | 1 => -2 * v 0
  | 2 => 0
  | 3 => v 4
  | 4 => -v 3
  | 5 => -v 6
  | 6 => v 5
  | 7 => 0

/-- The coordinate action of `ad(iλ₇)`. -/
noncomputable def ad7Vec (v : Fin 8 → ℝ) : Fin 8 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => Real.sqrt 3 * v 4
  | 4 => -Real.sqrt 3 * v 3
  | 5 => Real.sqrt 3 * v 6
  | 6 => -Real.sqrt 3 * v 5
  | 7 => 0

/-- Bracketing a coordinate sum with `iλ₂` applies `ad2Vec` to the coordinates. -/
theorem ad2_sum (v : Fin 8 → ℝ) :
    ⁅iGellMannBasis 2,
      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆ =
      (∑ k : Fin 8, ad2Vec v k • iGellMannBasis k : SU3LieAlgebraModel) := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad2Vec, SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_eight]
  all_goals
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Bracketing a coordinate sum with `iλ₇` applies `ad7Vec` to the coordinates. -/
theorem ad7_sum (v : Fin 8 → ℝ) :
    ⁅iGellMannBasis 7,
      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆ =
      (∑ k : Fin 8, ad7Vec v k • iGellMannBasis k : SU3LieAlgebraModel) := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad7Vec, SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_eight]
  all_goals
    have h_sqrtC : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
    field_simp [h_sqrtC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The polynomial `ad(iλ₂) * (ad(iλ₂)^2 + 1)` isolates the `iλ₀/iλ₁` plane. -/
theorem ad2_project_01 (v : Fin 8 → ℝ) :
    ⁅iGellMannBasis 2, ⁅iGellMannBasis 2, ⁅iGellMannBasis 2,
      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆⁆ +
        ⁅iGellMannBasis 2,
          (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆ =
      (-6 * v 1) • iGellMannBasis 0 + (6 * v 0) • iGellMannBasis 1 := by
  rw [ad2_sum v, ad2_sum (ad2Vec v), ad2_sum (ad2Vec (ad2Vec v))]
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad2Vec, SU3.gellMannMatrix, Fin.sum_univ_eight]
  all_goals
    ring_nf
    try field_simp
    try simp [Complex.I_sq]
    try ring

/-- A Cartan polynomial isolates the `iλ₃/iλ₄` root plane. -/
theorem project_34_from_vec (v : Fin 8 → ℝ) :
    ⁅iGellMannBasis 2, ⁅iGellMannBasis 7, ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆⁆⁆ -
        (Real.sqrt 3) • ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
          (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆ =
      (6 * Real.sqrt 3 * v 3) • iGellMannBasis 3 +
        (6 * Real.sqrt 3 * v 4) • iGellMannBasis 4 := by
  rw [ad7_sum v, ad7_sum (ad7Vec v), ad7_sum (ad7Vec (ad7Vec v)),
    ad2_sum (ad7Vec (ad7Vec (ad7Vec v)))]
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad2Vec, ad7Vec, SU3.gellMannMatrix, Fin.sum_univ_eight]
  all_goals
    have h_sqrtC : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
    field_simp [h_sqrtC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- A Cartan polynomial isolates the `iλ₅/iλ₆` root plane. -/
theorem project_56_from_vec (v : Fin 8 → ℝ) :
    ⁅iGellMannBasis 2, ⁅iGellMannBasis 7, ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆⁆⁆ +
        (Real.sqrt 3) • ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
          (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆ =
      (-6 * Real.sqrt 3 * v 5) • iGellMannBasis 5 +
        (-6 * Real.sqrt 3 * v 6) • iGellMannBasis 6 := by
  rw [ad7_sum v, ad7_sum (ad7Vec v), ad7_sum (ad7Vec (ad7Vec v)),
    ad2_sum (ad7Vec (ad7Vec (ad7Vec v)))]
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ad2Vec, ad7Vec, SU3.gellMannMatrix, Fin.sum_univ_eight]
  all_goals
    have h_sqrtC : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
    field_simp [h_sqrtC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma bracket_2_combo_01 (a b : ℝ) :
    ⁅iGellMannBasis 2, a • iGellMannBasis 0 + b • iGellMannBasis 1⁆ =
      (2 * b) • iGellMannBasis 0 + (-2 * a) • iGellMannBasis 1 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- A nonzero vector in the `iλ₀/iλ₁` plane generates `iλ₀` inside an ideal. -/
lemma ideal_contains_nonzero_01_combo (I : LieIdeal ℝ SU3LieAlgebraModel)
    (a b : ℝ) (hY : a • iGellMannBasis 0 + b • iGellMannBasis 1 ∈ I)
    (hnz : a ^ 2 + b ^ 2 ≠ 0) : iGellMannBasis 0 ∈ I := by
  let Y := a • iGellMannBasis 0 + b • iGellMannBasis 1
  have hD : ⁅iGellMannBasis 2, Y⁆ ∈ I := I.lie_mem hY (x := iGellMannBasis 2)
  have hcombo :
      (a / (a ^ 2 + b ^ 2)) • Y +
        (b / (2 * (a ^ 2 + b ^ 2))) • ⁅iGellMannBasis 2, Y⁆ ∈ I := by
    exact I.toSubmodule.add_mem
      (I.toSubmodule.smul_mem (a / (a ^ 2 + b ^ 2)) hY)
      (I.toSubmodule.smul_mem (b / (2 * (a ^ 2 + b ^ 2))) hD)
  have h_eq :
      (a / (a ^ 2 + b ^ 2)) • Y +
        (b / (2 * (a ^ 2 + b ^ 2))) • ⁅iGellMannBasis 2, Y⁆ =
          iGellMannBasis 0 := by
    have hdenC : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnz
    have hdenC' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hnz
    have hden2C : ((2 * (a ^ 2 + b ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hnz)
    dsimp [Y]
    rw [bracket_2_combo_01]
    apply Subtype.ext
    simp only [iGellMannBasis, iGellMann, Submodule.coe_smul_of_tower]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SU3.gellMannMatrix]
    all_goals
      field_simp [hdenC, hden2C, hdenC'] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  simpa [h_eq] using hcombo

/-- A nonzero vector in the `iλ₃/iλ₄` plane generates `iλ₀` inside an ideal. -/
lemma ideal_contains_nonzero_34_combo (I : LieIdeal ℝ SU3LieAlgebraModel)
    (a b : ℝ) (hY : a • iGellMannBasis 3 + b • iGellMannBasis 4 ∈ I)
    (hnz : a ^ 2 + b ^ 2 ≠ 0) : iGellMannBasis 0 ∈ I := by
  let Y := a • iGellMannBasis 3 + b • iGellMannBasis 4
  let Z := a • iGellMannBasis 6 - b • iGellMannBasis 5
  have hD : ⁅Z, Y⁆ ∈ I := I.lie_mem hY (x := Z)
  have h_eq : ⁅Z, Y⁆ = (a ^ 2 + b ^ 2) • iGellMannBasis 0 := by
    dsimp [Y, Z]
    apply Subtype.ext
    simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
      LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [h_eq] at hD
  have hscaled := I.toSubmodule.smul_mem ((a ^ 2 + b ^ 2)⁻¹) hD
  rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hscaled
  exact hscaled

/-- A nonzero vector in the `iλ₅/iλ₆` plane generates `iλ₀` inside an ideal. -/
lemma ideal_contains_nonzero_56_combo (I : LieIdeal ℝ SU3LieAlgebraModel)
    (a b : ℝ) (hY : a • iGellMannBasis 5 + b • iGellMannBasis 6 ∈ I)
    (hnz : a ^ 2 + b ^ 2 ≠ 0) : iGellMannBasis 0 ∈ I := by
  let Y := a • iGellMannBasis 5 + b • iGellMannBasis 6
  let Z := a • iGellMannBasis 4 - b • iGellMannBasis 3
  have hD : ⁅Z, Y⁆ ∈ I := I.lie_mem hY (x := Z)
  have h_eq : ⁅Z, Y⁆ = (a ^ 2 + b ^ 2) • iGellMannBasis 0 := by
    dsimp [Y, Z]
    apply Subtype.ext
    simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
      LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [h_eq] at hD
  have hscaled := I.toSubmodule.smul_mem ((a ^ 2 + b ^ 2)⁻¹) hD
  rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hscaled
  exact hscaled

lemma bracket_1_combo_27 (a b : ℝ) :
    ⁅iGellMannBasis 1, a • iGellMannBasis 2 + b • iGellMannBasis 7⁆ =
      (-2 * a) • iGellMannBasis 0 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    have h_sqrtC : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
    field_simp [h_sqrtC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma bracket_3_e7 (b : ℝ) :
    ⁅iGellMannBasis 3, b • iGellMannBasis 7⁆ =
      (Real.sqrt 3 * b) • iGellMannBasis 4 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    have h_sqrtC : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_num
    field_simp [h_sqrtC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma bracket_5_e4 (c : ℝ) :
    ⁅iGellMannBasis 5, c • iGellMannBasis 4⁆ =
      (-c) • iGellMannBasis 0 := by
  apply Subtype.ext
  simp only [iGellMannBasis, iGellMann, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, Submodule.coe_smul_of_tower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU3.gellMannMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- A nonzero vector in the Cartan `iλ₂/iλ₇` plane generates `iλ₀` inside an ideal. -/
lemma ideal_contains_nonzero_27_combo (I : LieIdeal ℝ SU3LieAlgebraModel)
    (a b : ℝ) (hY : a • iGellMannBasis 2 + b • iGellMannBasis 7 ∈ I)
    (hnz : a ≠ 0 ∨ b ≠ 0) : iGellMannBasis 0 ∈ I := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      cases hnz with
      | inl ha_ne => exact False.elim (ha_ne ha)
      | inr hb_ne => exact hb_ne
    have hY' : b • iGellMannBasis 7 ∈ I := by
      simpa [ha, zero_smul, zero_add] using hY
    have h4 : (Real.sqrt 3 * b) • iGellMannBasis 4 ∈ I := by
      have h := I.lie_mem hY' (x := iGellMannBasis 3)
      rwa [bracket_3_e7 b] at h
    have h0scaled : (-(Real.sqrt 3 * b)) • iGellMannBasis 0 ∈ I := by
      have h := I.lie_mem h4 (x := iGellMannBasis 5)
      rwa [bracket_5_e4 (Real.sqrt 3 * b)] at h
    have hcoef : -(Real.sqrt 3 * b) ≠ 0 := by
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num : Real.sqrt 3 ≠ 0) hb)
    have hscaled := I.toSubmodule.smul_mem (-(Real.sqrt 3 * b))⁻¹ h0scaled
    rw [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at hscaled
    exact hscaled
  · have h0scaled : (-2 * a) • iGellMannBasis 0 ∈ I := by
      have hbr := I.lie_mem hY (x := iGellMannBasis 1)
      rwa [bracket_1_combo_27 a b] at hbr
    have hcoef : -2 * a ≠ 0 := by
      exact mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) ha
    have hscaled := I.toSubmodule.smul_mem (-2 * a)⁻¹ h0scaled
    rw [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at hscaled
    exact hscaled

/-- A nonzero ideal contains a nonzero element. -/
lemma exists_nonzero_mem_of_lieIdeal_ne_bot (I : LieIdeal ℝ SU3LieAlgebraModel)
    (hI : I ≠ ⊥) : ∃ X : SU3LieAlgebraModel, X ∈ I ∧ X ≠ 0 := by
  by_contra hnone
  apply hI
  rw [LieSubmodule.eq_bot_iff]
  intro X hX
  by_contra hXne
  exact hnone ⟨X, hX, hXne⟩

/-- The main simplicity theorem for SU3LieAlgebraModel.
    The only remaining open point is the explicit ideal-extraction lemma:
    from `I ≠ ⊥`, isolate `iλ_0 ∈ I` by matrix-entry case analysis and commutators.
-/
theorem su3_is_simple : LieAlgebra.IsSimple ℝ (SU3LieAlgebraModel) := {
  non_abelian := su3_non_abelian
  eq_bot_or_eq_top := by
    intro I
    by_cases h : I = ⊥
    · exact Or.inl h
    · right
      have h0 : iGellMannBasis 0 ∈ I := by
        rcases exists_nonzero_mem_of_lieIdeal_ne_bot I h with ⟨X, hXI, hXne⟩
        let v : Fin 8 → ℝ := fun k => su3Coords X k
        have hXsum :
            (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel) ∈ I := by
          dsimp [v]
          rw [sum_iGellMannBasis_su3Coords X]
          exact hXI
        by_cases h01 : v 0 ^ 2 + v 1 ^ 2 ≠ 0
        · have hDX := I.lie_mem hXsum (x := iGellMannBasis 2)
          have hD2X := I.lie_mem hDX (x := iGellMannBasis 2)
          have hD3X := I.lie_mem hD2X (x := iGellMannBasis 2)
          have hproj :
              ⁅iGellMannBasis 2, ⁅iGellMannBasis 2, ⁅iGellMannBasis 2,
                (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆⁆ +
                  ⁅iGellMannBasis 2,
                    (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆ ∈ I := by
            exact I.toSubmodule.add_mem hD3X hDX
          rw [ad2_project_01 v] at hproj
          have hscaled : (-6 * v 1) ^ 2 + (6 * v 0) ^ 2 ≠ 0 := by
            intro hz
            apply h01
            nlinarith [hz]
          exact ideal_contains_nonzero_01_combo I (-6 * v 1) (6 * v 0) hproj hscaled
        · have h01eq : v 0 ^ 2 + v 1 ^ 2 = 0 := by simpa using h01
          have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), h01eq]
          have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), h01eq]
          by_cases h34 : v 3 ^ 2 + v 4 ^ 2 ≠ 0
          · have hD7X := I.lie_mem hXsum (x := iGellMannBasis 7)
            have hD77X := I.lie_mem hD7X (x := iGellMannBasis 7)
            have hD777X := I.lie_mem hD77X (x := iGellMannBasis 7)
            have hD2D777X := I.lie_mem hD777X (x := iGellMannBasis 2)
            have hproj :
                ⁅iGellMannBasis 2, ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
                  ⁅iGellMannBasis 7,
                    (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆⁆⁆ -
                  (Real.sqrt 3) • ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
                    (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆ ∈ I := by
              exact I.toSubmodule.sub_mem hD2D777X
                (I.toSubmodule.smul_mem (Real.sqrt 3) hD77X)
            rw [project_34_from_vec v] at hproj
            have hscaled :
                (6 * Real.sqrt 3 * v 3) ^ 2 + (6 * Real.sqrt 3 * v 4) ^ 2 ≠ 0 := by
              intro hz
              apply h34
              have hcpos : 0 < (6 * Real.sqrt 3) ^ 2 := by positivity
              nlinarith [hz, hcpos]
            exact ideal_contains_nonzero_34_combo I
              (6 * Real.sqrt 3 * v 3) (6 * Real.sqrt 3 * v 4) hproj hscaled
          · have h34eq : v 3 ^ 2 + v 4 ^ 2 = 0 := by simpa using h34
            have hv3 : v 3 = 0 := by nlinarith [sq_nonneg (v 3), sq_nonneg (v 4), h34eq]
            have hv4 : v 4 = 0 := by nlinarith [sq_nonneg (v 3), sq_nonneg (v 4), h34eq]
            by_cases h56 : v 5 ^ 2 + v 6 ^ 2 ≠ 0
            · have hD7X := I.lie_mem hXsum (x := iGellMannBasis 7)
              have hD77X := I.lie_mem hD7X (x := iGellMannBasis 7)
              have hD777X := I.lie_mem hD77X (x := iGellMannBasis 7)
              have hD2D777X := I.lie_mem hD777X (x := iGellMannBasis 2)
              have hproj :
                  ⁅iGellMannBasis 2, ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
                    ⁅iGellMannBasis 7,
                      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆⁆⁆ +
                    (Real.sqrt 3) • ⁅iGellMannBasis 7, ⁅iGellMannBasis 7,
                      (∑ k : Fin 8, v k • iGellMannBasis k : SU3LieAlgebraModel)⁆⁆ ∈ I := by
                exact I.toSubmodule.add_mem hD2D777X
                  (I.toSubmodule.smul_mem (Real.sqrt 3) hD77X)
              rw [project_56_from_vec v] at hproj
              have hscaled :
                  (-6 * Real.sqrt 3 * v 5) ^ 2 + (-6 * Real.sqrt 3 * v 6) ^ 2 ≠ 0 := by
                intro hz
                apply h56
                have hcpos : 0 < (-6 * Real.sqrt 3) ^ 2 := by positivity
                nlinarith [hz, hcpos]
              exact ideal_contains_nonzero_56_combo I
                (-6 * Real.sqrt 3 * v 5) (-6 * Real.sqrt 3 * v 6) hproj hscaled
            · have h56eq : v 5 ^ 2 + v 6 ^ 2 = 0 := by simpa using h56
              have hv5 : v 5 = 0 := by nlinarith [sq_nonneg (v 5), sq_nonneg (v 6), h56eq]
              have hv6 : v 6 = 0 := by nlinarith [sq_nonneg (v 5), sq_nonneg (v 6), h56eq]
              have hCartan : v 2 • iGellMannBasis 2 + v 7 • iGellMannBasis 7 ∈ I := by
                simpa [Fin.sum_univ_eight, hv0, hv1, hv3, hv4, hv5, hv6] using hXsum
              have h27nz : v 2 ≠ 0 ∨ v 7 ≠ 0 := by
                rcases exists_nonzero_su3Coord_of_ne_zero X hXne with ⟨k, hk⟩
                fin_cases k
                · exact False.elim (hk (by simpa [v] using hv0))
                · exact False.elim (hk (by simpa [v] using hv1))
                · exact Or.inl (by simpa [v] using hk)
                · exact False.elim (hk (by simpa [v] using hv3))
                · exact False.elim (hk (by simpa [v] using hv4))
                · exact False.elim (hk (by simpa [v] using hv5))
                · exact False.elim (hk (by simpa [v] using hv6))
                · exact Or.inr (by simpa [v] using hk)
              exact ideal_contains_nonzero_27_combo I (v 2) (v 7) hCartan h27nz
      exact ideal_contains_all_basis_implies_top I (ideal_contains_0_implies_0_through_7 I h0)
}

instance : LieAlgebra.IsSimple ℝ SU3LieAlgebraModel := su3_is_simple

end SU3Simplicity
