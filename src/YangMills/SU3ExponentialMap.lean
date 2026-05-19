/-
# SU(3) Exponential Map

For `X : Matrix (Fin 3) (Fin 3) ℂ` skew-Hermitian and traceless
(i.e. `X ∈ su3LieSubalgebra`), this file proves:

* `det_exp_eq_one`     :  `(NormedSpace.exp X).det = 1`
* `exp_mem_SU3_of_mem_su3LieSubalgebra`
                       :  `NormedSpace.exp X ∈ SU3`

The proof of `det_exp_eq_one` bypasses the missing Mathlib theorem
`det (exp A) = exp (trace A)` (a TODO at
`Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean` L57) by routing
through the spectral theorem for the Hermitian matrix `-i · X`.

This is the bridge from the Lie subalgebra `su3LieSubalgebra` to the
group `SU3 = Matrix.specialUnitaryGroup (Fin 3) ℂ`, and is the
foundation for proving `ConnectedSpace SU3` (which in turn removes the
last axiom `no_normal_subgroups` from `SU3.lean`).
-/
import SU3
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open Matrix Complex
open NormedSpace

namespace SU3ExponentialMap

set_option maxHeartbeats 800000

/-! ### Spectral helpers for skew-Hermitian matrices -/

/-- If `X` is skew-Hermitian then `-i · X` is Hermitian. -/
lemma negI_smul_isHermitian_of_skew (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : Xᴴ = -X) : (-Complex.I • X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hX, smul_neg, ← neg_smul, star_neg, star_def,
    Complex.conj_I, neg_neg]

/-- Recovery of `X` from `-i · X`: `X = i • (-i • X)`. -/
lemma smul_negI_eq (X : Matrix (Fin 3) (Fin 3) ℂ) :
    Complex.I • (-Complex.I • X) = X := by
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I]; ring
  rw [hI, one_smul]

/-- The unitary matrix from the spectral theorem of `-i · X`, as a plain matrix. -/
noncomputable abbrev specU (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) : Matrix (Fin 3) (Fin 3) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)

/-- The real eigenvalues from the spectral theorem of `-i · X`. -/
noncomputable abbrev specEigs (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) : Fin 3 → ℝ :=
  hH.eigenvalues

/-- `specU` is a unit in the matrix ring. -/
lemma specU_isUnit (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) : IsUnit (specU X hH) := by
  refine ⟨⟨specU X hH, (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ), ?_, ?_⟩, rfl⟩
  · exact_mod_cast (hH.eigenvectorUnitary.2.2 : _)
  · exact_mod_cast (hH.eigenvectorUnitary.2.1 : _)

/-- `specU * (star specU) = 1` (right inverse). -/
lemma specU_mul_star (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    specU X hH * (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  exact_mod_cast (hH.eigenvectorUnitary.2.2 : _)

/-- `(star specU) * specU = 1` (left inverse). -/
lemma star_mul_specU (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) * specU X hH = 1 := by
  exact_mod_cast (hH.eigenvectorUnitary.2.1 : _)

/-- Spectral decomposition of `-i · X`. -/
lemma negI_smul_spec (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    (-Complex.I • X) =
      specU X hH * diagonal ((↑) ∘ specEigs X hH : Fin 3 → ℂ) *
        (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Decomposition of `X` itself: `X = U * diag(i · λ) * star U`. -/
lemma X_spec (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    X = specU X hH * diagonal (fun i => Complex.I * (specEigs X hH i : ℂ)) *
        (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hY := negI_smul_spec X hH
  have hX_eq : X = Complex.I • (-Complex.I • X) := (smul_negI_eq X).symm
  conv_lhs => rw [hX_eq, hY]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  congr 2

/-- Trace of `-i · X` equals the (real) sum of eigenvalues, viewed in `ℂ`. -/
lemma trace_negI_smul_eq_sum_eigen (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    (-Complex.I • X).trace = (∑ i : Fin 3, (specEigs X hH i : ℂ)) := by
  have h := negI_smul_spec X hH
  rw [h]
  rw [Matrix.trace_mul_cycle, star_mul_specU X hH, Matrix.one_mul,
      Matrix.trace_diagonal]
  simp [Function.comp_apply]

/-- If `trace X = 0`, then `∑ λᵢ = 0` as a real number. -/
lemma sum_eigen_zero_of_trace_zero (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) (hTr : X.trace = 0) :
    (∑ i : Fin 3, specEigs X hH i) = 0 := by
  have h1 : (-Complex.I • X).trace = -Complex.I * X.trace := by
    rw [Matrix.trace_smul]; ring
  rw [hTr, mul_zero] at h1
  have h2 := trace_negI_smul_eq_sum_eigen X hH
  rw [h1] at h2
  have h3 : ((∑ i : Fin 3, (specEigs X hH i : ℂ))) =
            ((∑ i : Fin 3, specEigs X hH i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h3] at h2
  have h4 : ((∑ i : Fin 3, specEigs X hH i : ℝ) : ℂ) = 0 := h2.symm
  exact_mod_cast h4

/-! ### Exp factorisation -/

/-- `exp X = U * exp(diag(i · λ)) * star U`. -/
lemma exp_X_conj (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    NormedSpace.exp X =
      specU X hH *
        NormedSpace.exp (diagonal (fun i => Complex.I * (specEigs X hH i : ℂ))) *
        (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  conv_lhs => rw [X_spec X hH]
  have hinv : (specU X hH)⁻¹ = (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) :=
    Matrix.inv_eq_right_inv (specU_mul_star X hH)
  rw [← hinv, Matrix.exp_conj (U := specU X hH) (hy := specU_isUnit X hH)]

/-- `exp (diag d) = diag (i ↦ exp (d i))`. -/
lemma exp_diag_X (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    NormedSpace.exp (diagonal (fun i => Complex.I * (specEigs X hH i : ℂ))) =
      diagonal (fun i => NormedSpace.exp (Complex.I * (specEigs X hH i : ℂ))) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]

/-- `∏ exp (i · λᵢ) = exp (∑ i · λᵢ)`. -/
lemma prod_exp_eq_exp_sum (eigs : Fin 3 → ℝ) :
    (∏ i : Fin 3, NormedSpace.exp (Complex.I * (eigs i : ℂ))) =
      NormedSpace.exp (∑ i : Fin 3, Complex.I * (eigs i : ℂ)) :=
  (NormedSpace.exp_sum _ _).symm

/-- `∑ i · λᵢ = i · ∑ λᵢ`. -/
lemma sum_smul_eq_smul_sum (eigs : Fin 3 → ℝ) :
    (∑ i : Fin 3, Complex.I * (eigs i : ℂ)) = Complex.I * (∑ i : Fin 3, (eigs i : ℂ)) := by
  rw [Finset.mul_sum]

/-! ### Main theorems -/

/-- **Main lemma**: For `X` skew-Hermitian and traceless, `det(exp X) = 1`.

This is the special case of the (still missing in Mathlib) identity
`det(exp A) = exp(trace A)` we need to package the exponential map
`su3LieSubalgebra → SU3`. Proved via spectral decomposition. -/
theorem det_exp_eq_one (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hSkew : Xᴴ = -X) (hTr : X.trace = 0) :
    (NormedSpace.exp X).det = 1 := by
  have hH : (-Complex.I • X).IsHermitian := negI_smul_isHermitian_of_skew X hSkew
  rw [exp_X_conj X hH]
  rw [exp_diag_X X hH]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUU : (specU X hH).det *
              (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
    rw [← Matrix.det_mul, specU_mul_star X hH, Matrix.det_one]
  rw [show (specU X hH).det *
          (∏ i : Fin 3, NormedSpace.exp (Complex.I * (specEigs X hH i : ℂ))) *
          (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ).det
        = (specU X hH).det *
          (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ).det *
          (∏ i : Fin 3, NormedSpace.exp (Complex.I * (specEigs X hH i : ℂ))) from by ring]
  rw [hUU, one_mul]
  rw [prod_exp_eq_exp_sum, sum_smul_eq_smul_sum]
  have hSum : (∑ i : Fin 3, (specEigs X hH i : ℂ)) = 0 := by
    have hR := sum_eigen_zero_of_trace_zero X hH hTr
    exact_mod_cast hR
  rw [hSum, mul_zero, NormedSpace.exp_zero]

/-- Specialized to elements of `su3LieSubalgebra`. -/
theorem det_exp_eq_one_of_su3 (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) :
    (NormedSpace.exp X).det = 1 := by
  obtain ⟨hSkew, hTr⟩ := (mem_su3LieSubalgebra_iff X).mp hX
  exact det_exp_eq_one X hSkew hTr

/-- `X ∈ su3LieSubalgebra` ⇒ `X ∈ skewAdjoint`. -/
lemma mem_skewAdjoint_of_mem_su3LieSubalgebra (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) : X ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [skewAdjoint.mem_iff]
  have hSkew : Xᴴ = -X := ((mem_su3LieSubalgebra_iff X).mp hX).1
  -- For matrices, `star X = Xᴴ`.
  show star X = -X
  rw [show (star X : Matrix (Fin 3) (Fin 3) ℂ) = Xᴴ from rfl]
  exact hSkew

/-- For pure imaginary diagonal entries `i·λ` (λ : ℝ), `conj(exp(i·λ)) = exp(-i·λ)`. -/
lemma star_exp_I_mul_real (r : ℝ) :
    star (NormedSpace.exp (Complex.I * (r : ℂ))) = NormedSpace.exp (-(Complex.I * (r : ℂ))) := by
  -- On ℂ, `NormedSpace.exp = Complex.exp`.
  rw [show (NormedSpace.exp (Complex.I * (r : ℂ)) : ℂ) = Complex.exp (Complex.I * (r : ℂ))
        from (congr_fun Complex.exp_eq_exp_ℂ _).symm,
      show (NormedSpace.exp (-(Complex.I * (r : ℂ))) : ℂ) = Complex.exp (-(Complex.I * (r : ℂ)))
        from (congr_fun Complex.exp_eq_exp_ℂ _).symm]
  -- `star = conj` on ℂ, and `conj (exp z) = exp (conj z)`.
  show (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_comm]

/-- Unitarity of `exp X` for skew-Hermitian X, proved via spectral decomposition
(no canonical matrix norm needed — uses only `Matrix.exp_diagonal`, `Matrix.exp_conj`
and scalar `NormedSpace.exp_add_of_commute` on ℂ). -/
theorem exp_mem_unitaryGroup_of_skew (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hSkew : Xᴴ = -X) :
    NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff]
  have hH : (-Complex.I • X).IsHermitian := negI_smul_isHermitian_of_skew X hSkew
  -- exp X = U * D * Us, where D = diag(exp(iλᵢ)) and Us = star U.
  rw [exp_X_conj X hH, exp_diag_X X hH]
  set U : Matrix (Fin 3) (Fin 3) ℂ := specU X hH with hUdef
  set Us : Matrix (Fin 3) (Fin 3) ℂ :=
      (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) with hUsdef
  set d : Fin 3 → ℂ := fun i => NormedSpace.exp (Complex.I * (specEigs X hH i : ℂ)) with hddef
  set d' : Fin 3 → ℂ := fun i => NormedSpace.exp (-(Complex.I * (specEigs X hH i : ℂ))) with hd'def
  have hUUs : U * Us = 1 := by simpa [hUdef, hUsdef] using specU_mul_star X hH
  have hUsU : Us * U = 1 := by simpa [hUdef, hUsdef] using star_mul_specU X hH
  have hStarU : star U = Us := rfl
  have hStarUs : star Us = U := by
    simp [hUdef, hUsdef]
  -- Compute star of the product.
  have hStar : star (U * diagonal d * Us) = U * diagonal d' * Us := by
    rw [star_mul, star_mul, hStarU, hStarUs, Matrix.star_eq_conjTranspose,
        diagonal_conjTranspose]
    have hentries : (star d : Fin 3 → ℂ) = d' := by
      funext i
      show star (d i) = d' i
      simp [hddef, hd'def, star_exp_I_mul_real]
    rw [hentries, ← Matrix.mul_assoc]
  rw [hStar]
  -- D * D' = 1
  have hDD : diagonal d * diagonal d' = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [diagonal_mul_diagonal]
    have : (fun i => d i * d' i) = (fun _ : Fin 3 => (1 : ℂ)) := by
      funext i
      simp only [hddef, hd'def]
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
          NormedSpace.exp_zero]
    rw [this, diagonal_one]
  -- (U D Us)(U D' Us) = U D (Us U) D' Us = U D D' Us = U Us = 1
  have key : (U * diagonal d * Us) * (U * diagonal d' * Us) = 1 := by
    have step1 : (U * diagonal d * Us) * (U * diagonal d' * Us)
        = U * diagonal d * (Us * U) * diagonal d' * Us := by
      simp [Matrix.mul_assoc]
    rw [step1, hUsU, Matrix.mul_one]
    have step2 : U * diagonal d * diagonal d' * Us = U * (diagonal d * diagonal d') * Us := by
      rw [Matrix.mul_assoc U (diagonal d) (diagonal d')]
    rw [step2, hDD, Matrix.mul_one, hUUs]
  exact key

/-- **Bridge theorem**: The exponential of any element of `su3LieSubalgebra`
lies in `SU3`. -/
theorem exp_mem_SU3_of_mem_su3LieSubalgebra (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) :
    NormedSpace.exp X ∈ SU3 := by
  rw [show (SU3 : Submonoid _) = Matrix.specialUnitaryGroup (Fin 3) ℂ from rfl,
      Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, det_exp_eq_one_of_su3 X hX⟩
  exact exp_mem_unitaryGroup_of_skew X ((mem_su3LieSubalgebra_iff X).mp hX).1

end SU3ExponentialMap
