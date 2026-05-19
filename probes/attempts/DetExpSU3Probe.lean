/-
# Probe: det(exp X) = 1 for X ∈ su3LieSubalgebra

**Goal**: For X : Matrix (Fin 3) (Fin 3) ℂ skew-Hermitian and traceless,
prove `(NormedSpace.exp X).det = 1`.

**Strategy (7 steps)**:
  1. iX is Hermitian
  2. Spectral theorem: iX = U * diag(eigs) * star U with U unitary, eigs : Fin 3 → ℝ
  3. So X = U * diag(-i·eigs) * star U
  4. trace X = 0 → ∑ eigs = 0
  5. exp X = U * exp(diag(-i·eigs)) * star U (exp_conj on units)
  6. exp(diag(-i·eigs)) = diag(i ↦ exp(-i·eigs_i))  (exp_diagonal)
  7. det(exp X) = det(U)·det(diag(...))·det(star U) = ∏ exp(-i·eigs_i)
                = exp(-i · ∑ eigs_i) = 1
-/
import SU3
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix Complex
open NormedSpace

namespace DetExpSU3Probe

set_option maxHeartbeats 800000

/-- If X is skew-Hermitian then -i·X is Hermitian. -/
lemma negI_smul_isHermitian_of_skew (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : Xᴴ = -X) : (-Complex.I • X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hX, smul_neg, ← neg_smul, star_neg, star_def,
    Complex.conj_I, neg_neg]

/-- Inverting the trick: X = i • (-i • X). -/
lemma smul_negI_eq (X : Matrix (Fin 3) (Fin 3) ℂ) :
    Complex.I • (-Complex.I • X) = X := by
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I]; ring
  rw [hI, one_smul]

/-- The unitary matrix from spectral theorem of -i·X, as a plain matrix. -/
noncomputable abbrev specU (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) : Matrix (Fin 3) (Fin 3) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)

/-- The real eigenvalues from spectral theorem. -/
noncomputable abbrev specEigs (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) : Fin 3 → ℝ :=
  hH.eigenvalues

/-- specU is a unit in the matrix ring. -/
lemma specU_isUnit (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) : IsUnit (specU X hH) := by
  refine ⟨⟨specU X hH, (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ), ?_, ?_⟩, rfl⟩
  · exact_mod_cast (hH.eigenvectorUnitary.2.2 : _)
  · exact_mod_cast (hH.eigenvectorUnitary.2.1 : _)

/-- specU · star specU = 1 (right inverse). -/
lemma specU_mul_star (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    specU X hH * (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  exact_mod_cast (hH.eigenvectorUnitary.2.2 : _)

/-- star specU · specU = 1 (left inverse). -/
lemma star_mul_specU (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) * specU X hH = 1 := by
  exact_mod_cast (hH.eigenvectorUnitary.2.1 : _)

/-- Spectral decomposition of -i·X. -/
lemma negI_smul_spec (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    (-Complex.I • X) =
      specU X hH * diagonal ((↑) ∘ specEigs X hH : Fin 3 → ℂ) *
        (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Decomposition of X: X = U * diag(-i·eigs) * star U. -/
lemma X_spec (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    X = specU X hH * diagonal (fun i => Complex.I * (specEigs X hH i : ℂ)) *
        (star hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hY := negI_smul_spec X hH
  have hX_eq : X = Complex.I • (-Complex.I • X) := (smul_negI_eq X).symm
  conv_lhs => rw [hX_eq, hY]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  congr 2

/-- trace of -i·X equals the (real) sum of eigenvalues, viewed in ℂ. -/
lemma trace_negI_smul_eq_sum_eigen (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    (-Complex.I • X).trace = (∑ i : Fin 3, (specEigs X hH i : ℂ)) := by
  have h := negI_smul_spec X hH
  rw [h]
  rw [Matrix.trace_mul_cycle, star_mul_specU X hH, Matrix.one_mul,
      Matrix.trace_diagonal]
  simp [Function.comp_apply]

/-- If trace X = 0, then ∑ eigs = 0 (as a real number). -/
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

/-- exp commutes with conjugation by specU. -/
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

/-- exp of diagonal is diagonal of exp. -/
lemma exp_diag_X (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (-Complex.I • X).IsHermitian) :
    NormedSpace.exp (diagonal (fun i => Complex.I * (specEigs X hH i : ℂ))) =
      diagonal (fun i => NormedSpace.exp (Complex.I * (specEigs X hH i : ℂ))) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]

/-- The product of pointwise exponentials equals exp of the sum. -/
lemma prod_exp_eq_exp_sum_negI (eigs : Fin 3 → ℝ) :
    (∏ i : Fin 3, NormedSpace.exp (Complex.I * (eigs i : ℂ))) =
      NormedSpace.exp (∑ i : Fin 3, Complex.I * (eigs i : ℂ)) :=
  (NormedSpace.exp_sum _ _).symm

/-- ∑ i·eigs_i = i · ∑ eigs_i. -/
lemma sum_negI_smul (eigs : Fin 3 → ℝ) :
    (∑ i : Fin 3, Complex.I * (eigs i : ℂ)) = Complex.I * (∑ i : Fin 3, (eigs i : ℂ)) := by
  rw [Finset.mul_sum]

/-- **MAIN THEOREM**: For X skew-Hermitian and traceless, det(exp X) = 1. -/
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
  rw [prod_exp_eq_exp_sum_negI, sum_negI_smul]
  have hSum : (∑ i : Fin 3, (specEigs X hH i : ℂ)) = 0 := by
    have hR := sum_eigen_zero_of_trace_zero X hH hTr
    exact_mod_cast hR
  rw [hSum, mul_zero, NormedSpace.exp_zero]

/-- The same statement specialized to elements of `su3LieSubalgebra`. -/
theorem det_exp_eq_one_of_su3 (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) :
    (NormedSpace.exp X).det = 1 := by
  obtain ⟨hSkew, hTr⟩ := (mem_su3LieSubalgebra_iff X).mp hX
  exact det_exp_eq_one X hSkew hTr

end DetExpSU3Probe
