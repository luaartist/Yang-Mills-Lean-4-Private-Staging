import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MassGapB4DVortexBridge
import SU3

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace SU3

/-!
# Diagonal SU(3) Torus Decoder

This file gives the algebraic side of the torus bridge: the same two-angle
parameter `TorusAngle` used by the 4D geometric torus chart is decoded into the
standard diagonal maximal torus of `SU(3)`.

The third phase is forced to be the negative sum of the first two, so the
determinant is exactly `1`.
-/

/-- Unit complex phase written in trigonometric form. -/
def phase (t : ℝ) : ℂ :=
  Real.cos t + Real.sin t * Complex.I

theorem phase_zero : phase 0 = 1 := by
  simp [phase]

theorem phase_neg (t : ℝ) : phase (-t) = star (phase t) := by
  apply Complex.ext <;> simp [phase]

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  apply Complex.ext <;>
    simp [phase, Real.cos_add, Real.sin_add, mul_add, add_mul, sub_eq_add_neg]

theorem phase_starRingEnd_mul_self (t : ℝ) :
    (starRingEnd ℂ) (phase t) * phase t = 1 := by
  change star (phase t) * phase t = 1
  rw [← phase_neg, ← phase_add]
  have hsum : -t + t = 0 := by ring
  rw [hsum, phase_zero]

theorem phase_mul_starRingEnd_self (t : ℝ) :
    phase t * (starRingEnd ℂ) (phase t) = 1 := by
  rw [mul_comm, phase_starRingEnd_mul_self]

theorem phase_star_mul_self (t : ℝ) : star (phase t) * phase t = 1 := by
  simpa using phase_starRingEnd_mul_self t

theorem phase_mul_star_self (t : ℝ) : phase t * star (phase t) = 1 := by
  simpa using phase_mul_starRingEnd_self t

/-- The diagonal maximal-torus matrix in `SU(3)` using the shared two-angle parameter. -/
def diagonalTorusMatrix (theta : MassGapB4DVortex.TorusAngle) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![phase (theta 0), 0, 0;
    0, phase (theta 1), 0;
    0, 0, phase (-(theta 0 + theta 1))]

theorem diagonalTorusMatrix_mem_unitaryGroup
    (theta : MassGapB4DVortex.TorusAngle) :
    diagonalTorusMatrix theta ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTorusMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      phase_mul_starRingEnd_self]

theorem diagonalTorusMatrix_det
    (theta : MassGapB4DVortex.TorusAngle) :
    (diagonalTorusMatrix theta).det = 1 := by
  have hprod : phase (theta 0) * phase (theta 1) * phase (-(theta 0 + theta 1)) = 1 := by
    calc
      phase (theta 0) * phase (theta 1) * phase (-(theta 0 + theta 1))
          = phase (theta 0 + theta 1) * phase (-(theta 0 + theta 1)) := by
              rw [← phase_add]
      _ = phase ((theta 0 + theta 1) + (-(theta 0 + theta 1))) := by
              rw [← phase_add]
      _ = 1 := by
              have hsum : (theta 0 + theta 1) + (-(theta 0 + theta 1)) = 0 := by ring
              rw [hsum, phase_zero]
  simpa [diagonalTorusMatrix, Matrix.det_fin_three, mul_assoc] using hprod

/-- The shared-angle diagonal torus, now packaged as an actual `SU3` element. -/
def diagonalTorus (theta : MassGapB4DVortex.TorusAngle) : SU3 := by
  refine ⟨diagonalTorusMatrix theta, diagonalTorusMatrix_mem_unitaryGroup theta,
    diagonalTorusMatrix_det theta⟩

theorem diagonalTorus_norm_preserving
    (theta : MassGapB4DVortex.TorusAngle) (ψ : EuclideanSpace ℂ (Fin 3)) :
    ‖SU3.fundamentalComplexLinearIsometryEquiv (diagonalTorus theta) ψ‖ = ‖ψ‖ := by
  exact (SU3.fundamentalComplexLinearIsometryEquiv (diagonalTorus theta)).norm_map ψ

end SU3