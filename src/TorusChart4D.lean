import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MassGapB4DVortexBridge

open BigOperators

noncomputable section

namespace MassGapB4DVortex

/-!
# Explicit 4D Torus Chart

This file turns the existing `InnerVacuumTorus` placeholder into a concrete chart
surface. The chart is the standard donut parameterization lifted into the
four-coordinate shell model already used by `MassGapB4DVortexBridge`.
-/

/-- Standard torus chart inside the four-coordinate shell model. -/
def standardTorusChart (majorRadius minorRadius : ℝ) (theta : TorusAngle) : FourPoint
  | 0 => (majorRadius + minorRadius * Real.cos (theta 1)) * Real.cos (theta 0)
  | 1 => (majorRadius + minorRadius * Real.cos (theta 1)) * Real.sin (theta 0)
  | 2 => minorRadius * Real.sin (theta 1)
  | 3 => 0

theorem sqNorm4_standardTorusChart (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    sqNorm4 (standardTorusChart majorRadius minorRadius theta) =
      majorRadius ^ 2 + minorRadius ^ 2 +
        2 * majorRadius * minorRadius * Real.cos (theta 1) := by
  have hTrig0 : Real.cos (theta 0) ^ 2 + Real.sin (theta 0) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (theta 0)]
  have hTrig1 : Real.cos (theta 1) ^ 2 + Real.sin (theta 1) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (theta 1)]
  calc
    sqNorm4 (standardTorusChart majorRadius minorRadius theta)
        = (majorRadius + minorRadius * Real.cos (theta 1)) ^ 2 *
            (Real.cos (theta 0) ^ 2 + Real.sin (theta 0) ^ 2) +
          minorRadius ^ 2 * Real.sin (theta 1) ^ 2 := by
            unfold sqNorm4 standardTorusChart
            simp [Fin.sum_univ_four, pow_two]
            ring
    _ = (majorRadius + minorRadius * Real.cos (theta 1)) ^ 2 +
          minorRadius ^ 2 * Real.sin (theta 1) ^ 2 := by
            rw [hTrig0]
            ring
    _ = majorRadius ^ 2 +
          2 * majorRadius * minorRadius * Real.cos (theta 1) +
          minorRadius ^ 2 * Real.cos (theta 1) ^ 2 +
          minorRadius ^ 2 * Real.sin (theta 1) ^ 2 := by
            ring
    _ = majorRadius ^ 2 +
          2 * majorRadius * minorRadius * Real.cos (theta 1) +
          minorRadius ^ 2 * (Real.cos (theta 1) ^ 2 + Real.sin (theta 1) ^ 2) := by
            ring
    _ = majorRadius ^ 2 + minorRadius ^ 2 +
          2 * majorRadius * minorRadius * Real.cos (theta 1) := by
            rw [hTrig1]
            ring

theorem sqNorm4_standardTorusChart_le
    {majorRadius minorRadius : ℝ}
    (hMajorNonneg : 0 ≤ majorRadius)
    (hMinorNonneg : 0 ≤ minorRadius)
    (theta : TorusAngle) :
    sqNorm4 (standardTorusChart majorRadius minorRadius theta) ≤
      (majorRadius + minorRadius) ^ 2 := by
  rw [sqNorm4_standardTorusChart]
  have hcos : Real.cos (theta 1) ≤ 1 := Real.cos_le_one (theta 1)
  have hCoeffNonneg : 0 ≤ 2 * majorRadius * minorRadius := by
    nlinarith
  have hTerm : 2 * majorRadius * minorRadius * Real.cos (theta 1) ≤
      2 * majorRadius * minorRadius := by
    have hMul := mul_le_mul_of_nonneg_left hcos hCoeffNonneg
    simpa [mul_assoc] using hMul
  nlinarith [hTerm]

theorem standardTorusChart_inside_shell
    (shell : OSShell4D)
    {majorRadius minorRadius : ℝ}
    (hMajorNonneg : 0 ≤ majorRadius)
    (hMinorNonneg : 0 ≤ minorRadius)
    (hFits : majorRadius + minorRadius ≤ shell.radius)
    (theta : TorusAngle) :
    insideNaturalSphere shell.radius (standardTorusChart majorRadius minorRadius theta) := by
  unfold insideNaturalSphere
  have hbound := sqNorm4_standardTorusChart_le hMajorNonneg hMinorNonneg theta
  have hsquare : (majorRadius + minorRadius) ^ 2 ≤ shell.radius ^ 2 := by
    nlinarith [hFits, hMajorNonneg, hMinorNonneg, le_of_lt shell.radius_pos]
  exact le_trans hbound hsquare

/-- Constant nonzero gravitational field used as a minimal non-emptiness witness. -/
def uniformGravitationalField (strength : ℝ) : FourPoint → ℝ :=
  fun _ => strength

theorem uniformGravitationalField_nonempty
    {strength : ℝ} (hStrength : strength ≠ 0) :
    ∃ x, uniformGravitationalField strength x ≠ 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simpa [uniformGravitationalField] using hStrength

/-- Concrete inner-torus witness built from the standard torus chart. -/
def standardInnerVacuumTorus
    (shell : OSShell4D)
    (majorRadius minorRadius fieldStrength : ℝ)
    (hMajorPos : 0 < majorRadius)
    (hMinorPos : 0 < minorRadius)
    (hMinorLtMajor : minorRadius < majorRadius)
    (hFits : majorRadius + minorRadius ≤ shell.radius)
    (hField : fieldStrength ≠ 0) :
    InnerVacuumTorus shell where
  majorRadius := majorRadius
  minorRadius := minorRadius
  majorRadius_pos := hMajorPos
  minorRadius_pos := hMinorPos
  minor_lt_major := hMinorLtMajor
  chart := standardTorusChart majorRadius minorRadius
  chart_inside_shell :=
    standardTorusChart_inside_shell shell (le_of_lt hMajorPos) (le_of_lt hMinorPos) hFits
  flatVacuumChart := standardTorusChart majorRadius minorRadius
  gravitationalField := uniformGravitationalField fieldStrength
  gravitational_nonempty := uniformGravitationalField_nonempty hField

theorem standardInnerVacuumTorus_vacuum_not_empty
    (shell : OSShell4D)
    (majorRadius minorRadius fieldStrength : ℝ)
    (hMajorPos : 0 < majorRadius)
    (hMinorPos : 0 < minorRadius)
    (hMinorLtMajor : minorRadius < majorRadius)
    (hFits : majorRadius + minorRadius ≤ shell.radius)
    (hField : fieldStrength ≠ 0) :
    ∃ x,
      (standardInnerVacuumTorus shell majorRadius minorRadius fieldStrength
        hMajorPos hMinorPos hMinorLtMajor hFits hField).gravitationalField x ≠ 0 := by
  simpa [standardInnerVacuumTorus]
    using uniformGravitationalField_nonempty (strength := fieldStrength) hField

end MassGapB4DVortex