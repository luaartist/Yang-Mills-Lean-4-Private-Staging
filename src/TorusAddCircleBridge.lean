import Mathlib.Topology.Instances.AddCircle.Real
import TorusChart4D

noncomputable section

namespace MassGapB4DVortex

/-!
# Torus AddCircle Bridge

This file records the quotient-facing bridge from the raw coordinate chart
`TorusAngle = Fin 2 → ℝ` to Mathlib's additive torus language.

The key Step 1 object is the descended chart
`AddCircle (2π) × AddCircle (2π) → FourPoint`, built from the coordinatewise
periodicity of `standardTorusChart`.
-/

/-- The two-dimensional additive torus with period `2π` in each coordinate. -/
abbrev AddCircleTorus2 : Type :=
  AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Project a raw torus angle into the quotient torus `AddCircle × AddCircle`. -/
def toAddCircleTorus2 (theta : TorusAngle) : AddCircleTorus2 :=
  ((theta 0 : AddCircle (2 * Real.pi)), (theta 1 : AddCircle (2 * Real.pi)))

/-- Assemble a raw torus angle from its two real coordinates. -/
def pairAngle (theta0 theta1 : ℝ) : TorusAngle :=
  fun
  | 0 => theta0
  | 1 => theta1

/-- Add one `2π` period to the first torus coordinate. -/
def addTheta0Period (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => theta 0 + 2 * Real.pi
  | 1 => theta 1

/-- Add one `2π` period to the second torus coordinate. -/
def addTheta1Period (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => theta 0
  | 1 => theta 1 + 2 * Real.pi

theorem pairAngle_addTheta0_zsmul_period
    (majorRadius minorRadius theta0 theta1 : ℝ) (n : ℤ) :
    standardTorusChart majorRadius minorRadius
        (pairAngle (theta0 + n * (2 * Real.pi)) theta1) =
      standardTorusChart majorRadius minorRadius (pairAngle theta0 theta1) := by
  funext i
  fin_cases i <;>
    simp [pairAngle, standardTorusChart, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

theorem pairAngle_addTheta1_zsmul_period
    (majorRadius minorRadius theta0 theta1 : ℝ) (n : ℤ) :
    standardTorusChart majorRadius minorRadius
        (pairAngle theta0 (theta1 + n * (2 * Real.pi))) =
      standardTorusChart majorRadius minorRadius (pairAngle theta0 theta1) := by
  funext i
  fin_cases i <;>
    simp [pairAngle, standardTorusChart, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

@[simp] theorem toAddCircleTorus2_addTheta0Period (theta : TorusAngle) :
    toAddCircleTorus2 (addTheta0Period theta) = toAddCircleTorus2 theta := by
  unfold toAddCircleTorus2 addTheta0Period
  ext <;> simp

@[simp] theorem toAddCircleTorus2_addTheta1Period (theta : TorusAngle) :
    toAddCircleTorus2 (addTheta1Period theta) = toAddCircleTorus2 theta := by
  unfold toAddCircleTorus2 addTheta1Period
  ext <;> simp

theorem standardTorusChart_addTheta0Period
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    standardTorusChart majorRadius minorRadius (addTheta0Period theta) =
      standardTorusChart majorRadius minorRadius theta := by
  funext i
  fin_cases i <;>
    simp [standardTorusChart, addTheta0Period, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem standardTorusChart_addTheta1Period
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    standardTorusChart majorRadius minorRadius (addTheta1Period theta) =
      standardTorusChart majorRadius minorRadius theta := by
  funext i
  fin_cases i <;>
    simp [standardTorusChart, addTheta1Period, Real.cos_add_two_pi, Real.sin_add_two_pi]

/--
The raw torus chart is constant on the two basic period generators, which is
the exact well-definedness data needed for descent to `AddCircle × AddCircle`.
-/
theorem standardTorusChart_respects_coordinate_periods
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    standardTorusChart majorRadius minorRadius (addTheta0Period theta) =
      standardTorusChart majorRadius minorRadius theta ∧
    standardTorusChart majorRadius minorRadius (addTheta1Period theta) =
      standardTorusChart majorRadius minorRadius theta := by
  constructor
  · exact standardTorusChart_addTheta0Period majorRadius minorRadius theta
  · exact standardTorusChart_addTheta1Period majorRadius minorRadius theta

/--
The torus chart descended to the quotient torus `AddCircle (2π) × AddCircle (2π)`.
This is the usable quotient-level map built from the coordinatewise periodicity.
-/
def descendedStandardTorusChart (majorRadius minorRadius : ℝ) : AddCircleTorus2 → FourPoint :=
  fun q =>
    Quotient.liftOn q.1
      (fun theta0 =>
        Quotient.liftOn q.2
          (fun theta1 => standardTorusChart majorRadius minorRadius (pairAngle theta0 theta1))
          (fun theta1a theta1b htheta1 => by
            have htheta1' : -theta1a + theta1b ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
              QuotientAddGroup.leftRel_apply.mp htheta1
            let n : ℤ := Classical.choose (AddSubgroup.mem_zmultiples_iff.mp htheta1')
            have hn : n • (2 * Real.pi) = -theta1a + theta1b :=
              Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp htheta1')
            have hn' : (n : ℝ) * (2 * Real.pi) = -theta1a + theta1b := by
              simpa [n, zsmul_eq_mul] using hn
            have hperiod : theta1b = theta1a + n * (2 * Real.pi) := by
              linarith [hn']
            simpa [hperiod] using
              (pairAngle_addTheta1_zsmul_period majorRadius minorRadius theta0 theta1a n).symm))
      (fun theta0a theta0b htheta0 => by
        have htheta0' : -theta0a + theta0b ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
          QuotientAddGroup.leftRel_apply.mp htheta0
        let n : ℤ := Classical.choose (AddSubgroup.mem_zmultiples_iff.mp htheta0')
        have hn : n • (2 * Real.pi) = -theta0a + theta0b :=
          Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp htheta0')
        have hn' : (n : ℝ) * (2 * Real.pi) = -theta0a + theta0b := by
          simpa [n, zsmul_eq_mul] using hn
        have hperiod : theta0b = theta0a + n * (2 * Real.pi) := by
          linarith [hn']
        refine Quotient.inductionOn q.2 ?_
        intro theta1
        simpa [hperiod] using
          (pairAngle_addTheta0_zsmul_period majorRadius minorRadius theta0a theta1 n).symm)

@[simp] theorem descendedStandardTorusChart_toAddCircleTorus2
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    descendedStandardTorusChart majorRadius minorRadius (toAddCircleTorus2 theta) =
      standardTorusChart majorRadius minorRadius theta := by
  unfold descendedStandardTorusChart toAddCircleTorus2
  rfl

end MassGapB4DVortex
