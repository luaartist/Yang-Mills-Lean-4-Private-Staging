import FiniteLatticeLinks
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure

namespace WilsonRPProbe.InvInvariant

open MeasureTheory Measure FiniteLatticeLinks

noncomputable def inputs : SU3OptionAHaarInputs := su3OptionAHaarInputs

example : True := by
  letI : MeasurableSpace SU3 := inputs.measurableSpace
  letI : BorelSpace SU3 := inputs.borelSpace
  letI : IsTopologicalGroup SU3 := inputs.topologicalGroup
  letI hHaar : IsHaarMeasure inputs.haarMeasure := by
    show IsHaarMeasure (Measure.haarMeasure inputs.positiveCompactTop)
    infer_instance
  letI hProb : IsProbabilityMeasure inputs.haarMeasure := inputs.probability
  letI hRight : IsMulRightInvariant inputs.haarMeasure := inputs.rightInvariant
  letI hInvLeft : IsMulLeftInvariant inputs.haarMeasure.inv := inferInstance
  letI hInvProb : IsProbabilityMeasure inputs.haarMeasure.inv := by
    refine ⟨?_⟩
    rw [Measure.inv_apply, Set.inv_univ]
    exact hProb.measure_univ
  letI hInvFinite : IsFiniteMeasureOnCompacts inputs.haarMeasure.inv := inferInstance
  letI hInvOpen : IsOpenPosMeasure inputs.haarMeasure.inv := inferInstance
  letI hInvHaar : IsHaarMeasure inputs.haarMeasure.inv := ⟨⟩
  have hEq : inputs.haarMeasure.inv = inputs.haarMeasure :=
    isHaarMeasure_eq_of_isProbabilityMeasure inputs.haarMeasure.inv inputs.haarMeasure
  have hInv : IsInvInvariant inputs.haarMeasure := ⟨hEq⟩
  trivial

end WilsonRPProbe.InvInvariant
