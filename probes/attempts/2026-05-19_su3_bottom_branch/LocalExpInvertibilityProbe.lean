import SU3NormalSubgroupLieIdeal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchLocalExpInvertibilityProbe

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

lemma ambient_exp_hasStrictFDerivAt_zero :
    HasStrictFDerivAt (fun X : Mat3 => NormedSpace.exp X)
      ((ContinuousLinearEquiv.refl ℝ Mat3 : Mat3 ≃L[ℝ] Mat3) : Mat3 →L[ℝ] Mat3) 0 := by
  simpa using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat3))

noncomputable def ambientExpLocalChart : OpenPartialHomeomorph Mat3 Mat3 :=
  ambient_exp_hasStrictFDerivAt_zero.toOpenPartialHomeomorph
    (fun X : Mat3 => NormedSpace.exp X)

noncomputable def ambientExpLocalInverse : Mat3 → Mat3 :=
  ambient_exp_hasStrictFDerivAt_zero.localInverse
    (fun X : Mat3 => NormedSpace.exp X) (ContinuousLinearEquiv.refl ℝ Mat3) 0

lemma ambient_exp_eventually_left_inverse :
    ∀ᶠ X in 𝓝 (0 : Mat3), ambientExpLocalInverse (NormedSpace.exp X) = X := by
  simpa [ambientExpLocalInverse] using
    ambient_exp_hasStrictFDerivAt_zero.eventually_left_inverse

lemma zero_mem_ambientExpLocalChart_source :
    (0 : Mat3) ∈ ambientExpLocalChart.source := by
  simpa [ambientExpLocalChart] using
    ambient_exp_hasStrictFDerivAt_zero.mem_toOpenPartialHomeomorph_source

lemma ambientExpLocalChart_open_source : IsOpen ambientExpLocalChart.source :=
  ambientExpLocalChart.open_source

lemma ambient_exp_injOn_source :
    Set.InjOn (fun X : Mat3 => NormedSpace.exp X) ambientExpLocalChart.source := by
  simpa [ambientExpLocalChart] using ambientExpLocalChart.injOn

noncomputable def localExpToSU3 (X : SU3LieAlgebraModel) : SU3 :=
  SU3NormalSubgroupLieIdeal.oneParamSubgroup (X : Mat3) X.property 1

def su3LieSource : Set SU3LieAlgebraModel :=
  { X | (X : Mat3) ∈ ambientExpLocalChart.source }

lemma zero_mem_su3LieSource : (0 : SU3LieAlgebraModel) ∈ su3LieSource := by
  simpa [su3LieSource] using zero_mem_ambientExpLocalChart_source

lemma su3LieSource_mem_nhds_zero : su3LieSource ∈ 𝓝 (0 : SU3LieAlgebraModel) := by
  change Subtype.val ⁻¹' ambientExpLocalChart.source ∈ 𝓝 (0 : SU3LieAlgebraModel)
  exact continuous_subtype_val.continuousAt
    (ambientExpLocalChart_open_source.mem_nhds zero_mem_ambientExpLocalChart_source)

lemma localExpToSU3_injOn_su3LieSource : Set.InjOn localExpToSU3 su3LieSource := by
  intro X hX Y hY hXY
  apply Subtype.ext
  have hmat : NormedSpace.exp (X : Mat3) = NormedSpace.exp (Y : Mat3) := by
    have hval := congrArg Subtype.val hXY
    simpa [localExpToSU3, SU3NormalSubgroupLieIdeal.oneParamSubgroup] using hval
  exact ambient_exp_injOn_source hX hY hmat

end SU3BottomBranchLocalExpInvertibilityProbe
