import SU3NormalSubgroupLieIdeal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

open Matrix Complex MillenniumYangMillsDefs
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchUnitSphereCompactnessProbe

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

noncomputable local instance instNormedSpaceSU3LieAlgebraModel : NormedSpace ℝ SU3LieAlgebraModel where
  norm_smul_le r X := by
    simpa using (norm_smul_le (r : ℂ) (X : Mat3))

example : FiniteDimensional ℝ SU3LieAlgebraModel := by
  infer_instance

lemma su3LieAlgebraModel_properSpace : ProperSpace SU3LieAlgebraModel := by
  exact FiniteDimensional.proper ℝ SU3LieAlgebraModel

lemma unitSphere_compact :
    IsCompact (Metric.sphere (0 : SU3LieAlgebraModel) 1) := by
  haveI : ProperSpace SU3LieAlgebraModel := su3LieAlgebraModel_properSpace
  exact isCompact_sphere (0 : SU3LieAlgebraModel) 1

lemma unit_norm_set_eq_sphere :
    { X : SU3LieAlgebraModel | ‖X‖ = (1 : ℝ) } =
      Metric.sphere (0 : SU3LieAlgebraModel) 1 := by
  ext X
  simp [Metric.sphere, dist_eq_norm]

lemma unit_norm_set_compact :
    IsCompact { X : SU3LieAlgebraModel | ‖X‖ = (1 : ℝ) } := by
  rw [unit_norm_set_eq_sphere]
  exact unitSphere_compact

end SU3BottomBranchUnitSphereCompactnessProbe
