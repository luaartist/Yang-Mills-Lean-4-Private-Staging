import SU3WeightBiasCompass
import QuantumInfinityHarness

namespace SU3CompassAxiomHarness

open SU3WeightBiasCompass

/-!
# SU(3) Compass Axiom Harness

This module connects three existing pieces without claiming a new proof of the
SU(3) connected-normal-subgroup statement:

* the weight/bias compass map into Gell-Mann directions,
* the canonical quantum-infinity continuum staging harness, and
* the current named axiom `SU3Assumptions.no_normal_subgroups`.

The point is dependency transparency.  Downstream code can use a theorem shaped
around the compass/Gell-Mann harness today, and `#print axioms` will still show
the exact remaining SU(3) theorem gap.  If the Lie-subgroup-to-Lie-ideal bridge
is later formalized, this module should survive with the same public theorem
names while the axiom dependency disappears.
-/

/-- The theorem shape supplied by the current named SU(3) axiom. -/
def NormalSubgroupConclusion (H : Subgroup SU3) : Prop :=
  H = ⊥ ∨ H = ⊤

/-- Compass/Gell-Mann/continuum harness data before any claim about normal subgroups. -/
structure GellMannCompassInfinityHarness where
  compass : CompassState
  continuum : ContinuumLiftObligations
  rayMatrix : Ray → Matrix (Fin 3) (Fin 3) ℂ
  rayMatrix_eq_gellMann : ∀ r, rayMatrix r = rayGellMannMatrix r

/-- The continuum obligations expected from the infinity harness side. -/
def GellMannCompassInfinityHarness.infinityObligations
    (A : GellMannCompassInfinityHarness) : Prop :=
  A.continuum.osterwalder_schrader.allObligations ∧
    A.continuum.wightman_limit.allObligations

/-- Canonical zero-bias compass harness over the compiled nat-infinite continuum scaffold. -/
noncomputable def canonicalZeroCompassHarness (anchor : SU3Weights.Weight) :
    GellMannCompassInfinityHarness where
  compass := zeroCompassState anchor
  continuum := natInfiniteContinuumLiftObligations
  rayMatrix := rayGellMannMatrix
  rayMatrix_eq_gellMann := fun _ => rfl

theorem canonicalZeroCompassHarness_infinityObligations
    (anchor : SU3Weights.Weight) :
    (canonicalZeroCompassHarness anchor).infinityObligations := by
  exact natInfiniteContinuumLiftObligations_bridge_obligations_hold

theorem canonicalZeroCompassHarness_rayMatrix_eq
    (anchor : SU3Weights.Weight) (r : Ray) :
    (canonicalZeroCompassHarness anchor).rayMatrix r = rayGellMannMatrix r := by
  rfl

/-- The compass harness can use the current SU(3) normal-subgroup axiom transparently. -/
theorem no_normal_subgroups_through_compass
    (_A : GellMannCompassInfinityHarness) :
    ∀ (H : Subgroup SU3),
      H.Normal → IsClosed (H : Set SU3) →
        MillenniumYangMillsDefs.IsConnected (H : Set SU3) →
        NormalSubgroupConclusion H := by
  intro H h_normal h_closed h_connected
  exact SU3Assumptions.no_normal_subgroups H h_normal h_closed h_connected

/-- Canonical zero-bias specialization of the same axiom-carrier theorem. -/
theorem canonicalZeroCompass_no_normal_subgroups
    (anchor : SU3Weights.Weight) :
    ∀ (H : Subgroup SU3),
      H.Normal → IsClosed (H : Set SU3) →
        MillenniumYangMillsDefs.IsConnected (H : Set SU3) →
        NormalSubgroupConclusion H :=
  no_normal_subgroups_through_compass (canonicalZeroCompassHarness anchor)

/-- The Gell-Mann map used by the compass preserves the key ray-bracket data. -/
theorem compass_gellMann_bracket_data :
    SU3.su3StructureConstant
        (rayAdjointIndex 0) (rayAdjointIndex 1) (rayAdjointIndex 2) = 1 ∧
      SU3.su3StructureConstant
        (rayAdjointIndex 3) (rayAdjointIndex 4) reservedCartanIndex = Real.sqrt 3 / 2 ∧
      SU3.su3StructureConstant
        (rayAdjointIndex 5) (rayAdjointIndex 6) reservedCartanIndex = Real.sqrt 3 / 2 := by
  exact ⟨ray_012_structureConstant, ray_34_reserved_structureConstant,
    ray_56_reserved_structureConstant⟩

end SU3CompassAxiomHarness
