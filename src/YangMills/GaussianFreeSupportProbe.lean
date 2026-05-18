import SU3CompassAxiomHarness
import DouglasTier3Bridge
import MassGapB4DVortexBridge
import GaussianFlowSurgery

open Filter Topology
open scoped BigOperators

namespace GaussianFreeSupportProbe

open MassGapB4DVortex

/-!
# Gaussian-Free Support Probe

This module records the safe part of the Gaussian/free-field probe.

The external Gaussian/GFF repositories are useful theorem fuel for OS patterns,
Gaussian moments, Wick bounds, and regularity control.  They are not treated here
as a proof of interacting four-dimensional Yang--Mills, and they do not discharge
the named SU(3) normal-subgroup axiom carried by `SU3CompassAxiomHarness`.

The proved contribution below is finite and local: for a 729-flavor kappa-speed
profile, every frame displacement, and hence the finite total displacement,
vanishes as the time parameter tends to zero.  This is the theorem-shaped part of
the intuition that a kappa-synchronous finite frame can collapse to a Hamiltonian
boundary point.  Any continuum/infinite-volume upgrade still has to pass through
the existing `GaussianProjectionSurvival` and spectral-bound survival fields.
-/

/-- The standard route records GFF as an OS laboratory, not an interacting YM proof. -/
theorem standardRoute_gff_caveat :
    ClayStandardRoute.gff4dOSEntry.caveat =
      "Gaussian/free-field results must not be mistaken for interacting 4D Yang-Mills." := by
  rfl

/-- The Tier-3 OSforGFF entry is explicitly free-field/GFF, not interacting YM. -/
theorem tier3_osForGFF_caveat :
    DouglasTier3Bridge.osForGFFEntry.caveat =
      "Master theorem depends on schwartz_nuclear, minlos_theorem, and differentiable_analyticAt_finDim; it is free-field/GFF, not interacting Yang--Mills." := by
  rfl

/-- The Gaussian field repository is tracked as regularity fuel, not as the final endpoint. -/
theorem tier3_gaussianField_regularities :
    DouglasTier3Bridge.gaussianFieldEntry.clayUse =
      "candidate W6 regularity source through Gaussian moment, Wick, finite-lattice density, and nuclear construction surfaces" := by
  rfl

/-- Displacement of one flavor frame at time `t`. -/
def frameDisplacement (P : KappaSpeedProfile) (f : Flavor729) (t : ℝ) : ℝ :=
  P.speed f * t

/-- Total displacement of all 729 flavor frames at time `t`. -/
noncomputable def totalFrameDisplacement (P : KappaSpeedProfile) (t : ℝ) : ℝ :=
  ∑ f : Flavor729, frameDisplacement P f t

/-- Each kappa-speed frame vanishes at the zero-time boundary. -/
theorem frameDisplacement_tendsto_zero
    (P : KappaSpeedProfile) (f : Flavor729) :
    Filter.Tendsto (fun t : ℝ => frameDisplacement P f t) (𝓝 0) (𝓝 0) := by
  unfold frameDisplacement
  rw [P.all_flavors_at_kappa f]
  have h : Filter.Tendsto (fun t : ℝ => P.kappa * t) (𝓝 0) (𝓝 (P.kappa * 0)) := by
    exact tendsto_const_nhds.mul tendsto_id
  simpa using h

/-- A small finite-sum limit lemma specialized to linear zero-time collapse. -/
lemma tendsto_finset_linear_sum_zero {ι : Type} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) :
    Filter.Tendsto (fun t : ℝ => s.sum (fun i => a i * t)) (𝓝 0) (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi ih =>
      have hterm : Filter.Tendsto (fun t : ℝ => a i * t) (𝓝 0) (𝓝 0) := by
        have h : Filter.Tendsto (fun t : ℝ => a i * t) (𝓝 0) (𝓝 (a i * 0)) := by
          exact tendsto_const_nhds.mul tendsto_id
        simpa using h
      simpa [Finset.sum_insert hi] using hterm.add ih

/-- The finite 729-frame total displacement also vanishes at the zero-time boundary. -/
theorem totalFrameDisplacement_tendsto_zero
    (P : KappaSpeedProfile) :
    Filter.Tendsto (fun t : ℝ => totalFrameDisplacement P t) (𝓝 0) (𝓝 0) := by
  simpa [totalFrameDisplacement, frameDisplacement] using
    tendsto_finset_linear_sum_zero (s := Finset.univ) (a := P.speed)

/-- The finite 729-frame side still exports exactly the established cardinality. -/
theorem flavor729_cardinality : Fintype.card Flavor729 = 729 :=
  MassGapB4DVortex.flavor_cardinality

/--
The bridge theorem remains deliberately separate from the SU(3) axiom carrier:
the pure Gell-Mann bracket data are available without invoking the normal-subgroup
axiom, while the normal-subgroup conclusion is still carried transparently in
`SU3CompassAxiomHarness`.
-/
def GellMannBracketDataAvailable : Prop :=
  SU3.su3StructureConstant
      (SU3WeightBiasCompass.rayAdjointIndex 0) (SU3WeightBiasCompass.rayAdjointIndex 1)
      (SU3WeightBiasCompass.rayAdjointIndex 2) = 1 ∧
    SU3.su3StructureConstant
        (SU3WeightBiasCompass.rayAdjointIndex 3) (SU3WeightBiasCompass.rayAdjointIndex 4)
        SU3WeightBiasCompass.reservedCartanIndex = Real.sqrt 3 / 2 ∧
      SU3.su3StructureConstant
        (SU3WeightBiasCompass.rayAdjointIndex 5) (SU3WeightBiasCompass.rayAdjointIndex 6)
        SU3WeightBiasCompass.reservedCartanIndex = Real.sqrt 3 / 2

theorem gellMann_bracket_data_available : GellMannBracketDataAvailable :=
  SU3CompassAxiomHarness.compass_gellMann_bracket_data

end GaussianFreeSupportProbe