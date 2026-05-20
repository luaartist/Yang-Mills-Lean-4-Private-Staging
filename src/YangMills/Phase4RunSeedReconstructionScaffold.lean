import Phase3WightmanLimitScaffold
import MassGapBForwardChain

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

/-!
# Phase 4 RunSeed Reconstruction Scaffold

This module records the first upstream RunSeed boundary after the Phase 3
reconstruction-lift scaffold is complete. It turns the completed Phase 3 chain
into the existing `BackwardReconstructionSeam`, then exposes an endpoint-input
constructor that keeps every remaining upstream datum explicit.
-/

/--
The completed Phase 3 scaffold chain supplies exactly the reconstruction seam:
the lift bundle plus the discharged OS and Wightman obligations.
-/
def Phase3WightmanLimitScaffold.toBackwardReconstructionSeam
    {S : Phase3ReconstructionLiftScaffold}
    {U : Phase3UniformSpectralBoundScaffold S}
    {O : Phase3OsterwalderSchraderScaffold S U}
    (W : Phase3WightmanLimitScaffold S U O) :
    BackwardReconstructionSeam where
  lift := W.toContinuumLiftObligations
  os_discharged := O.os_discharged
  w_discharged := W.w_discharged

/--
Canonical reconstruction seam supplied by the complete nat-infinite Phase 3
scaffold chain.
-/
def phase4NatInfiniteBackwardReconstructionSeamScaffold : BackwardReconstructionSeam :=
  phase3NatInfiniteWightmanLimitScaffold.toBackwardReconstructionSeam

@[simp] theorem phase4NatInfiniteBackwardReconstructionSeamScaffold_eq_natInfinite :
    phase4NatInfiniteBackwardReconstructionSeamScaffold =
      natInfiniteBackwardReconstructionSeam :=
  rfl

namespace MassGapBForwardChain
namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/--
Build endpoint inputs from an already supplied reconstruction seam. This removes
the completed Phase 3 reconstruction-lift data from the future upstream checklist
without hiding any remaining RunSeed field.
-/
def ofReconstructionScaffold
    (R : BackwardReconstructionSeam)
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (a1_gap_eq_lift_gap :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        R.lift.uniform_spectral_bound.inherited_gap)
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G R.lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      R.lift.uniform_spectral_bound.inherited_gap)
    (psi₁ : qft.hilbertSpace)
    (psi₂ : qft.hilbertSpace)
    (states_distinct : psi₁ ≠ psi₂)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    EndpointInputs G where
  Q := Q
  a1 := a1
  lift := R.lift
  h_os := R.os_discharged
  h_w := R.w_discharged
  a1_gap_eq_lift_gap := a1_gap_eq_lift_gap
  qft := qft
  alignment := alignment
  spectral_port := spectral_port
  psi₁ := psi₁
  psi₂ := psi₂
  states_distinct := states_distinct
  mass_bound := mass_bound
  mass_bound_pos := mass_bound_pos
  mass_bound_dominates := mass_bound_dominates

/--
The constructor preserves the supplied reconstruction seam definitionally.
-/
@[simp] theorem ofReconstructionScaffold_lift
    (R : BackwardReconstructionSeam)
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (a1_gap_eq_lift_gap :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        R.lift.uniform_spectral_bound.inherited_gap)
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G R.lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      R.lift.uniform_spectral_bound.inherited_gap)
    (psi₁ : qft.hilbertSpace)
    (psi₂ : qft.hilbertSpace)
    (states_distinct : psi₁ ≠ psi₂)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    (ofReconstructionScaffold R Q a1 a1_gap_eq_lift_gap qft alignment
        spectral_port psi₁ psi₂ states_distinct mass_bound mass_bound_pos
        mass_bound_dominates).lift = R.lift :=
  rfl

end EndpointInputs
end MassGapBForwardChain

end