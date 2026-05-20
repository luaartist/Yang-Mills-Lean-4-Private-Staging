import MassGapBMethodologyBridge
import ContinuumMassGapProgram
import SpectralExclusionPort

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace MassGapBForwardChain

/--
Endpoint-facing package for the user's Mass-Gap-B methodology.

This is intentionally a record of named inputs, not a hidden theorem claim:
the finite Layer-7/Layer-8 pieces are already compiled through
`MassGapBMethodologyBridge`, while the continuum lift, Wightman obligations,
spectral exclusion, and finite-mass bound remain explicit fields.
-/
structure EndpointInputs (G : Type) [CompactSimpleGaugeGroup G] where
  Q : ∀ N, Z3TernaryInvariant N
  a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q
  lift : ContinuumLiftObligations
  h_os : lift.osterwalder_schrader.allObligations
  h_w : lift.wightman_limit.allObligations
  /-- The A1-prime continuum gap is the same gap carried by the continuum lift. -/
  a1_gap_eq_lift_gap :
    a1.toContinuumPersistenceCertificate.continuum_gap.val =
      lift.uniform_spectral_bound.inherited_gap
  qft : QuantumYangMillsTheory G
  alignment : ContinuumQFTQuadraticAlignment G lift qft
  spectral_port : SpectralExclusionPortSurface G qft
    lift.uniform_spectral_bound.inherited_gap
  psi₁ : qft.hilbertSpace
  psi₂ : qft.hilbertSpace
  states_distinct : psi₁ ≠ psi₂
  mass_bound : ℝ
  mass_bound_pos : 0 < mass_bound
  mass_bound_dominates : ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound

namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/-- The Mass-Gap-B A1-prime continuum gap is positive. -/
theorem a1_gap_positive (I : EndpointInputs G) :
    0 < I.a1.toContinuumPersistenceCertificate.continuum_gap.val :=
  I.a1.continuum_gap_positive

/-- The A1-prime continuum gap agrees with the finite projected gap through the lift. -/
theorem a1_gap_eq_finiteProjectedGap (I : EndpointInputs G) :
    I.a1.toContinuumPersistenceCertificate.continuum_gap.val =
      finiteProjectedGapCertificate.gap := by
  rw [I.a1_gap_eq_lift_gap, I.lift.uniform_spectral_bound.inherited_gap_eq_finite_gap]

/-- Convert the spectral port into the project's Clay-facing spectrum certificate. -/
def spectralExclusion (I : EndpointInputs G) :
    HamiltonianSpectralExclusionCertificate G I.qft
      I.lift.uniform_spectral_bound.inherited_gap :=
  I.spectral_port.toHamiltonianSpectralExclusionCertificate

/-- Materialise the existing reverse chain from the Mass-Gap-B endpoint inputs. -/
def toReverseChain (I : EndpointInputs G) : ClayMillenniumReverseChain G where
  reconstruction :=
    { lift := I.lift
      os_discharged := I.h_os
      w_discharged := I.h_w }
  qft := I.qft
  alignment := I.alignment
  spectral_exclusion := I.spectralExclusion
  existence_atom :=
    BackwardClayExistenceAtom.ofDistinctStates I.qft I.psi₁ I.psi₂ I.states_distinct
  finite_mass_atom :=
    { bound := I.mass_bound
      bound_pos := I.mass_bound_pos
      bound_dominates := I.mass_bound_dominates }

/-- The assembled inputs prove the compact-gauge-group core endpoint. -/
theorem proves_core_endpoint (I : EndpointInputs G) :
    CoreYangMillsExistenceAndMassGap G :=
  I.toReverseChain.proves_core_endpoint

/-- The assembled inputs prove the simple-gauge-group Millennium endpoint. -/
theorem proves_target (I : EndpointInputs G) :
    YangMillsExistenceAndMassGap G :=
  I.toReverseChain.proves_target

/-- The endpoint chain also preserves the finite projected gap equality. -/
theorem endpoint_gap_eq_finiteProjectedGap (I : EndpointInputs G) :
    I.toReverseChain.reconstruction.lift.uniform_spectral_bound.inherited_gap =
      finiteProjectedGapCertificate.gap :=
  I.toReverseChain.gap_eq_finiteProjectedGap

/--
Optional clustering output: if a Clay-level lemma says spectral mass gap implies
clustering for this QFT, the Mass-Gap-B endpoint inputs yield clustering at the
inherited gap.
-/
theorem yields_clustering (I : EndpointInputs G)
    (h_implies : MassGapImpliesClustering G I.qft) :
    ClusteringProperty G I.qft I.lift.uniform_spectral_bound.inherited_gap :=
  I.toReverseChain.yields_clustering h_implies

end EndpointInputs

end MassGapBForwardChain
