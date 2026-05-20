import Phase4cA1CanonicalScaffold

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

/-!
# Phase 5 QFT Axiom Stub

This module makes the Branch-B frontier machine-visible without adding kernel
axioms. The structure below names the remaining QFT-side obligations as data:
a concrete quantum Yang-Mills theory, its continuum alignment, spectral port,
distinct states, and finite mass bound.
-/

/--
Named Branch-B obligation bundle over a fixed reconstruction seam. This is a
stub surface only: constructing a value requires supplying all QFT data and
proofs explicitly.
-/
structure QuantumYangMillsTheoryAxioms
    (G : Type) [CompactSimpleGaugeGroup G]
    (R : BackwardReconstructionSeam) where
  qft : QuantumYangMillsTheory G
  alignment : ContinuumQFTQuadraticAlignment G R.lift qft
  spectral_port : SpectralExclusionPortSurface G qft
    R.lift.uniform_spectral_bound.inherited_gap
  psi₁ : qft.hilbertSpace
  psi₂ : qft.hilbertSpace
  states_distinct : psi₁ ≠ psi₂
  mass_bound : ℝ
  mass_bound_pos : 0 < mass_bound
  mass_bound_dominates :
    ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound

namespace QuantumYangMillsTheoryAxioms

variable {G : Type} [CompactSimpleGaugeGroup G]
variable {R : BackwardReconstructionSeam}

/-- Package the named Branch-B obligations as the existing existence atom. -/
def toExistenceAtom (B : QuantumYangMillsTheoryAxioms G R) :
    BackwardClayExistenceAtom G B.qft :=
  BackwardClayExistenceAtom.ofDistinctStates B.qft B.psi₁ B.psi₂ B.states_distinct

/-- Package the named Branch-B finite-mass data as the existing finite-mass atom. -/
def toFiniteMassAtom (B : QuantumYangMillsTheoryAxioms G R) :
    BackwardFiniteMassAtom G B.qft where
  bound := B.mass_bound
  bound_pos := B.mass_bound_pos
  bound_dominates := B.mass_bound_dominates

/--
Feed the Branch-B bundle into the endpoint after the Phase 4c canonical A1
scaffold. The A1/lift gap equality remains a separate explicit argument.
-/
def toEndpointInputs
    (B : QuantumYangMillsTheoryAxioms G R)
    (a1_gap_eq_lift_gap :
      phase4cCanonicalA1Scaffold.toContinuumPersistenceCertificate.continuum_gap.val =
        R.lift.uniform_spectral_bound.inherited_gap) :
    MassGapBForwardChain.EndpointInputs G :=
  MassGapBForwardChain.EndpointInputs.ofCanonicalA1Scaffold R a1_gap_eq_lift_gap
    B.qft B.alignment B.spectral_port B.psi₁ B.psi₂ B.states_distinct
    B.mass_bound B.mass_bound_pos B.mass_bound_dominates

@[simp] theorem toEndpointInputs_qft
    (B : QuantumYangMillsTheoryAxioms G R)
    (a1_gap_eq_lift_gap :
      phase4cCanonicalA1Scaffold.toContinuumPersistenceCertificate.continuum_gap.val =
        R.lift.uniform_spectral_bound.inherited_gap) :
    (B.toEndpointInputs a1_gap_eq_lift_gap).qft = B.qft :=
  rfl

end QuantumYangMillsTheoryAxioms

end
