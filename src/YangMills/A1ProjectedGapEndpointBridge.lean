import A1FinitarySpectralOptions
import Phase5QFTAxiomStub

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace MassGapBMethodology

namespace A1FiniteProjectionDominance

variable {Q : ∀ N, Z3TernaryInvariant N}

/-!
# A1 Projected-Gap Endpoint Bridge

This module turns the projected-gap route surface into the exact endpoint data
consumed by the Mass-Gap-B forward chain. The only remaining production theorem
is still the dominance/equality witness for the chosen physics-derived `Q`.
-/

/-- Use the checked projected Hamiltonian gap as the A1 continuum gap. -/
def toA1PrimeAtProjectedGap (D : A1FiniteProjectionDominance Q) :
    A1PrimeMethodologyObligations Q :=
  D.toA1UniformBoundSurface.toA1PrimeMethodologyObligations
    ⟨finiteProjectedGapCertificate.gap, cFold_le_finiteProjectedGap⟩

@[simp] theorem toA1PrimeAtProjectedGap_continuum_gap
    (D : A1FiniteProjectionDominance Q) :
    D.toA1PrimeAtProjectedGap.toContinuumPersistenceCertificate.continuum_gap.val =
      finiteProjectedGapCertificate.gap :=
  rfl

@[simp] theorem toA1PrimeAtProjectedGap_uniform_bound
    (D : A1FiniteProjectionDominance Q) :
    D.toA1PrimeAtProjectedGap.uniform_bound =
      D.toA1UniformBoundSurface.uniform_bound :=
  rfl

end A1FiniteProjectionDominance

namespace A1ProjectedGapValueFamily

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- Exact projected-gap reporting gives the endpoint-ready A1 object. -/
def toA1PrimeAtProjectedGap (E : A1ProjectedGapValueFamily Q) :
    A1PrimeMethodologyObligations Q :=
  E.toFiniteProjectionDominance.toA1PrimeAtProjectedGap

@[simp] theorem toA1PrimeAtProjectedGap_continuum_gap
    (E : A1ProjectedGapValueFamily Q) :
    E.toA1PrimeAtProjectedGap.toContinuumPersistenceCertificate.continuum_gap.val =
      finiteProjectedGapCertificate.gap :=
  rfl

end A1ProjectedGapValueFamily

end MassGapBMethodology

namespace MassGapBForwardChain
namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/--
Build endpoint inputs from a physics-derived `Q` once it satisfies the projected
finite-gap dominance route. The A1/lift gap equality is then forced by the
existing reconstruction-seam fact that the inherited gap is the finite projected
gap.
-/
def ofProjectedGapA1
    (R : BackwardReconstructionSeam)
    (Q : ∀ N, Z3TernaryInvariant N)
    (D : MassGapBMethodology.A1FiniteProjectionDominance Q)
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
  a1 := D.toA1PrimeAtProjectedGap
  lift := R.lift
  h_os := R.os_discharged
  h_w := R.w_discharged
  a1_gap_eq_lift_gap := by
    simpa using R.lift.uniform_spectral_bound.inherited_gap_eq_finite_gap.symm
  qft := qft
  alignment := alignment
  spectral_port := spectral_port
  psi₁ := psi₁
  psi₂ := psi₂
  states_distinct := states_distinct
  mass_bound := mass_bound
  mass_bound_pos := mass_bound_pos
  mass_bound_dominates := mass_bound_dominates

@[simp] theorem ofProjectedGapA1_a1
    (R : BackwardReconstructionSeam)
    (Q : ∀ N, Z3TernaryInvariant N)
    (D : MassGapBMethodology.A1FiniteProjectionDominance Q)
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
    (ofProjectedGapA1 R Q D qft alignment spectral_port psi₁ psi₂
        states_distinct mass_bound mass_bound_pos mass_bound_dominates).a1 =
      D.toA1PrimeAtProjectedGap :=
  rfl

end EndpointInputs
end MassGapBForwardChain

namespace QuantumYangMillsTheoryAxioms

variable {G : Type} [CompactSimpleGaugeGroup G]
variable {R : BackwardReconstructionSeam}

/-- Feed the Branch-B bundle into the endpoint through a projected-gap A1 route. -/
def toEndpointInputsOfProjectedGap
    (B : QuantumYangMillsTheoryAxioms G R)
    (Q : ∀ N, Z3TernaryInvariant N)
    (D : MassGapBMethodology.A1FiniteProjectionDominance Q) :
    MassGapBForwardChain.EndpointInputs G :=
  MassGapBForwardChain.EndpointInputs.ofProjectedGapA1 R Q D B.qft B.alignment
    B.spectral_port B.psi₁ B.psi₂ B.states_distinct B.mass_bound B.mass_bound_pos
    B.mass_bound_dominates

@[simp] theorem toEndpointInputsOfProjectedGap_qft
    (B : QuantumYangMillsTheoryAxioms G R)
    (Q : ∀ N, Z3TernaryInvariant N)
    (D : MassGapBMethodology.A1FiniteProjectionDominance Q) :
    (B.toEndpointInputsOfProjectedGap Q D).qft = B.qft :=
  rfl

end QuantumYangMillsTheoryAxioms

end
