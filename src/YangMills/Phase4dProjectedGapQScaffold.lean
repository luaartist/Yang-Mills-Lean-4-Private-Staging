import A1ProjectedGapEndpointBridge

open MillenniumYangMills MillenniumYangMillsDefs
open TorusBranchInvariant

noncomputable section

/-!
# Phase 4d Projected-Gap Q Scaffold

This module exercises the projected-gap A1 route end to end on a concrete `Q`
family. It is still a scaffold: the torus frame is the neutral Phase 4b frame,
while `gap_value` is calibrated to the checked finite projected Hamiltonian gap.
The production theorem remains the construction of a physics-derived `Q` family
with the same projected-gap equality or dominance property.
-/

/-- Neutral torus-frame `Z₃` invariant calibrated by the checked projected gap. -/
def projectedGapZ3TernaryInvariant (N : ℕ) : Z3TernaryInvariant N :=
  mkZ3FromTorus (canonicalTorusFrameSample N) finiteProjectedGapCertificate.gap
    finiteProjectedGapCertificate.gap_pos

@[simp] theorem projectedGapZ3TernaryInvariant_gap_value (N : ℕ) :
    (projectedGapZ3TernaryInvariant N).gap_value = finiteProjectedGapCertificate.gap :=
  rfl

/-- Phase 4d scaffold: a concrete `Q` family plus exact projected-gap reporting. -/
structure Phase4dProjectedGapQScaffoldCertificate where
  torus_frame : ∀ N, TorusFrameSample N
  Q : ∀ N, Z3TernaryInvariant N
  projected_gap_family : MassGapBMethodology.A1ProjectedGapValueFamily Q

/-- Projected-gap calibrated scaffold built from the neutral torus frame. -/
def phase4dProjectedGapQScaffold : Phase4dProjectedGapQScaffoldCertificate where
  torus_frame := canonicalTorusFrameSample
  Q := projectedGapZ3TernaryInvariant
  projected_gap_family :=
    { gap_value_eq_projected_gap := fun _ => rfl }

@[simp] theorem phase4dProjectedGapQScaffold_torus_frame :
    phase4dProjectedGapQScaffold.torus_frame = canonicalTorusFrameSample :=
  rfl

@[simp] theorem phase4dProjectedGapQScaffold_Q :
    phase4dProjectedGapQScaffold.Q = projectedGapZ3TernaryInvariant :=
  rfl

/-- Endpoint-ready A1 object produced by the projected-gap scaffold route. -/
def phase4dProjectedGapA1Scaffold :
    MassGapBMethodology.A1PrimeMethodologyObligations phase4dProjectedGapQScaffold.Q :=
  phase4dProjectedGapQScaffold.projected_gap_family.toA1PrimeAtProjectedGap

@[simp] theorem phase4dProjectedGapA1Scaffold_continuum_gap :
    phase4dProjectedGapA1Scaffold.toContinuumPersistenceCertificate.continuum_gap.val =
      finiteProjectedGapCertificate.gap :=
  rfl

namespace MassGapBForwardChain
namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/--
Build endpoint inputs from the projected-gap calibrated `Q` scaffold. The A1 gap
is already the finite projected gap, so the lift-gap equality is derived by the
projected-gap endpoint bridge.
-/
def ofProjectedGapQScaffold
    (R : BackwardReconstructionSeam)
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
    EndpointInputs G :=
  ofProjectedGapA1 R phase4dProjectedGapQScaffold.Q
    phase4dProjectedGapQScaffold.projected_gap_family.toFiniteProjectionDominance
    qft alignment spectral_port psi₁ psi₂ states_distinct mass_bound mass_bound_pos
    mass_bound_dominates

@[simp] theorem ofProjectedGapQScaffold_Q
    (R : BackwardReconstructionSeam)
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
    (ofProjectedGapQScaffold R qft alignment spectral_port psi₁ psi₂ states_distinct
        mass_bound mass_bound_pos mass_bound_dominates).Q =
      phase4dProjectedGapQScaffold.Q :=
  rfl

@[simp] theorem ofProjectedGapQScaffold_a1
    (R : BackwardReconstructionSeam)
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
    (ofProjectedGapQScaffold R qft alignment spectral_port psi₁ psi₂ states_distinct
        mass_bound mass_bound_pos mass_bound_dominates).a1 =
      phase4dProjectedGapA1Scaffold :=
  rfl

end EndpointInputs
end MassGapBForwardChain

namespace QuantumYangMillsTheoryAxioms

variable {G : Type} [CompactSimpleGaugeGroup G]
variable {R : BackwardReconstructionSeam}

/-- Feed Branch-B data through the projected-gap calibrated `Q` scaffold. -/
def toEndpointInputsOfProjectedGapQScaffold
    (B : QuantumYangMillsTheoryAxioms G R) :
    MassGapBForwardChain.EndpointInputs G :=
  B.toEndpointInputsOfProjectedGap phase4dProjectedGapQScaffold.Q
    phase4dProjectedGapQScaffold.projected_gap_family.toFiniteProjectionDominance

@[simp] theorem toEndpointInputsOfProjectedGapQScaffold_qft
    (B : QuantumYangMillsTheoryAxioms G R) :
    B.toEndpointInputsOfProjectedGapQScaffold.qft = B.qft :=
  rfl

end QuantumYangMillsTheoryAxioms

end
