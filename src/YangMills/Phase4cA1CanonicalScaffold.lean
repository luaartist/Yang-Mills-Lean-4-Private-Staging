import A1UniformBoundSurface
import Phase4bZ3ScaffoldCertificate

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

/-!
# Phase 4c A1 Canonical Scaffold

This module supplies an A1-prime value only for the Phase 4b canonical `Q`.
Its uniform bound is trivial because `canonicalZ3TernaryInvariant` sets
`gap_value := Z3Ternary.cFold` definitionally. It is a scaffold for the chosen
canonical-Q branch, not the analytic A1-prime theorem for physics-derived
finite-lattice witnesses.
-/

/-- The canonical-Q uniform-bound surface, closed only by definitional equality. -/
def phase4cCanonicalA1UniformBoundSurface :
    MassGapBMethodology.A1UniformBoundSurface phase4bCanonicalZ3Scaffold.Q where
  uniform_bound := fun _ => le_rfl

/--
Canonical-Q A1-prime scaffold. The continuum gap is chosen to be `cFold`; the
separate A1/lift gap equality remains explicit in endpoint constructors.
-/
def phase4cCanonicalA1Scaffold :
    MassGapBMethodology.A1PrimeMethodologyObligations phase4bCanonicalZ3Scaffold.Q :=
  phase4cCanonicalA1UniformBoundSurface.toA1PrimeMethodologyObligations
    ⟨Z3Ternary.cFold, le_rfl⟩

@[simp] theorem phase4cCanonicalA1Scaffold_continuum_gap :
    phase4cCanonicalA1Scaffold.toContinuumPersistenceCertificate.continuum_gap.val =
      Z3Ternary.cFold :=
  rfl

namespace MassGapBForwardChain
namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/--
Build endpoint inputs from the canonical `Q` and its trivial canonical A1
scaffold. The A1/lift gap equality and every QFT-side datum remain explicit.
-/
def ofCanonicalA1Scaffold
    (R : BackwardReconstructionSeam)
    (a1_gap_eq_lift_gap :
      phase4cCanonicalA1Scaffold.toContinuumPersistenceCertificate.continuum_gap.val =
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
    EndpointInputs G :=
  ofCanonicalZ3Scaffold R phase4cCanonicalA1Scaffold a1_gap_eq_lift_gap qft
    alignment spectral_port psi₁ psi₂ states_distinct mass_bound mass_bound_pos
    mass_bound_dominates

@[simp] theorem ofCanonicalA1Scaffold_a1
    (R : BackwardReconstructionSeam)
    (a1_gap_eq_lift_gap :
      phase4cCanonicalA1Scaffold.toContinuumPersistenceCertificate.continuum_gap.val =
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
    (ofCanonicalA1Scaffold R a1_gap_eq_lift_gap qft alignment spectral_port psi₁
        psi₂ states_distinct mass_bound mass_bound_pos mass_bound_dominates).a1 =
      phase4cCanonicalA1Scaffold :=
  rfl

end EndpointInputs
end MassGapBForwardChain

end
