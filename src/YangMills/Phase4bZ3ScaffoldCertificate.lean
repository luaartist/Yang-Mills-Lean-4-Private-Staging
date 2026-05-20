import Phase4RunSeedReconstructionScaffold
import TorusBranchInvariant

open MillenniumYangMills MillenniumYangMillsDefs
open TorusBranchInvariant

noncomputable section

/-!
# Phase 4b Z3 Scaffold Certificate

This module records the next RunSeed boundary after the reconstruction seam:
the endpoint's `Q : ∀ N, Z3TernaryInvariant N` field can be supplied by the
canonical torus-frame scaffold. The A1-prime obligation remains explicit.
-/

/--
Phase 4b scaffold: a concrete finite-lattice sample family and the `Z₃`
invariant family generated from it.
-/
structure Phase4bZ3ScaffoldCertificate where
  torus_frame : ∀ N, TorusFrameSample N
  Q : ∀ N, Z3TernaryInvariant N

/-- Canonical Phase 4b scaffold from the neutral torus-frame family. -/
def phase4bCanonicalZ3Scaffold : Phase4bZ3ScaffoldCertificate where
  torus_frame := canonicalTorusFrameSample
  Q := canonicalZ3TernaryInvariant

@[simp] theorem phase4bCanonicalZ3Scaffold_torus_frame :
    phase4bCanonicalZ3Scaffold.torus_frame = canonicalTorusFrameSample :=
  rfl

@[simp] theorem phase4bCanonicalZ3Scaffold_Q :
    phase4bCanonicalZ3Scaffold.Q = canonicalZ3TernaryInvariant :=
  rfl

namespace MassGapBForwardChain
namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/--
Build endpoint inputs from the canonical `Z₃` scaffold. This removes `Q` from
the future upstream checklist while keeping A1-prime and every QFT-side datum
explicit.
-/
def ofCanonicalZ3Scaffold
    (R : BackwardReconstructionSeam)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations
      phase4bCanonicalZ3Scaffold.Q)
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
    EndpointInputs G :=
  ofReconstructionScaffold R phase4bCanonicalZ3Scaffold.Q a1
    a1_gap_eq_lift_gap qft alignment spectral_port psi₁ psi₂ states_distinct
    mass_bound mass_bound_pos mass_bound_dominates

@[simp] theorem ofCanonicalZ3Scaffold_Q
    (R : BackwardReconstructionSeam)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations
      phase4bCanonicalZ3Scaffold.Q)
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
    (ofCanonicalZ3Scaffold R a1 a1_gap_eq_lift_gap qft alignment
        spectral_port psi₁ psi₂ states_distinct mass_bound mass_bound_pos
        mass_bound_dominates).Q = phase4bCanonicalZ3Scaffold.Q :=
  rfl

end EndpointInputs
end MassGapBForwardChain

end
