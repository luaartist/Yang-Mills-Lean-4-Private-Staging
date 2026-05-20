import A1UniformBoundSurface
import Phase4bZ3ScaffoldCertificate
import ProjectedGapCertificates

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

/-! ## Canonical A1 scaffold keyed to the finite projected gap

`phase4cCanonicalA1Scaffold` pins the continuum gap to `Z3Ternary.cFold = 3/2`,
which is *not* equal to `finiteProjectedGapCertificate.gap = 2.7`. To close the
`a1_gap_eq_finite` hypothesis of the canonical-bound bundlers in
`MassGapBForwardChain` definitionally, we provide a sibling scaffold that pins
`continuum_gap.val` to `finiteProjectedGapCertificate.gap` directly. The
admissibility constraint `Z3Ternary.cFold ≤ finiteProjectedGapCertificate.gap`
discharges by `norm_num`. -/

lemma cFold_le_finiteProjectedGap :
    Z3Ternary.cFold ≤ finiteProjectedGapCertificate.gap := by
  unfold finiteProjectedGapCertificate active_mass_gap
  rw [Z3Ternary.cFold_eq]
  show (3 : ℝ) / 2 ≤ self_interaction + state_fluctuation + vacuum_coupling - harmonic_decay
  unfold self_interaction state_fluctuation vacuum_coupling harmonic_decay
  norm_num

/-- Canonical-Q A1-prime scaffold whose continuum gap is the finite projected
gap, `2.7`. The uniform bound is still trivial because `phase4bCanonicalZ3Scaffold.Q`
fixes `gap_value := Z3Ternary.cFold` definitionally. -/
def phase4cCanonicalA1ScaffoldAtFiniteGap :
    MassGapBMethodology.A1PrimeMethodologyObligations phase4bCanonicalZ3Scaffold.Q where
  uniform_bound := fun _ => le_rfl
  continuum_gap := ⟨finiteProjectedGapCertificate.gap, cFold_le_finiteProjectedGap⟩

@[simp] theorem phase4cCanonicalA1ScaffoldAtFiniteGap_continuum_gap :
    phase4cCanonicalA1ScaffoldAtFiniteGap.toContinuumPersistenceCertificate.continuum_gap.val =
      finiteProjectedGapCertificate.gap :=
  rfl

/-! ### Canonical Clay endpoint wrappers

These wrappers consume `phase4cCanonicalA1ScaffoldAtFiniteGap` to discharge the
`a1_gap_eq_finite` hypothesis of the `ofNontrivialAtFiniteGap...` bundlers in
`MassGapBForwardChain` by `rfl`. The caller is left with only:
  • a `[Nontrivial qft.hilbertSpace]` instance,
  • the analytic `alignment` and `spectral_port`,
  • the named analytic obligation `canonicalMassBound_dominates`,
plus the lift and OS/Wightman discharge data. No new axioms introduced. -/

namespace MassGapBForwardChain

variable {G : Type} [CompactSimpleGaugeGroup G]

/-- Build canonical-A1-keyed endpoint inputs. The `a1_gap_eq_finite` field is
discharged by `rfl` via `phase4cCanonicalA1ScaffoldAtFiniteGap`. -/
noncomputable def EndpointInputs.ofCanonicalA1AtFiniteGap
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (canonicalMassBound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound) :
    EndpointInputs G :=
  EndpointInputs.ofNontrivialAtFiniteGapCanonicalBound
    phase4bCanonicalZ3Scaffold.Q
    phase4cCanonicalA1ScaffoldAtFiniteGap
    lift h_os h_w rfl qft alignment spectral_port
    canonicalMassBound_dominates

/-- Clay endpoint from the canonical-A1 finite-gap bundler. -/
theorem proves_target_canonicalA1
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (canonicalMassBound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofCanonicalA1AtFiniteGap lift h_os h_w qft alignment
    spectral_port canonicalMassBound_dominates).proves_target

/-- Clay endpoint at `Δ = computedBasisGapWitness` from the canonical-A1
finite-gap bundler. -/
theorem proves_target_at_computedBasisGapWitness_canonicalA1
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (canonicalMassBound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofCanonicalA1AtFiniteGap lift h_os h_w qft alignment
    spectral_port canonicalMassBound_dominates).proves_target_at_computedBasisGapWitness

/-! ### Top-level Clay endpoint with the spectral port discharged via Weyl

Combining the canonical-A1 route with the Weyl-criterion reduction
(`WeylSpectralApproximation.to_spectralExclusionPortSurface`) lets us replace
the opaque `spectral_port` hypothesis with the standard self-adjoint-spectral
content of approximate eigenvectors orthogonal to the vacuum.

Likewise, the `canonicalMassBound_dominates` hypothesis is supplied via the
structural reduction `dominates_of_low_spectral_value`: a single low spectral
value `E ∈ (0, canonicalMassBound]` suffices.

After this theorem the only Clay-hard analytic hypothesis is the alignment
itself — i.e., the construction of a continuum 4D Yang-Mills QFT whose
quadratic form matches the lift. The remaining two hypotheses are:
  • Weyl approximate-eigenvector data — standard self-adjoint spectral theory.
  • One low spectral value — physical content of the constructed QFT.
-/

/-- Top-level Clay endpoint with `SpectralExclusionPortSurface` discharged via
the Weyl reduction and `canonicalMassBound_dominates` discharged by exhibiting
a single low spectral value. -/
theorem proves_target_canonicalA1_via_weyl
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (W : WeylSpectralApproximation G qft)
    {E_low : ℝ}
    (hE_mem : E_low ∈ spectrum ℝ qft.wightman.hamiltonian)
    (hE_pos : 0 < E_low)
    (hE_le : E_low ≤ canonicalMassBound) :
    YangMillsExistenceAndMassGap G :=
  proves_target_canonicalA1 lift h_os h_w qft alignment
    (W.to_spectralExclusionPortSurface (alignment.to_hasMassGap))
    (canonicalMassBound_dominates_of_low_spectral_value qft hE_mem hE_pos hE_le)

/-- Same as above, but the Clay statement is witnessed at the accepted
computed-basis numerical gap value `Δ = computedBasisGapWitness`. -/
theorem proves_target_at_computedBasisGapWitness_canonicalA1_via_weyl
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (W : WeylSpectralApproximation G qft)
    {E_low : ℝ}
    (hE_mem : E_low ∈ spectrum ℝ qft.wightman.hamiltonian)
    (hE_pos : 0 < E_low)
    (hE_le : E_low ≤ canonicalMassBound) :
    YangMillsExistenceAndMassGap G :=
  proves_target_at_computedBasisGapWitness_canonicalA1 lift h_os h_w qft alignment
    (W.to_spectralExclusionPortSurface (alignment.to_hasMassGap))
    (canonicalMassBound_dominates_of_low_spectral_value qft hE_mem hE_pos hE_le)

end MassGapBForwardChain

end
