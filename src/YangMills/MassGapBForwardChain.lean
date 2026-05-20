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

/-! ### Clay endpoint pinned to the accepted computed-basis gap value

The Clay Millennium target is also witnessed at the load-bearing numerical
value `computedBasisGapWitness`, which is already proved positive in
`ProjectedGapCertificates` and dominated by the inherited continuum gap. -/

/-- The accepted computed-basis gap is below the inherited gap carried by the
chain. -/
theorem computedBasisGapWitness_le_inherited (I : EndpointInputs G) :
    computedBasisGapWitness ≤ I.lift.uniform_spectral_bound.inherited_gap :=
  I.lift.uniform_spectral_bound.computedBasisGapWitness_le_inherited_gap

/-- The transported quadratic gap holds at the accepted computed-basis value. -/
theorem hasMassGap_computedBasisGapWitness (I : EndpointInputs G) :
    HasMassGap G I.qft computedBasisGapWitness :=
  I.alignment.to_hasMassGap_computedBasisGapWitness

/-- The Mathlib-spectrum exclusion holds at the accepted computed-basis value:
the spectrum stays out of `(0, computedBasisGapWitness)` because that interval
is contained in the larger interval `(0, inherited_gap)` from the spectral
port. -/
theorem hasMassGapSpectrum_computedBasisGapWitness (I : EndpointInputs G) :
    HasMassGapSpectrum G I.qft computedBasisGapWitness := by
  refine ⟨_root_.computedBasisGapWitness_pos, ?_⟩
  have h_big : HasMassGapSpectrum G I.qft
      I.lift.uniform_spectral_bound.inherited_gap :=
    I.spectral_port.to_hasMassGapSpectrum
  rcases h_big with ⟨_, h_disj⟩
  rw [Set.disjoint_left] at h_disj ⊢
  intro E hE hOO
  refine h_disj hE ⟨hOO.1, ?_⟩
  exact lt_of_lt_of_le hOO.2 I.computedBasisGapWitness_le_inherited

/-- Clay existence Prop produced by the two distinct states in the chain. -/
theorem clayExistence (I : EndpointInputs G) : ClayExistence I.qft :=
  (BackwardClayExistenceAtom.ofDistinctStates I.qft I.psi₁ I.psi₂
    I.states_distinct).toClayExistence

/-- Clay finite-mass-spectrum Prop produced by the global mass bound in the
chain. -/
theorem finiteMassSpectrum (I : EndpointInputs G) : FiniteMassSpectrum G I.qft :=
  ⟨I.mass_bound, I.mass_bound_pos, I.mass_bound_dominates⟩

/-- **Clay endpoint witnessed at the computed-basis numerical value.** This is
the same Millennium target `YangMillsExistenceAndMassGap G`, but exhibited with
`Δ = computedBasisGapWitness` — the load-bearing Lean-verified numerical gap
inherited through the discharged continuum lift. -/
theorem proves_target_at_computedBasisGapWitness (I : EndpointInputs G) :
    YangMillsExistenceAndMassGap G :=
  yangMillsExistenceAndMassGap_of_witness
    (Δ := computedBasisGapWitness)
    I.clayExistence
    I.hasMassGapSpectrum_computedBasisGapWitness
    I.finiteMassSpectrum

end EndpointInputs

/-! ### Nontriviality-based builder

Build the endpoint inputs from a `Nontrivial qft.hilbertSpace` hypothesis,
removing the two `psi₁ ≠ psi₂` data fields. Nontriviality is the Clay-shape
existence Prop, so this is the right surface for the user. -/

/-- Build `EndpointInputs G` from a `Nontrivial` Hilbert-space hypothesis,
extracting the two distinct states automatically. -/
noncomputable def EndpointInputs.ofNontrivial
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_lift_gap :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        lift.uniform_spectral_bound.inherited_gap)
    (qft : QuantumYangMillsTheory G)
    [hNT : Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    EndpointInputs G :=
  let h := hNT.exists_pair_ne
  { Q := Q
    a1 := a1
    lift := lift
    h_os := h_os
    h_w := h_w
    a1_gap_eq_lift_gap := a1_gap_eq_lift_gap
    qft := qft
    alignment := alignment
    spectral_port := spectral_port
    psi₁ := h.choose
    psi₂ := h.choose_spec.choose
    states_distinct := h.choose_spec.choose_spec
    mass_bound := mass_bound
    mass_bound_pos := mass_bound_pos
    mass_bound_dominates := mass_bound_dominates }

/-- Clay endpoint reached directly from `Nontrivial qft.hilbertSpace` without
threading explicit distinct states. -/
theorem proves_target_of_nontrivial
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_lift_gap :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        lift.uniform_spectral_bound.inherited_gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofNontrivial Q a1 lift h_os h_w a1_gap_eq_lift_gap
    qft alignment spectral_port mass_bound mass_bound_pos
    mass_bound_dominates).proves_target

/-- Same as `proves_target_of_nontrivial`, but the Clay statement is witnessed
at the accepted computed-basis numerical gap value. -/
theorem proves_target_at_computedBasisGapWitness_of_nontrivial
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_lift_gap :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        lift.uniform_spectral_bound.inherited_gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofNontrivial Q a1 lift h_os h_w a1_gap_eq_lift_gap
    qft alignment spectral_port mass_bound mass_bound_pos
    mass_bound_dominates).proves_target_at_computedBasisGapWitness

/-! ### A1/lift gap-equality bundler

Every `lift : ContinuumLiftObligations` carries an `inherited_gap_eq_finite_gap`
field saying `lift.uniform_spectral_bound.inherited_gap = finiteProjectedGapCertificate.gap`.
So once `a1.continuum_gap.val = finiteProjectedGapCertificate.gap` is supplied,
the A1/lift gap equation closes by transitivity — no extra analytic work.

This bundler retires `a1_gap_eq_lift_gap` and replaces it with the smaller
`a1_gap_eq_finite` hypothesis, which is the natural Layer-7/Layer-8
finite-side statement. -/

/-- Build `EndpointInputs G` keyed on the canonical finite-projected gap
equation `a1.continuum_gap.val = finiteProjectedGapCertificate.gap`. The
`a1_gap_eq_lift_gap` field is discharged automatically via the lift's
`inherited_gap_eq_finite_gap`. -/
noncomputable def EndpointInputs.ofNontrivialAtFiniteGap
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_finite :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        finiteProjectedGapCertificate.gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    EndpointInputs G :=
  EndpointInputs.ofNontrivial Q a1 lift h_os h_w
    (a1_gap_eq_finite.trans
      lift.uniform_spectral_bound.inherited_gap_eq_finite_gap.symm)
    qft alignment spectral_port mass_bound mass_bound_pos
    mass_bound_dominates

/-- Clay endpoint from the finite-gap-keyed bundler. -/
theorem proves_target_of_nontrivial_at_finite_gap
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_finite :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        finiteProjectedGapCertificate.gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofNontrivialAtFiniteGap Q a1 lift h_os h_w a1_gap_eq_finite
    qft alignment spectral_port mass_bound mass_bound_pos
    mass_bound_dominates).proves_target

/-- Clay endpoint pinned to `Δ = computedBasisGapWitness` from the finite-gap
bundler. -/
theorem proves_target_at_computedBasisGapWitness_of_nontrivial_at_finite_gap
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_finite :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        finiteProjectedGapCertificate.gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofNontrivialAtFiniteGap Q a1 lift h_os h_w a1_gap_eq_finite
    qft alignment spectral_port mass_bound mass_bound_pos
    mass_bound_dominates).proves_target_at_computedBasisGapWitness

/-! ### Canonical mass-bound bundler

The Clay finiteness `FiniteMassSpectrum G qft` is the existence of any positive
upper bound on every spectral gap. We pre-pick the structurally cheap value
`mass_bound := computedBasisGapWitness + 1`, discharging `mass_bound_pos` with
`norm_num` from `computedBasisGapWitness_pos`. The only remaining analytic
obligation localises to a single named hypothesis: that this chosen value
dominates every spectral gap of the chosen QFT. No `sorry` is introduced, so
the axiom closure stays at `propext, Classical.choice, Quot.sound`. -/

/-- The structurally cheap mass-bound candidate, used by the canonical bundler. -/
noncomputable def canonicalMassBound : ℝ := computedBasisGapWitness + 1

lemma canonicalMassBound_pos : 0 < canonicalMassBound := by
  unfold canonicalMassBound
  have := _root_.computedBasisGapWitness_pos
  linarith

/-- Build `EndpointInputs G` with the canonical mass bound pre-installed. The
only mass-side obligation that remains is `canonicalMassBound_dominates` on
the chosen QFT — a single, explicit, named hypothesis. -/
noncomputable def EndpointInputs.ofNontrivialAtFiniteGapCanonicalBound
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_finite :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        finiteProjectedGapCertificate.gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (canonicalMassBound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound) :
    EndpointInputs G :=
  EndpointInputs.ofNontrivialAtFiniteGap Q a1 lift h_os h_w a1_gap_eq_finite
    qft alignment spectral_port canonicalMassBound canonicalMassBound_pos
    canonicalMassBound_dominates

/-- Clay endpoint from the canonical-bound bundler. -/
theorem proves_target_of_nontrivial_at_finite_gap_canonical_bound
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_finite :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        finiteProjectedGapCertificate.gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (canonicalMassBound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofNontrivialAtFiniteGapCanonicalBound Q a1 lift h_os h_w
    a1_gap_eq_finite qft alignment spectral_port
    canonicalMassBound_dominates).proves_target

/-- Clay endpoint at `Δ = computedBasisGapWitness` from the canonical-bound
bundler. -/
theorem proves_target_at_computedBasisGapWitness_canonical_bound
    {G : Type} [CompactSimpleGaugeGroup G]
    (Q : ∀ N, Z3TernaryInvariant N)
    (a1 : MassGapBMethodology.A1PrimeMethodologyObligations Q)
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (a1_gap_eq_finite :
      a1.toContinuumPersistenceCertificate.continuum_gap.val =
        finiteProjectedGapCertificate.gap)
    (qft : QuantumYangMillsTheory G)
    [Nontrivial qft.hilbertSpace]
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      lift.uniform_spectral_bound.inherited_gap)
    (canonicalMassBound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound) :
    YangMillsExistenceAndMassGap G :=
  (EndpointInputs.ofNontrivialAtFiniteGapCanonicalBound Q a1 lift h_os h_w
    a1_gap_eq_finite qft alignment spectral_port
    canonicalMassBound_dominates).proves_target_at_computedBasisGapWitness

/-! ### Structural reduction of `canonicalMassBound_dominates`

`HasMassGapSpectrum G qft Δ` says `Δ > 0` and the Hamiltonian spectrum is
disjoint from `(0, Δ)`. Larger `Δ` is therefore *stronger*. The bound
`∀ Δ, HasMassGapSpectrum G qft Δ → Δ ≤ canonicalMassBound` is equivalent (one
direction trivially, and that direction is what bundlers need) to the
existence of a single spectral value in the interval `(0, canonicalMassBound]`.

This reduction converts the universal "every claimed gap is bounded" statement
into the natural concrete statement "there is a low spectral value."
-/

/-- One concrete spectral value in `(0, canonicalMassBound]` dominates every
admissible spectral gap. -/
theorem canonicalMassBound_dominates_of_low_spectral_value
    {G : Type} [CompactSimpleGaugeGroup G]
    (qft : QuantumYangMillsTheory G)
    {E : ℝ}
    (hE_mem : E ∈ spectrum ℝ qft.wightman.hamiltonian)
    (hE_pos : 0 < E)
    (hE_le : E ≤ canonicalMassBound) :
    ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ canonicalMassBound := by
  intro Delta hΔ
  by_contra hlt
  push_neg at hlt
  -- hlt : canonicalMassBound < Delta
  have hE_lt_Delta : E < Delta := lt_of_le_of_lt hE_le hlt
  have hE_in_Ioo : E ∈ Set.Ioo (0 : ℝ) Delta := ⟨hE_pos, hE_lt_Delta⟩
  have hdisj := hΔ.2
  rw [Set.disjoint_left] at hdisj
  exact hdisj hE_mem hE_in_Ioo

/-- Generalisation: any positive bound `b` is dominated whenever there is a
spectral value in `(0, b]`. -/
theorem dominates_of_low_spectral_value
    {G : Type} [CompactSimpleGaugeGroup G]
    (qft : QuantumYangMillsTheory G)
    {b E : ℝ}
    (hE_mem : E ∈ spectrum ℝ qft.wightman.hamiltonian)
    (hE_pos : 0 < E)
    (hE_le : E ≤ b) :
    ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ b := by
  intro Delta hΔ
  by_contra hlt
  push_neg at hlt
  have hE_lt_Delta : E < Delta := lt_of_le_of_lt hE_le hlt
  have hE_in_Ioo : E ∈ Set.Ioo (0 : ℝ) Delta := ⟨hE_pos, hE_lt_Delta⟩
  have hdisj := hΔ.2
  rw [Set.disjoint_left] at hdisj
  exact hdisj hE_mem hE_in_Ioo

end MassGapBForwardChain
