import ModelHamiltonian
import Mathlib
import ActiveSectorEquivalence
import SubspaceReindexing
import ModelWitnessCertificates

open MillenniumYangMillsDefs

noncomputable section

/--
The finite projected model supplies a quadratic-form lower bound before any continuum
or infinite-volume claim is made.
-/
def ProjectedQuadraticBoundary (ψ : activePhysicalSubspace) (Kappa : ℝ) : Prop :=
  Kappa < 0 ∧
    active_mass_gap * inner ℝ ψ ψ ≤ inner ℝ (Model4PhysicalHamiltonian ψ) ψ

/--
Finite certificate exported from the closed 729-state projected Hamiltonian proof.

This is the object the continuum lift must preserve. It intentionally contains only
finite-dimensional, already-verified data.
-/
structure FiniteProjectedGapCertificate where
  gap : ℝ
  gap_pos : 0 < gap
  quadratic_bound : ∀ ψ : activePhysicalSubspace,
    gap * inner ℝ ψ ψ ≤ inner ℝ (Model4PhysicalHamiltonian ψ) ψ

/-- The current closed finite certificate. -/
def finiteProjectedGapCertificate : FiniteProjectedGapCertificate where
  gap := active_mass_gap
  gap_pos := by
    change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  quadratic_bound := by
    intro ψ
    rw [Model4PhysicalHamiltonian_apply ψ]
    rw [real_inner_smul_left ψ ψ active_mass_gap]

/-- Concrete nonzero vector in the projected active physical subspace. -/
noncomputable def activePhysicalSubspaceWitness : activePhysicalSubspace :=
  let j : Fin 729 := ⟨707, by decide⟩
  ⟨basisVector j, by
    intro i hi
    by_cases h : i = j
    · subst i
      norm_num at hi
    · dsimp [basisVector, WithLp.equiv]
      simp [Pi.single_eq_of_ne h]⟩

lemma activePhysicalSubspaceWitness_ne_zero :
    activePhysicalSubspaceWitness ≠ 0 := by
  intro h
  let j : Fin 729 := ⟨707, by decide⟩
  have hv := congr_arg
    (fun x : activePhysicalSubspace => (x : EuclideanSpace ℝ (Fin 729)).ofLp j) h
  dsimp [activePhysicalSubspaceWitness, j, basisVector, WithLp.equiv] at hv
  simpa using hv.symm

noncomputable instance instNontrivialActivePhysicalSubspace :
    Nontrivial activePhysicalSubspace :=
  ⟨⟨0, activePhysicalSubspaceWitness, by
    intro h
    exact activePhysicalSubspaceWitness_ne_zero h.symm⟩⟩

noncomputable instance instNontrivialActivePhysicalSubspaceLinearOperator :
    Nontrivial (LinearOperator activePhysicalSubspace) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have hv := congr_arg (fun T : LinearOperator activePhysicalSubspace =>
    T activePhysicalSubspaceWitness) h
  exact activePhysicalSubspaceWitness_ne_zero (by simpa using hv.symm)

/-- On the projected physical subspace, the finite Hamiltonian is the scalar finite gap. -/
lemma Model4PhysicalHamiltonian_eq_gap_smul_one :
    Model4PhysicalHamiltonian =
      finiteProjectedGapCertificate.gap • (1 : LinearOperator activePhysicalSubspace) := by
  ext ψ
  rw [Model4PhysicalHamiltonian_apply ψ]
  rfl

/-- The projected physical Hamiltonian has singleton spectrum at the checked finite gap. -/
lemma Model4PhysicalHamiltonian_spectrum_eq_singleton :
    spectrum ℝ Model4PhysicalHamiltonian = {finiteProjectedGapCertificate.gap} := by
  rw [Model4PhysicalHamiltonian_eq_gap_smul_one]
  change spectrum ℝ
      (algebraMap ℝ (LinearOperator activePhysicalSubspace) finiteProjectedGapCertificate.gap) =
    {finiteProjectedGapCertificate.gap}
  exact spectrum.scalar_eq finiteProjectedGapCertificate.gap

lemma Model4PhysicalHamiltonian_spectrum_eq_gap
    {E : ℝ} (hE : E ∈ spectrum ℝ Model4PhysicalHamiltonian) :
    E = finiteProjectedGapCertificate.gap := by
  have hSingleton : E ∈ ({finiteProjectedGapCertificate.gap} : Set ℝ) := by
    simpa [Model4PhysicalHamiltonian_spectrum_eq_singleton] using hE
  simpa using hSingleton

/-- Spectrum-exclusion certificate for the finite projected physical Hamiltonian. -/
structure ProjectedHamiltonianSpectralExclusionCertificate where
  gap : ℝ
  gap_eq_finite_gap : gap = finiteProjectedGapCertificate.gap
  gap_pos : 0 < gap
  spectrum_exclusion :
    ∀ E, E ∈ spectrum ℝ Model4PhysicalHamiltonian → E = 0 ∨ gap ≤ E

/-- The closed finite projected Hamiltonian excludes the open interval below its gap. -/
def projectedHamiltonianSpectralExclusionCertificate :
    ProjectedHamiltonianSpectralExclusionCertificate where
  gap := finiteProjectedGapCertificate.gap
  gap_eq_finite_gap := rfl
  gap_pos := finiteProjectedGapCertificate.gap_pos
  spectrum_exclusion := by
    intro E hE
    right
    exact le_of_eq (Model4PhysicalHamiltonian_spectrum_eq_gap hE).symm

/--
Finite equivalence certificate tying the original contiguous active sector to the
vacuum-excluded period-33 F-stop sector before any continuum lift is attempted.
-/
structure FStopActiveSectorEquivalenceCertificate where
  indexEquiv :
    ActiveSectorEquivalence.ContiguousActiveIndex ≃
      ActiveSectorEquivalence.FStopActiveIndex
  restricted_unitary :
    ActiveSectorEquivalence.ContiguousRestrictedHilbert ≃ₗᵢ[ℝ]
      ActiveSectorEquivalence.FStopRestrictedHilbert
  physical_subspace_unitary :
    activePhysicalSubspace ≃ₗᵢ[ℝ]
      ActiveSectorHamiltonian.vacuumExcludedFStopSubspace
  contiguous_restriction :
    activePhysicalSubspace →ₗ[ℝ]
      ActiveSectorEquivalence.ContiguousRestrictedHilbert
  fstop_restriction :
    ActiveSectorHamiltonian.vacuumExcludedFStopSubspace →ₗ[ℝ]
      ActiveSectorEquivalence.FStopRestrictedHilbert
  diagonal_weights_match : ∀ k : ActiveSectorEquivalence.ActiveRank,
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) =
        sector_energy (SubspaceReindexing.contiguousIndexOfRank k)
  coordinate_intertwining :
    ∀ (ψc : activePhysicalSubspace)
      (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace),
      (∀ k : ActiveSectorEquivalence.ActiveRank,
        (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
            (SubspaceReindexing.periodicActiveIndexOfRank k) =
          (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
            (SubspaceReindexing.contiguousIndexOfRank k)) →
      ∀ k : ActiveSectorEquivalence.ActiveRank,
        (ActiveSectorHamiltonian.FStopPhysicalHamiltonian ψf :
            ActiveSectorHamiltonian.FStopHilbert).ofLp
            (SubspaceReindexing.periodicActiveIndexOfRank k) =
          (Model4PhysicalHamiltonian ψc : EuclideanSpace ℝ (Fin 729)).ofLp
            (SubspaceReindexing.contiguousIndexOfRank k)
  restriction_intertwining :
    ∀ (ψc : activePhysicalSubspace)
      (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace),
      (∀ k : ActiveSectorEquivalence.ActiveRank,
        (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
            (SubspaceReindexing.periodicActiveIndexOfRank k) =
          (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
            (SubspaceReindexing.contiguousIndexOfRank k)) →
      restricted_unitary (contiguous_restriction ψc) = fstop_restriction ψf
  physical_subspace_unitary_restricts : ∀ ψ : activePhysicalSubspace,
    fstop_restriction (physical_subspace_unitary ψ) =
      restricted_unitary (contiguous_restriction ψ)

/-- The current checked finite equivalence between the two 22-state active sectors. -/
noncomputable def fStopActiveSectorEquivalenceCertificate :
    FStopActiveSectorEquivalenceCertificate where
  indexEquiv := ActiveSectorEquivalence.contiguousToFStopIndexEquiv
  restricted_unitary :=
    ActiveSectorEquivalence.contiguousToFStopRestrictedLinearIsometryEquiv
  physical_subspace_unitary :=
    ActiveSectorEquivalence.contiguousToFStopPhysicalSubspaceIsometry
  contiguous_restriction :=
    ActiveSectorEquivalence.contiguousSubspaceToRestrictedCoordinates
  fstop_restriction :=
    ActiveSectorEquivalence.fStopSubspaceToRestrictedCoordinates
  diagonal_weights_match := ActiveSectorEquivalence.rankIndexedHamiltonianWeights_equal
  coordinate_intertwining :=
    ActiveSectorEquivalence.rankCoordinate_physicalHamiltonians_intertwine
  restriction_intertwining :=
    ActiveSectorEquivalence.restrictedUnitary_matches_coordinateRestrictions
  physical_subspace_unitary_restricts :=
    ActiveSectorEquivalence.contiguousToFStopPhysicalSubspaceIsometry_restrict

/-- Neutral public alias for the active-sector equivalence certificate. -/
abbrev ActiveSectorEquivalenceCertificate := FStopActiveSectorEquivalenceCertificate

/-- Neutral public alias for the checked active-sector equivalence certificate. -/
abbrev activeSectorEquivalenceCertificate := fStopActiveSectorEquivalenceCertificate

/--
The finite gap certificate bundled with the active-sector bridge.
Future continuum obligations should preserve this bundle, not only the scalar gap.
The legacy `FiniteProjectedGapWithFStopEquivalenceCertificate` name remains
available as a compatibility alias.
-/
structure FiniteProjectedGapWithActiveSectorEquivalenceCertificate where
  projected_gap : FiniteProjectedGapCertificate
  fstop_equivalence : ActiveSectorEquivalenceCertificate

/-- Checked finite active-sector bridge bundle. -/
noncomputable def finiteProjectedGapWithActiveSectorEquivalenceCertificate :
    FiniteProjectedGapWithActiveSectorEquivalenceCertificate where
  projected_gap := finiteProjectedGapCertificate
  fstop_equivalence := activeSectorEquivalenceCertificate

/-- Legacy compatibility alias for the earlier F-stop-facing bundle name. -/
abbrev FiniteProjectedGapWithFStopEquivalenceCertificate :=
  FiniteProjectedGapWithActiveSectorEquivalenceCertificate

/-- Legacy compatibility alias for the earlier checked F-stop-facing bundle name. -/
abbrev finiteProjectedGapWithFStopEquivalenceCertificate :=
  finiteProjectedGapWithActiveSectorEquivalenceCertificate

/-- Real-valued finite spectral witness extracted by the arithmetic witness generator. -/
def computedBasisGapWitness : ℝ :=
  (ModelWitnessCertificates.computedBasisDeltaGapScaled : ℝ) /
    (ModelWitnessCertificates.computedBasisScale : ℝ)

lemma computedBasisGapWitness_pos : 0 < computedBasisGapWitness := by
  norm_num [computedBasisGapWitness,
    ModelWitnessCertificates.computedBasisDeltaGapScaled,
    ModelWitnessCertificates.computedBasisScale]

lemma computedBasisGapWitness_le_finiteProjectedGap :
    computedBasisGapWitness ≤ finiteProjectedGapCertificate.gap := by
  norm_num [computedBasisGapWitness, finiteProjectedGapCertificate, active_mass_gap,
    self_interaction, state_fluctuation, vacuum_coupling, harmonic_decay,
    ModelWitnessCertificates.computedBasisDeltaGapScaled,
    ModelWitnessCertificates.computedBasisScale]

lemma computedBasisGapWitness_quadratic_bound :
    ∀ ψ : activePhysicalSubspace,
      computedBasisGapWitness * inner ℝ ψ ψ ≤
        inner ℝ (Model4PhysicalHamiltonian ψ) ψ := by
  intro ψ
  have hnorm : 0 ≤ inner ℝ ψ ψ := real_inner_self_nonneg
  have hscaled :
      computedBasisGapWitness * inner ℝ ψ ψ ≤
        finiteProjectedGapCertificate.gap * inner ℝ ψ ψ :=
    mul_le_mul_of_nonneg_right computedBasisGapWitness_le_finiteProjectedGap hnorm
  exact le_trans hscaled (finiteProjectedGapCertificate.quadratic_bound ψ)

lemma computedBasisGapWitness_activeSector_quadratic_bound :
    ∀ ψ : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace,
      computedBasisGapWitness * inner ℝ ψ ψ ≤
        inner ℝ (ActiveSectorHamiltonian.FStopPhysicalHamiltonian ψ) ψ := by
  intro ψ
  have hnorm : 0 ≤ inner ℝ ψ ψ := real_inner_self_nonneg
  have hscaled :
      computedBasisGapWitness * inner ℝ ψ ψ ≤
        finiteProjectedGapCertificate.gap * inner ℝ ψ ψ :=
    mul_le_mul_of_nonneg_right computedBasisGapWitness_le_finiteProjectedGap hnorm
  have hfstop :
      finiteProjectedGapCertificate.gap * inner ℝ ψ ψ ≤
        inner ℝ (ActiveSectorHamiltonian.FStopPhysicalHamiltonian ψ) ψ := by
    rw [finiteProjectedGapCertificate, ActiveSectorHamiltonian.FStopPhysicalHamiltonian_apply ψ]
    rw [real_inner_smul_left ψ ψ active_mass_gap]
  exact le_trans hscaled hfstop

/-! Compatibility aliases for older generated-name surfaces. -/

abbrev tphBasisComputedGapWitness : ℝ := computedBasisGapWitness

lemma tphBasisComputedGapWitness_pos : 0 < tphBasisComputedGapWitness :=
  computedBasisGapWitness_pos

lemma tphBasisComputedGapWitness_le_finiteProjectedGap :
    tphBasisComputedGapWitness ≤ finiteProjectedGapCertificate.gap :=
  computedBasisGapWitness_le_finiteProjectedGap

lemma tphBasisComputedGapWitness_quadratic_bound :
    ∀ ψ : activePhysicalSubspace,
      tphBasisComputedGapWitness * inner ℝ ψ ψ ≤
        inner ℝ (Model4PhysicalHamiltonian ψ) ψ :=
  computedBasisGapWitness_quadratic_bound

lemma tphBasisComputedGapWitness_fStop_quadratic_bound :
    ∀ ψ : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace,
      tphBasisComputedGapWitness * inner ℝ ψ ψ ≤
        inner ℝ (ActiveSectorHamiltonian.FStopPhysicalHamiltonian ψ) ψ :=
  computedBasisGapWitness_activeSector_quadratic_bound

/-- The finite projected quadratic boundary is already proven in Lean. -/
lemma ProjectedQuadraticBoundary_proven (ψ : activePhysicalSubspace) (Kappa : ℝ)
    (h_kappa : Kappa < 0) :
    ProjectedQuadraticBoundary ψ Kappa := by
  dsimp [ProjectedQuadraticBoundary]
  constructor
  · exact h_kappa
  · exact finiteProjectedGapCertificate.quadratic_bound ψ
