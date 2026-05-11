import QuantumInfinityHarness

open MillenniumYangMillsDefs

noncomputable section

/-!
# Continuum Mass-Gap Program

Final Clay-facing packaging for the continuum program extracted from
`QuantumInfinityHarness.lean`.
-/

/--
Clay-facing continuum mass-gap package. This is deliberately constructed from
certificates, not from the partial evidence ledger: it represents what remains to
be supplied by the actual continuum proof.
-/
structure ClayLevelContinuumMassGap where
  continuumPhysicalSpace : Type
  gap : ℝ
  gap_pos : 0 < gap
  gap_eq_finite_gap : gap = finiteProjectedGapCertificate.gap
  normSq : continuumPhysicalSpace → ℝ
  energy : continuumPhysicalSpace → ℝ
  quadratic_bound : ∀ Ψ : continuumPhysicalSpace, gap * normSq Ψ ≤ energy Ψ
  os_obligations : Prop
  wightman_obligations : Prop

/-- A completed lift-obligation bundle assembles the Clay-facing mass-gap package. -/
def ContinuumLiftObligations.toClayLevelContinuumMassGap
    (O : ContinuumLiftObligations) : ClayLevelContinuumMassGap where
  continuumPhysicalSpace := O.gaussian_projection.continuumPhysicalSpace
  gap := O.uniform_spectral_bound.inherited_gap
  gap_pos := O.uniform_spectral_bound.inherited_gap_pos
  gap_eq_finite_gap := O.uniform_spectral_bound.inherited_gap_eq_finite_gap
  normSq := O.uniform_spectral_bound.continuumNormSq
  energy := O.uniform_spectral_bound.continuumEnergy
  quadratic_bound := O.uniform_spectral_bound.quadratic_bound_survives
  os_obligations := O.osterwalder_schrader.allObligations
  wightman_obligations := O.wightman_limit.allObligations

theorem ContinuumLiftObligations.yields_clay_level_mass_gap_package
    (O : ContinuumLiftObligations) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = O.uniform_spectral_bound.inherited_gap ∧
        C.gap = finiteProjectedGapCertificate.gap := by
  refine ⟨O.toClayLevelContinuumMassGap, rfl, ?_⟩
  exact O.uniform_spectral_bound.inherited_gap_eq_finite_gap

/--
Explicit boundary record between OS reconstruction and the final continuum
program layer. This isolates the exact data that must cross from reconstruction
into program packaging.
-/
def ContinuumLiftObligations.toOsterwalderSchraderProgramHandoff
    (O : ContinuumLiftObligations) :
    OsterwalderSchraderProgramHandoff O.directed_system where
  origin := .clayStepEBridge
  gaussian_projection := O.gaussian_projection
  uniform_spectral_bound := O.uniform_spectral_bound
  osterwalder_schrader := O.osterwalder_schrader
  wightman_limit := O.wightman_limit

@[simp] theorem ContinuumLiftObligations.toOsterwalderSchraderProgramHandoff_round_trip
    (O : ContinuumLiftObligations) :
    O.toOsterwalderSchraderProgramHandoff.toContinuumLiftObligations = O := by
  cases O
  rfl

/--
The next theorem shape: a continuum proof is a finite projected certificate plus the
continuum lift obligations. This statement does not claim the obligations are solved;
it names precisely what must be supplied by the Gaussian-smearing control data,
supplementary formal checks, Wolfram algebra, and finite constant extraction.
-/
structure ContinuumMassGapProgram where
  finite_certificate : FiniteProjectedGapCertificate
  lift_obligations : ContinuumLiftObligations

def OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A) : ContinuumMassGapProgram where
  finite_certificate := finiteProjectedGapCertificate
  lift_obligations := H.toContinuumLiftObligations

def ContinuumLiftObligations.toContinuumMassGapProgram
    (O : ContinuumLiftObligations) : ContinuumMassGapProgram :=
  O.toOsterwalderSchraderProgramHandoff.toContinuumMassGapProgram

theorem ContinuumLiftObligations.yields_continuum_mass_gap_program
    (O : ContinuumLiftObligations) :
    ∃ P : ContinuumMassGapProgram,
      P.finite_certificate = finiteProjectedGapCertificate ∧
        P.lift_obligations = O := by
  refine ⟨O.toContinuumMassGapProgram, rfl, ?_⟩
  rw [ContinuumLiftObligations.toContinuumMassGapProgram,
    OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram]
  exact O.toOsterwalderSchraderProgramHandoff_round_trip

theorem OsterwalderSchraderProgramHandoff.discharged_obligations_yield_program
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A)
    (h_os : H.osterwalder_schrader.allObligations)
    (h_w : H.wightman_limit.allObligations) :
    ∃ P : ContinuumMassGapProgram,
      P.finite_certificate = finiteProjectedGapCertificate ∧
        P.lift_obligations = H.toContinuumLiftObligations ∧
        P.lift_obligations.osterwalder_schrader.allObligations ∧
        P.lift_obligations.wightman_limit.allObligations := by
  refine ⟨H.toContinuumMassGapProgram, rfl, rfl, ?_, ?_⟩
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations] using h_os
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations] using h_w

theorem OsterwalderSchraderProgramHandoff.discharged_obligations_yield_clay_level_mass_gap_package
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A)
    (h_os : H.osterwalder_schrader.allObligations)
    (h_w : H.wightman_limit.allObligations) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = H.uniform_spectral_bound.inherited_gap ∧
        C.gap = finiteProjectedGapCertificate.gap ∧
        C.os_obligations ∧
        C.wightman_obligations := by
  refine ⟨H.toContinuumLiftObligations.toClayLevelContinuumMassGap, rfl, ?_, ?_, ?_⟩
  · exact H.uniform_spectral_bound.inherited_gap_eq_finite_gap
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumLiftObligations,
      ContinuumLiftObligations.toClayLevelContinuumMassGap] using h_os
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumLiftObligations,
      ContinuumLiftObligations.toClayLevelContinuumMassGap] using h_w

/--
Continuum program shape that keeps the active-sector equivalence attached to
the finite certificate. This is the proof-export object for the period-33 path.
The legacy `ContinuumMassGapProgramWithFStop` name remains available as a
compatibility alias.
-/
structure ContinuumMassGapProgramWithActiveSectorEquivalence where
  finite_bundle : FiniteProjectedGapWithActiveSectorEquivalenceCertificate
  finite_bundle_gap_eq_current : finite_bundle.projected_gap.gap = finiteProjectedGapCertificate.gap
  lift_obligations : ContinuumLiftObligations

def ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) : ContinuumMassGapProgram where
  finite_certificate := P.finite_bundle.projected_gap
  lift_obligations := P.lift_obligations

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.yields_clay_level_mass_gap_package
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = P.lift_obligations.uniform_spectral_bound.inherited_gap ∧
        C.gap = P.finite_bundle.projected_gap.gap := by
  refine ⟨P.lift_obligations.toClayLevelContinuumMassGap, rfl, ?_⟩
  change P.lift_obligations.uniform_spectral_bound.inherited_gap = P.finite_bundle.projected_gap.gap
  rw [P.lift_obligations.uniform_spectral_bound.inherited_gap_eq_finite_gap]
  exact P.finite_bundle_gap_eq_current.symm

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.rank_weight_equivalence
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (k : ActiveSectorEquivalence.ActiveRank) :
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) =
        sector_energy (SubspaceReindexing.contiguousIndexOfRank k) :=
  P.finite_bundle.fstop_equivalence.diagonal_weights_match k

def ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) :
    ActiveSectorEquivalence.ContiguousRestrictedHilbert ≃ₗᵢ[ℝ]
      ActiveSectorEquivalence.FStopRestrictedHilbert :=
  P.finite_bundle.fstop_equivalence.restricted_unitary

def ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) :
    activePhysicalSubspace ≃ₗᵢ[ℝ]
      ActiveSectorHamiltonian.vacuumExcludedFStopSubspace :=
  P.finite_bundle.fstop_equivalence.physical_subspace_unitary

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_norm_map
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψ : ActiveSectorEquivalence.ContiguousRestrictedHilbert) :
    ‖P.restricted_unitary ψ‖ = ‖ψ‖ :=
  P.restricted_unitary.norm_map ψ

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_norm_map
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψ : activePhysicalSubspace) :
    ‖P.physical_subspace_unitary ψ‖ = ‖ψ‖ :=
  P.physical_subspace_unitary.norm_map ψ

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_restricts
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψ : activePhysicalSubspace) :
    P.finite_bundle.fstop_equivalence.fstop_restriction
        (P.physical_subspace_unitary ψ) =
      P.restricted_unitary
        (P.finite_bundle.fstop_equivalence.contiguous_restriction ψ) :=
  P.finite_bundle.fstop_equivalence.physical_subspace_unitary_restricts ψ

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_matches_restrictions
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψc : activePhysicalSubspace)
    (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace)
    (hcoord : ∀ k : ActiveSectorEquivalence.ActiveRank,
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k)) :
    P.restricted_unitary (P.finite_bundle.fstop_equivalence.contiguous_restriction ψc) =
      P.finite_bundle.fstop_equivalence.fstop_restriction ψf :=
  P.finite_bundle.fstop_equivalence.restriction_intertwining ψc ψf hcoord

/-- Legacy compatibility alias for the earlier F-stop-facing export name. -/
abbrev ContinuumMassGapProgramWithFStop := ContinuumMassGapProgramWithActiveSectorEquivalence

namespace ContinuumMassGapProgramWithFStop

def toContinuumMassGapProgram
    (P : ContinuumMassGapProgramWithFStop) : ContinuumMassGapProgram :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram P

theorem yields_clay_level_mass_gap_package
    (P : ContinuumMassGapProgramWithFStop) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = P.lift_obligations.uniform_spectral_bound.inherited_gap ∧
        C.gap = P.finite_bundle.projected_gap.gap :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.yields_clay_level_mass_gap_package P

theorem rank_weight_equivalence
    (P : ContinuumMassGapProgramWithFStop)
    (k : ActiveSectorEquivalence.ActiveRank) :
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) =
        sector_energy (SubspaceReindexing.contiguousIndexOfRank k) :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.rank_weight_equivalence P k

def restricted_unitary
    (P : ContinuumMassGapProgramWithFStop) :
    ActiveSectorEquivalence.ContiguousRestrictedHilbert ≃ₗᵢ[ℝ]
      ActiveSectorEquivalence.FStopRestrictedHilbert :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary P

def physical_subspace_unitary
    (P : ContinuumMassGapProgramWithFStop) :
    activePhysicalSubspace ≃ₗᵢ[ℝ]
      ActiveSectorHamiltonian.vacuumExcludedFStopSubspace :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary P

theorem restricted_unitary_norm_map
    (P : ContinuumMassGapProgramWithFStop)
    (ψ : ActiveSectorEquivalence.ContiguousRestrictedHilbert) :
    ‖P.restricted_unitary ψ‖ = ‖ψ‖ :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_norm_map P ψ

theorem physical_subspace_unitary_norm_map
    (P : ContinuumMassGapProgramWithFStop)
    (ψ : activePhysicalSubspace) :
    ‖P.physical_subspace_unitary ψ‖ = ‖ψ‖ :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_norm_map P ψ

theorem physical_subspace_unitary_restricts
    (P : ContinuumMassGapProgramWithFStop)
    (ψ : activePhysicalSubspace) :
    P.finite_bundle.fstop_equivalence.fstop_restriction
        (P.physical_subspace_unitary ψ) =
      P.restricted_unitary
        (P.finite_bundle.fstop_equivalence.contiguous_restriction ψ) :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_restricts P ψ

theorem restricted_unitary_matches_restrictions
    (P : ContinuumMassGapProgramWithFStop)
    (ψc : activePhysicalSubspace)
    (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace)
    (hcoord : ∀ k : ActiveSectorEquivalence.ActiveRank,
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k)) :
    P.restricted_unitary (P.finite_bundle.fstop_equivalence.contiguous_restriction ψc) =
      P.finite_bundle.fstop_equivalence.fstop_restriction ψf :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_matches_restrictions P ψc ψf hcoord

end ContinuumMassGapProgramWithFStop
