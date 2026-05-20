import A1FinitarySpectralOptions
import ModelHamiltonian
import SU3FlavorLatticeMap
import SubspaceReindexing

noncomputable section

namespace MassGapBMethodology

/-!
# A1 Recovered Numerical Evidence Bridge

The recovered constants backup contains a longer TorchLean-digestible numerical
surface: ten singular values, ten 256-entry basis vectors, the 729-flavor count,
and the period-33 active flavor list.  The live constants file intentionally kept
only the small scalar surface needed by the current finite certificates.

This module records the proof-bearing overlap without making the source artifact,
the calculation engine, or the model provenance part of the theorem identity.
Those details live as provenance strings and comments.  The mathematical surface
is named by what it proves: recovered singular data, a computed basis gap, the
period-33 active window, and the finite projected-gap route that can close A1.
-/

/-- Exact source path for the recovered constants backup. -/
def recoveredConstantsBackupPath : String :=
  "/mnt/doscratch/root-relocated/root/workspace/torchlean4physics_128_study/src/swap_backups/ModelConstants.lean.backup"

/-- Top-ten singular spectrum recorded by the recovered backup. -/
def recoveredSingularValuesTop10 : List ℝ := [
  0.95700009,
  0.64202327,
  0.62084948,
  0.60546426,
  0.60326093,
  0.59958084,
  0.59057135,
  0.58833852,
  0.57753343,
  0.57151600]

/-- The recovered backup stores ten basis vectors. -/
def recoveredBasisVectorCount : ℕ := 10

/-- Each recovered basis vector has 256 entries. -/
def recoveredBasisVectorDimension : ℕ := 256

/-- Total number of scalar basis-vector entries in the recovered backup. -/
def recoveredBasisScalarEntryCount : ℕ :=
  recoveredBasisVectorCount * recoveredBasisVectorDimension

/-- Total flavor count recorded by the recovered backup. -/
def recoveredTotalFlavors : ℕ := 729

/-- Period-33 active flavor list recorded by the recovered backup. -/
def recoveredActiveFlavorIndices : List ℕ :=
  [0, 33, 66, 99, 132, 165, 198, 231, 264, 297,
    330, 363, 396, 429, 462, 495, 528, 561, 594, 627, 660, 693]

/-- The recovered top-ten spectrum really has ten entries. -/
theorem recoveredSingularValuesTop10_length :
    recoveredSingularValuesTop10.length = 10 := by
  rfl

/-- The recovered first two singular values are exactly the current live spectrum. -/
theorem recoveredSingularValuesTop10_take_two_eq_current :
    recoveredSingularValuesTop10.take 2 = singular_values := by
  rfl

/-- The recovered basis block contains ten 256-entry vectors, i.e. 2560 scalar entries. -/
theorem recoveredBasisScalarEntryCount_eq :
    recoveredBasisScalarEntryCount = 2560 := by
  rfl

/-- The recovered total-flavor declaration matches the current finite state dimension. -/
theorem recoveredTotalFlavors_eq_current_dimension :
    recoveredTotalFlavors = flavor_state_dimension := by
  rfl

/-- The recovered active list has the current witness-layer active count. -/
theorem recoveredActiveFlavorIndices_length_eq_Nf :
    recoveredActiveFlavorIndices.length = Nf := by
  rfl

/-- The recovered active list is exactly the first 22 period-33 indices. -/
theorem recoveredActiveFlavorIndices_eq_period33_window :
    recoveredActiveFlavorIndices = (List.range 22).map (fun k => 33 * k) := by
  native_decide

/-- The recovered total-flavor count matches the typed `9 × 9 × 9` SU(3) flavor lattice. -/
theorem recoveredTotalFlavors_eq_su3FlavorLattice_cardinality :
    recoveredTotalFlavors = Fintype.card SU3FlavorLatticeMap.FlavorLattice := by
  rw [SU3FlavorLatticeMap.flavorLattice_cardinality]
  rfl

/-- The recovered active window has the same cardinality as the active rank set. -/
theorem recoveredActiveFlavorIndices_length_eq_activeRank_card :
    recoveredActiveFlavorIndices.length = Fintype.card SubspaceReindexing.ActiveRank := by
  rw [recoveredActiveFlavorIndices_length_eq_Nf]
  norm_num [Nf, SubspaceReindexing.ActiveRank, PeriodicWitnessReindexing.ActiveRank,
    FStopReindexWitness.ActiveRank, ProjectionWitnessCertificates.fStopActiveCount]

/-- The recovered SVD gap formula using the recovered top-two spectrum. -/
def recoveredSVDDeltaGap : ℝ :=
  -Real.log (recoveredSingularValuesTop10[1]! / recoveredSingularValuesTop10[0]!)

/-- The recovered SVD gap formula is definitionally the current `Δ_gap`. -/
theorem recoveredSVDDeltaGap_eq_current :
    recoveredSVDDeltaGap = Δ_gap := by
  rfl

/-- Positivity of the recovered SVD gap, transported from the live proof. -/
theorem recoveredSVDDeltaGap_pos : 0 < recoveredSVDDeltaGap := by
  rw [recoveredSVDDeltaGap_eq_current]
  exact Δ_gap_pos

/-- Compact bundle of the recovered numerical facts that are useful downstream. -/
structure RecoveredNumericalEvidence where
  source_path : String
  top_two_spectrum_matches_current : recoveredSingularValuesTop10.take 2 = singular_values
  spectral_ratio_certificate : ModelWitnessCertificates.ComputedSpectralRatioCertificate
  total_flavors_match_su3_flavor_lattice :
    recoveredTotalFlavors = Fintype.card SU3FlavorLatticeMap.FlavorLattice
  active_count_matches_current : recoveredActiveFlavorIndices.length = Nf
  active_count_matches_rank_cardinality :
    recoveredActiveFlavorIndices.length = Fintype.card SubspaceReindexing.ActiveRank
  active_indices_are_period33_window :
    recoveredActiveFlavorIndices = (List.range 22).map (fun k => 33 * k)
  recovered_svd_gap_pos : 0 < recoveredSVDDeltaGap
  computed_basis_gap_pos : 0 < computedBasisGapWitness
  computed_basis_gap_quadratic_bound :
    ∀ ψ : activePhysicalSubspace,
      computedBasisGapWitness * inner ℝ ψ ψ ≤
        inner ℝ (Model4PhysicalHamiltonian ψ) ψ
  projected_gap_closes_fold : Z3Ternary.cFold ≤ finiteProjectedGapCertificate.gap
  raw_computed_gap_is_subfold : computedBasisGapWitness < Z3Ternary.cFold

/-- The recovered backup is usable as a numerical provenance source for the projected route. -/
def recoveredNumericalEvidence : RecoveredNumericalEvidence where
  source_path := recoveredConstantsBackupPath
  top_two_spectrum_matches_current := recoveredSingularValuesTop10_take_two_eq_current
  spectral_ratio_certificate := ModelWitnessCertificates.computedSpectralRatioCertificate
  total_flavors_match_su3_flavor_lattice := recoveredTotalFlavors_eq_su3FlavorLattice_cardinality
  active_count_matches_current := recoveredActiveFlavorIndices_length_eq_Nf
  active_count_matches_rank_cardinality := recoveredActiveFlavorIndices_length_eq_activeRank_card
  active_indices_are_period33_window := recoveredActiveFlavorIndices_eq_period33_window
  recovered_svd_gap_pos := recoveredSVDDeltaGap_pos
  computed_basis_gap_pos := computedBasisGapWitness_pos
  computed_basis_gap_quadratic_bound := computedBasisGapWitness_quadratic_bound
  projected_gap_closes_fold := cFold_le_finiteProjectedGap
  raw_computed_gap_is_subfold := computedBasisGapWitness_lt_cFold

end MassGapBMethodology

end