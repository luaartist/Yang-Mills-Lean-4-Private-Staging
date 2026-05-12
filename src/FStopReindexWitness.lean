import ProjectionWitnessCertificates

/-!
# F-Stop Reindex Witness

Legacy compatibility module for the period-33 rank-index bridge. The canonical
non-legacy surface now lives in `PeriodicWitnessReindexing.lean`.

Here `FStop` is legacy shorthand for the archive's tri-state F-control selector
(`F ∈ {-1, 0, +1}`), not camera wording.

The existing finite Hamiltonian theorem uses the contiguous active block `707..728`.
The archive's F-stop selector uses the scattered period-33 block `33, 66, ..., 726`
after excluding the vacuum coordinate. This file records the finite rank-indexed
bridge data needed for a later permutation/reindexing theorem.
-/

namespace FStopReindexWitness

abbrev FlavorIndex := ProjectionWitnessCertificates.FlavorIndex
abbrev ActiveRank := Fin ProjectionWitnessCertificates.fStopActiveCount

def contiguousPhysicalIndex (i : FlavorIndex) : Prop :=
  707 ≤ i.val

instance : DecidablePred contiguousPhysicalIndex := fun i => by
  unfold contiguousPhysicalIndex
  infer_instance

def contiguousPhysicalIndices : Finset FlavorIndex :=
  Finset.univ.filter contiguousPhysicalIndex

def fStopIndexOfRank (k : ActiveRank) : FlavorIndex :=
  ⟨ProjectionWitnessCertificates.fStopPeriod * (k.val + 1), by
    have hk : k.val < ProjectionWitnessCertificates.fStopActiveCount := k.isLt
    unfold ProjectionWitnessCertificates.totalStates ProjectionWitnessCertificates.fStopPeriod
      ProjectionWitnessCertificates.fStopActiveCount at *
    omega⟩

def contiguousIndexOfRank (k : ActiveRank) : FlavorIndex :=
  ⟨707 + k.val, by
    have hk : k.val < ProjectionWitnessCertificates.fStopActiveCount := k.isLt
    unfold ProjectionWitnessCertificates.totalStates ProjectionWitnessCertificates.fStopActiveCount at *
    omega⟩

theorem contiguousPhysicalIndices_card_eq_22 :
    contiguousPhysicalIndices.card = ProjectionWitnessCertificates.fStopActiveCount := by
  native_decide

theorem contiguousStillnessCount_eq_707 :
    ProjectionWitnessCertificates.totalStates - contiguousPhysicalIndices.card = 707 := by
  native_decide

/-- Neutral alias for the size of the complement of the contiguous 22-state block. -/
theorem contiguousComplementCount_eq_707 :
    ProjectionWitnessCertificates.totalStates - contiguousPhysicalIndices.card = 707 := by
  exact contiguousStillnessCount_eq_707

theorem contiguousPhysicalIndices_card_eq_vacuumExcludedFStop_card :
    contiguousPhysicalIndices.card =
      ProjectionWitnessCertificates.vacuumExcludedActiveIndices.card := by
  native_decide

theorem rawMod33ActiveIndices_card_eq_contiguous_card_add_one :
    ProjectionWitnessCertificates.rawMod33ActiveIndices.card =
      contiguousPhysicalIndices.card + 1 := by
  native_decide

theorem fStopIndexOfRank_mem (k : ActiveRank) :
    fStopIndexOfRank k ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
  fin_cases k <;> native_decide

theorem contiguousIndexOfRank_mem (k : ActiveRank) :
    contiguousIndexOfRank k ∈ contiguousPhysicalIndices := by
  fin_cases k <;> native_decide

theorem fStopIndexOfRank_image_eq_vacuumExcludedActiveIndices :
    Finset.univ.image fStopIndexOfRank =
      ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
  native_decide

theorem contiguousIndexOfRank_image_eq_contiguousPhysicalIndices :
    Finset.univ.image contiguousIndexOfRank = contiguousPhysicalIndices := by
  native_decide

theorem fStopIndexOfRank_injective : Function.Injective fStopIndexOfRank := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [fStopIndexOfRank] at hv
  unfold ProjectionWitnessCertificates.fStopPeriod at hv
  omega

theorem contiguousIndexOfRank_injective : Function.Injective contiguousIndexOfRank := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [contiguousIndexOfRank] at hv
  omega

end FStopReindexWitness