import FStopReindexWitness

/-!
# Periodic Witness Reindexing

Canonical witness-framed bridge data between the contiguous active block
`707..728` and the vacuum-excluded periodic selector `33, 66, ..., 726`.

This module is the neutral public surface for the finite rank-index bridge.
The legacy `FStopReindexWitness` file and namespace remain available as
compatibility shims; there `FStop` refers to the archive's tri-state F-control
selector (`F ∈ {-1, 0, +1}`).
-/

namespace PeriodicWitnessReindexing

abbrev FlavorIndex := FStopReindexWitness.FlavorIndex
abbrev ActiveRank := FStopReindexWitness.ActiveRank

def contiguousActiveIndex (i : FlavorIndex) : Prop :=
  FStopReindexWitness.contiguousPhysicalIndex i

instance : DecidablePred contiguousActiveIndex := fun i => by
  dsimp [contiguousActiveIndex]
  infer_instance

def contiguousActiveIndices : Finset FlavorIndex :=
  FStopReindexWitness.contiguousPhysicalIndices

def periodicWitnessIndexOfRank (k : ActiveRank) : FlavorIndex :=
  FStopReindexWitness.fStopIndexOfRank k

def contiguousIndexOfRank (k : ActiveRank) : FlavorIndex :=
  FStopReindexWitness.contiguousIndexOfRank k

theorem contiguousActiveIndices_card_eq_22 :
    contiguousActiveIndices.card = ProjectionWitnessCertificates.fStopActiveCount := by
  simpa [contiguousActiveIndices] using
    FStopReindexWitness.contiguousPhysicalIndices_card_eq_22

theorem contiguousStillnessCount_eq_707 :
    ProjectionWitnessCertificates.totalStates - contiguousActiveIndices.card = 707 := by
  rw [contiguousActiveIndices_card_eq_22]
  norm_num [ProjectionWitnessCertificates.totalStates,
    ProjectionWitnessCertificates.fStopActiveCount]

/-- Neutral alias for the size of the complement of the contiguous 22-state block. -/
theorem contiguousComplementCount_eq_707 :
    ProjectionWitnessCertificates.totalStates - contiguousActiveIndices.card = 707 := by
  exact contiguousStillnessCount_eq_707

theorem periodicWitnessIndexOfRank_mem (k : ActiveRank) :
    periodicWitnessIndexOfRank k ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
  simpa [periodicWitnessIndexOfRank] using FStopReindexWitness.fStopIndexOfRank_mem k

theorem contiguousIndexOfRank_mem (k : ActiveRank) :
    contiguousIndexOfRank k ∈ contiguousActiveIndices := by
  simpa [contiguousIndexOfRank, contiguousActiveIndices] using
    FStopReindexWitness.contiguousIndexOfRank_mem k

theorem periodicWitnessIndexOfRank_image_eq_vacuumExcludedActiveIndices :
    Finset.univ.image periodicWitnessIndexOfRank =
      ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
  simpa [periodicWitnessIndexOfRank] using
    FStopReindexWitness.fStopIndexOfRank_image_eq_vacuumExcludedActiveIndices

theorem contiguousIndexOfRank_image_eq_contiguousActiveIndices :
    Finset.univ.image contiguousIndexOfRank = contiguousActiveIndices := by
  simpa [contiguousIndexOfRank, contiguousActiveIndices] using
    FStopReindexWitness.contiguousIndexOfRank_image_eq_contiguousPhysicalIndices

theorem periodicWitnessIndexOfRank_injective : Function.Injective periodicWitnessIndexOfRank := by
  simpa [periodicWitnessIndexOfRank] using FStopReindexWitness.fStopIndexOfRank_injective

theorem contiguousIndexOfRank_injective : Function.Injective contiguousIndexOfRank := by
  simpa [contiguousIndexOfRank] using FStopReindexWitness.contiguousIndexOfRank_injective

end PeriodicWitnessReindexing