import PeriodicWitnessReindexing

/-!
# Subspace Reindexing

This module exposes neutral projection/subspace terminology for the finite
rank-index bridge between the contiguous 22-state active block and the scattered
periodic selector used by the vacuum-excluded active indices.

It is introduced as the first compatibility-preserving migration step away from
the `FStop*` public naming surface, where `FStop` is legacy shorthand for the
archive's tri-state F-control selector (`F ∈ {-1, 0, +1}`).
-/

namespace SubspaceReindexing

abbrev FlavorIndex := PeriodicWitnessReindexing.FlavorIndex
abbrev ActiveRank := PeriodicWitnessReindexing.ActiveRank

def contiguousActiveIndex (i : FlavorIndex) : Prop :=
  PeriodicWitnessReindexing.contiguousActiveIndex i

instance : DecidablePred contiguousActiveIndex := fun i => by
  dsimp [contiguousActiveIndex]
  infer_instance

def contiguousActiveIndices : Finset FlavorIndex :=
  PeriodicWitnessReindexing.contiguousActiveIndices

def periodicActiveIndexOfRank (k : ActiveRank) : FlavorIndex :=
  PeriodicWitnessReindexing.periodicWitnessIndexOfRank k

def contiguousIndexOfRank (k : ActiveRank) : FlavorIndex :=
  PeriodicWitnessReindexing.contiguousIndexOfRank k

theorem contiguousActiveIndices_card_eq_22 :
    contiguousActiveIndices.card = ProjectionWitnessCertificates.fStopActiveCount := by
  simpa [contiguousActiveIndices] using
    PeriodicWitnessReindexing.contiguousActiveIndices_card_eq_22

theorem contiguousStillnessCount_eq_707 :
    ProjectionWitnessCertificates.totalStates - contiguousActiveIndices.card = 707 := by
  rw [contiguousActiveIndices_card_eq_22]
  norm_num [ProjectionWitnessCertificates.totalStates,
    ProjectionWitnessCertificates.fStopActiveCount]

/-- Neutral alias for the size of the complement of the contiguous active block. -/
theorem contiguousComplementCount_eq_707 :
    ProjectionWitnessCertificates.totalStates - contiguousActiveIndices.card = 707 := by
  exact contiguousStillnessCount_eq_707

theorem periodicActiveIndexOfRank_mem (k : ActiveRank) :
    periodicActiveIndexOfRank k ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
  simpa [periodicActiveIndexOfRank] using
    PeriodicWitnessReindexing.periodicWitnessIndexOfRank_mem k

theorem contiguousIndexOfRank_mem (k : ActiveRank) :
    contiguousIndexOfRank k ∈ contiguousActiveIndices := by
  simpa [contiguousIndexOfRank, contiguousActiveIndices] using
    PeriodicWitnessReindexing.contiguousIndexOfRank_mem k

theorem periodicActiveIndexOfRank_image_eq_vacuumExcludedActiveIndices :
    Finset.univ.image periodicActiveIndexOfRank =
      ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
  simpa [periodicActiveIndexOfRank] using
    PeriodicWitnessReindexing.periodicWitnessIndexOfRank_image_eq_vacuumExcludedActiveIndices

theorem contiguousIndexOfRank_image_eq_contiguousActiveIndices :
    Finset.univ.image contiguousIndexOfRank = contiguousActiveIndices := by
  simpa [contiguousIndexOfRank, contiguousActiveIndices] using
    PeriodicWitnessReindexing.contiguousIndexOfRank_image_eq_contiguousActiveIndices

theorem periodicActiveIndexOfRank_injective : Function.Injective periodicActiveIndexOfRank := by
  simpa [periodicActiveIndexOfRank] using
    PeriodicWitnessReindexing.periodicWitnessIndexOfRank_injective

theorem contiguousIndexOfRank_injective : Function.Injective contiguousIndexOfRank := by
  simpa [contiguousIndexOfRank] using
    PeriodicWitnessReindexing.contiguousIndexOfRank_injective

end SubspaceReindexing