import Mathlib

/-!
# Projection Witness Certificates

This file records the arithmetic side of the 22 active / 707 complement
partition.

The legacy `fStop*` names come from the archive's tri-state F-control selector
(`F ∈ {-1, 0, +1}`) and are retained here only for compatibility with older
proof steps.

The archive repeatedly points to a period-33 selector, but there are two distinct
22-state conventions:

* zero-including F-stop window: `0, 33, ..., 693`;
* vacuum-excluding active window: `33, 66, ..., 726`.

The raw predicate `i % 33 = 0` on `Fin 729` has 23 elements, because it includes
both `0` and `726`. We keep that fact as a theorem so later proof steps cannot
accidentally collapse the two conventions.
-/

namespace ProjectionWitnessCertificates

def totalStates : Nat := 729
def fStopPeriod : Nat := 33
def fStopActiveCount : Nat := 22
def fStopWindowLimit : Nat := fStopPeriod * fStopActiveCount

abbrev FlavorIndex := Fin totalStates

def idx0 : FlavorIndex := ⟨0, by native_decide⟩
def idx693 : FlavorIndex := ⟨693, by native_decide⟩
def idx726 : FlavorIndex := ⟨726, by native_decide⟩

def rawMod33ActiveIndex (i : FlavorIndex) : Prop :=
  i.val % fStopPeriod = 0

def fStopActiveIndex (i : FlavorIndex) : Prop :=
  rawMod33ActiveIndex i ∧ i.val < fStopWindowLimit

def vacuumExcludedActiveIndex (i : FlavorIndex) : Prop :=
  rawMod33ActiveIndex i ∧ i.val ≠ 0

instance : DecidablePred rawMod33ActiveIndex := fun i => by
  unfold rawMod33ActiveIndex
  infer_instance

instance : DecidablePred fStopActiveIndex := fun i => by
  unfold fStopActiveIndex rawMod33ActiveIndex
  infer_instance

instance : DecidablePred vacuumExcludedActiveIndex := fun i => by
  unfold vacuumExcludedActiveIndex rawMod33ActiveIndex
  infer_instance

def rawMod33ActiveIndices : Finset FlavorIndex :=
  Finset.univ.filter rawMod33ActiveIndex

def fStopActiveIndices : Finset FlavorIndex :=
  Finset.univ.filter fStopActiveIndex

def vacuumExcludedActiveIndices : Finset FlavorIndex :=
  Finset.univ.filter vacuumExcludedActiveIndex

def fStopBoundaryExtendedIndices : Finset FlavorIndex :=
  insert idx726 fStopActiveIndices

def temporalQuantumMilli : Nat := 24
def halfThresholdMilli : Nat := 500
def fStopTemporalLoadMilli : Nat :=
  fStopActiveCount * temporalQuantumMilli
def firstStaticTemporalLoadMilli : Nat :=
  (fStopActiveCount + 1) * temporalQuantumMilli

theorem fStopWindowLimit_eq_726 : fStopWindowLimit = 726 := by
  native_decide

theorem rawMod33ActiveIndices_mem_iff (i : FlavorIndex) :
    i ∈ rawMod33ActiveIndices ↔ i.val % fStopPeriod = 0 := by
  simp [rawMod33ActiveIndices, rawMod33ActiveIndex]

theorem fStopActiveIndices_mem_iff (i : FlavorIndex) :
    i ∈ fStopActiveIndices ↔ i.val % fStopPeriod = 0 ∧ i.val < fStopWindowLimit := by
  simp [fStopActiveIndices, fStopActiveIndex, rawMod33ActiveIndex]

theorem vacuumExcludedActiveIndices_mem_iff (i : FlavorIndex) :
    i ∈ vacuumExcludedActiveIndices ↔ i.val % fStopPeriod = 0 ∧ i.val ≠ 0 := by
  simp [vacuumExcludedActiveIndices, vacuumExcludedActiveIndex, rawMod33ActiveIndex]

theorem rawMod33ActiveIndex_zero : rawMod33ActiveIndex idx0 := by
  native_decide

theorem fStopActiveIndex_zero : fStopActiveIndex idx0 := by
  native_decide

theorem fStopActiveIndex_693 : fStopActiveIndex idx693 := by
  native_decide

theorem not_fStopActiveIndex_726 : ¬ fStopActiveIndex idx726 := by
  native_decide

theorem rawMod33ActiveIndex_726 : rawMod33ActiveIndex idx726 := by
  native_decide

theorem rawMod33ActiveIndex_726_lt_total : idx726.val < totalStates := by
  native_decide

theorem rawMod33PredicateIncludesBoundary726 :
    rawMod33ActiveIndex idx726 ∧ idx726.val < totalStates := by
  native_decide

theorem not_vacuumExcludedActiveIndex_zero : ¬ vacuumExcludedActiveIndex idx0 := by
  native_decide

theorem vacuumExcludedActiveIndex_726 : vacuumExcludedActiveIndex idx726 := by
  native_decide

theorem rawMod33ActiveIndices_card_eq_23 : rawMod33ActiveIndices.card = 23 := by
  native_decide

theorem rawMod33ActiveIndices_card_ne_22 : rawMod33ActiveIndices.card ≠ fStopActiveCount := by
  native_decide

theorem fStopBoundaryExtendedIndices_card_eq_23 :
    fStopBoundaryExtendedIndices.card = 23 := by
  native_decide

theorem fStopBoundaryExtendedIndices_eq_rawMod33ActiveIndices :
    fStopBoundaryExtendedIndices = rawMod33ActiveIndices := by
  native_decide

theorem rawMod33ActiveIndices_card_eq_fStop_card_add_one :
    rawMod33ActiveIndices.card = fStopActiveIndices.card + 1 := by
  native_decide

theorem fStopActiveIndices_card_eq_22 : fStopActiveIndices.card = fStopActiveCount := by
  native_decide

theorem vacuumExcludedActiveIndices_card_eq_22 :
    vacuumExcludedActiveIndices.card = fStopActiveCount := by
  native_decide

theorem fStopStillnessCount_eq_707 : totalStates - fStopActiveIndices.card = 707 := by
  native_decide

theorem vacuumExcludedStillnessCount_eq_707 :
    totalStates - vacuumExcludedActiveIndices.card = 707 := by
  native_decide

/-- Neutral alias for the size of the complement of the 22-state F-selector block. -/
theorem fStopComplementCount_eq_707 : totalStates - fStopActiveIndices.card = 707 := by
  exact fStopStillnessCount_eq_707

/-- Neutral alias for the size of the complement of the vacuum-excluded active block. -/
theorem vacuumExcludedComplementCount_eq_707 :
    totalStates - vacuumExcludedActiveIndices.card = 707 := by
  exact vacuumExcludedStillnessCount_eq_707

theorem fStopActivationRate_num_den :
    (fStopActiveIndices.card, totalStates) = (22, 729) := by
  native_decide

theorem vacuumExcludedActivationRate_num_den :
    (vacuumExcludedActiveIndices.card, totalStates) = (22, 729) := by
  native_decide

theorem fStopTemporalLoadMilli_eq_528 :
    fStopTemporalLoadMilli = 528 := by
  native_decide

theorem firstStaticTemporalLoadMilli_eq_552 :
    firstStaticTemporalLoadMilli = 552 := by
  native_decide

theorem temporalBoundaryIncrement_eq_24 :
    firstStaticTemporalLoadMilli - fStopTemporalLoadMilli = temporalQuantumMilli := by
  native_decide

theorem fStopTemporalLoad_before_firstStatic :
    fStopTemporalLoadMilli < firstStaticTemporalLoadMilli := by
  native_decide

theorem halfThreshold_lt_fStopTemporalLoad :
    halfThresholdMilli < fStopTemporalLoadMilli := by
  native_decide

theorem not_fStopTemporalLoad_lt_halfThreshold :
    ¬ fStopTemporalLoadMilli < halfThresholdMilli := by
  native_decide

end ProjectionWitnessCertificates
