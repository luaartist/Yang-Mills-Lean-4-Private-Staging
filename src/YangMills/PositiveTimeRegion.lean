import FiniteTorusReflection

namespace PositiveTimeRegion

noncomputable section

open FiniteTorusReflection

/-!
# Positive-Time Regions On The Finite Torus

This module hardens the next torus/reflection-positivity seam.  The finite
torus is periodic, so there is no canonical global order on the `ZMod L` time
coordinate.  We therefore make the time cut explicit as data and prove the
support-closure facts that a later Wilson-action reflection-positivity theorem
will need.
-/

/-- A chosen positive/negative time cut on the finite periodic torus. -/
structure PositiveTimeCut (L : Nat) where
  positiveRegion : Set (FiniteTorus4 L)
  negativeRegion : Set (FiniteTorus4 L)
  theta_maps_positive :
    ∀ p : FiniteTorus4 L, p ∈ positiveRegion ->
      euclideanTimeReflection p ∈ negativeRegion
  theta_maps_negative :
    ∀ p : FiniteTorus4 L, p ∈ negativeRegion ->
      euclideanTimeReflection p ∈ positiveRegion

/-- The reflected image of a region under Euclidean time reflection. -/
def reflectedRegion {L : Nat} (R : Set (FiniteTorus4 L)) : Set (FiniteTorus4 L) :=
  euclideanTimeReflection '' R

theorem mem_reflectedRegion_of_mem {L : Nat} {R : Set (FiniteTorus4 L)}
    {p : FiniteTorus4 L} (hp : p ∈ R) :
    euclideanTimeReflection p ∈ reflectedRegion R :=
  ⟨p, hp, rfl⟩

/-- A conservative explicit cut: every nonzero time slice is treated as off-plane. -/
def nonzeroTimeRegion {L : Nat} : Set (FiniteTorus4 L) :=
  {p | p.time ≠ 0}

theorem euclideanTimeReflection_mem_nonzeroTimeRegion {L : Nat}
    {p : FiniteTorus4 L} (hp : p ∈ nonzeroTimeRegion) :
    euclideanTimeReflection p ∈ nonzeroTimeRegion := by
  simpa [nonzeroTimeRegion] using hp

/-- Nonzero-time convention for an explicit first positive-time cut. -/
def nonzeroTimeCut (L : Nat) : PositiveTimeCut L where
  positiveRegion := nonzeroTimeRegion
  negativeRegion := nonzeroTimeRegion
  theta_maps_positive := by
    intro p hp
    exact euclideanTimeReflection_mem_nonzeroTimeRegion hp
  theta_maps_negative := by
    intro p hp
    exact euclideanTimeReflection_mem_nonzeroTimeRegion hp

/-!
## Observable support rules

The actual observable algebra is not constructed here.  Instead, this records
the support behavior a later algebra instance must satisfy.  This lets us prove
the closure facts without pretending that Wilson observables have already been
defined.
-/

/-- Support rules for lattice observables on the finite torus. -/
structure ObservableSupportRules
    (L : Nat) (H : Type) [Zero H] [Add H] [SMul ℝ H] where
  support : H -> Set (FiniteTorus4 L)
  support_zero_subset_empty : support 0 ⊆ ∅
  support_add_subset :
    ∀ F G : H, support (F + G) ⊆ support F ∪ support G
  support_smul_subset :
    ∀ (a : ℝ) (F : H), support (a • F) ⊆ support F

/-- An observable is supported in a chosen region. -/
def SupportedIn
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (S : ObservableSupportRules L H) (F : H) (R : Set (FiniteTorus4 L)) : Prop :=
  S.support F ⊆ R

theorem SupportedIn.zero
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (S : ObservableSupportRules L H) (R : Set (FiniteTorus4 L)) :
    SupportedIn S (0 : H) R := by
  intro p hp
  exact False.elim (S.support_zero_subset_empty hp)

theorem SupportedIn.add
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    {S : ObservableSupportRules L H} {F G : H} {R : Set (FiniteTorus4 L)}
    (hF : SupportedIn S F R) (hG : SupportedIn S G R) :
    SupportedIn S (F + G) R := by
  intro p hp
  rcases S.support_add_subset F G hp with hpF | hpG
  · exact hF hpF
  · exact hG hpG

theorem SupportedIn.smul
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    {S : ObservableSupportRules L H} {F : H} {R : Set (FiniteTorus4 L)}
    (a : ℝ) (hF : SupportedIn S F R) :
    SupportedIn S (a • F) R := by
  intro p hp
  exact hF (S.support_smul_subset a F hp)

/-- Positive-time observable predicate for a chosen cut. -/
def PositiveTimeObservable
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (cut : PositiveTimeCut L) (S : ObservableSupportRules L H) (F : H) : Prop :=
  SupportedIn S F cut.positiveRegion

theorem PositiveTimeObservable.zero
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (cut : PositiveTimeCut L) (S : ObservableSupportRules L H) :
    PositiveTimeObservable cut S (0 : H) :=
  SupportedIn.zero S cut.positiveRegion

theorem PositiveTimeObservable.add
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    {cut : PositiveTimeCut L} {S : ObservableSupportRules L H} {F G : H}
    (hF : PositiveTimeObservable cut S F)
    (hG : PositiveTimeObservable cut S G) :
    PositiveTimeObservable cut S (F + G) :=
  SupportedIn.add hF hG

theorem PositiveTimeObservable.smul
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    {cut : PositiveTimeCut L} {S : ObservableSupportRules L H} {F : H}
    (a : ℝ) (hF : PositiveTimeObservable cut S F) :
    PositiveTimeObservable cut S (a • F) :=
  SupportedIn.smul a hF

/-- Reflection sends positive-time support into the chosen negative region. -/
theorem PositiveTimeCut.reflection_maps_positive_support
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (cut : PositiveTimeCut L) (S : ObservableSupportRules L H)
    {F : H} (hF : PositiveTimeObservable cut S F) :
    reflectedRegion (S.support F) ⊆ cut.negativeRegion := by
  intro q hq
  rcases hq with ⟨p, hp, rfl⟩
  exact cut.theta_maps_positive p (hF hp)

/-- Optional support rule for a reflected observable map. -/
structure ObservableReflectionSupportRules
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (S : ObservableSupportRules L H) (theta : H -> H) where
  support_theta_subset_reflected :
    ∀ F : H, S.support (theta F) ⊆ reflectedRegion (S.support F)

theorem ObservableReflectionSupportRules.theta_maps_positive_to_negative
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    {cut : PositiveTimeCut L} {S : ObservableSupportRules L H}
    {theta : H -> H} (R : ObservableReflectionSupportRules S theta)
    {F : H} (hF : PositiveTimeObservable cut S F) :
    S.support (theta F) ⊆ cut.negativeRegion := by
  intro p hp
  exact cut.reflection_maps_positive_support S hF (R.support_theta_subset_reflected F hp)

/-- Build the half-space data used by the finite-torus reflection certificate. -/
def toLatticeHalfSpaceObservableData
    {L : Nat} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (cut : PositiveTimeCut L)
    (S : ObservableSupportRules L H)
    (theta : H -> H)
    (hTheta : Function.Involutive theta) :
    LatticeHalfSpaceObservableData L H where
  positiveRegion := cut.positiveRegion
  support := S.support
  theta := theta
  theta_involutive := hTheta
  positiveTimeSubspace := {F | PositiveTimeObservable cut S F}
  positiveTimeSubspace_sound := by
    intro F hF
    exact hF

end

end PositiveTimeRegion