import FiniteLatticeLinks

/-!
# WILSONRP-0001: Bridge classification on the finite periodic torus

This module supplies the **double-extended bridge** predicates the
Wilson-action reflection-positivity programme depends on.  We classify the
time coordinate `t : ZMod L` into three mutually exhaustive cases:

* `IsBridgeTime t`   — `t = -t` in `ZMod L`.  For even `L` this is the two
  reflection planes `{0, L/2}`; for odd `L` it collapses to `{0}`.
* `IsPositiveBulkTime t` — `0 < t.val ∧ t.val < L/2`.
* `IsNegativeBulkTime t` — `0 < (-t).val ∧ (-t).val < L/2`, equivalently
  `L/2 < t.val < L`.

Lifted to `FiniteTorus4 L` and `LatticeLink L` this gives `IsBridgeSite` and
`IsBridgeLink`, plus the equivalence
`IsBridgeSite p ↔ euclideanTimeReflection p = p`.

The probe `BridgePlaquetteSetProbe_AbsorbVariant` showed the lower-only
absorb variant leaves a `sorry` at `t = L/2`.  The classification proven
here closes that gap.  In addition we package `LatticeLink.reflected` as a
bundled `Equiv` (a lookahead for WILSONRP-0002 B3).

This file is additive: it does **not** replace any existing predicate.
Existing `FiniteLatticeLinks.LatticeLink.reflected` is unchanged.

Process discipline: Probe-first.  Probes 4 / 4b / 5 / 5b validated the
shape; we now promote to source-level discipline with full coverage proofs.
-/

namespace FiniteLatticeLinks

open FiniteTorusReflection

noncomputable section

/-! ## Time-coordinate classification -/

/-- A time coordinate is a *bridge time* when it is fixed by reflection
in `ZMod L`, i.e. `t = -t`.  Equivalently `2 * t = 0`. -/
def IsBridgeTime {L : Nat} (t : ZMod L) : Prop := t = -t

instance instDecidableIsBridgeTime {L : Nat} (t : ZMod L) :
    Decidable (IsBridgeTime t) := by
  unfold IsBridgeTime; infer_instance

/-- The positive-time bulk: `0 < t.val ∧ 2 * t.val < L`.

Using `2 * t.val < L` instead of `t.val < L / 2` is the parity-clean form:
for even `L` they agree, and for odd `L` it gives the right ceiling so the
three-class partition is exhaustive (cf. the open question in roadmap A4). -/
def IsPositiveBulkTime {L : Nat} (t : ZMod L) : Prop :=
  0 < t.val ∧ 2 * t.val < L

instance instDecidableIsPositiveBulkTime {L : Nat} (t : ZMod L) :
    Decidable (IsPositiveBulkTime t) := by
  unfold IsPositiveBulkTime; infer_instance

/-- The negative-time bulk: the reflection image of the positive bulk. -/
def IsNegativeBulkTime {L : Nat} (t : ZMod L) : Prop :=
  0 < ((-t : ZMod L)).val ∧ 2 * ((-t : ZMod L)).val < L

instance instDecidableIsNegativeBulkTime {L : Nat} (t : ZMod L) :
    Decidable (IsNegativeBulkTime t) := by
  unfold IsNegativeBulkTime; infer_instance

/-! ## Site- and link-level lifts -/

/-- Site-level bridge predicate: the time component is reflection-fixed. -/
def IsBridgeSite {L : Nat} (p : FiniteTorus4 L) : Prop := IsBridgeTime p.time

instance instDecidableIsBridgeSite {L : Nat} (p : FiniteTorus4 L) :
    Decidable (IsBridgeSite p) :=
  inferInstanceAs (Decidable (IsBridgeTime p.time))

/-- A directed link is a *bridge link* if it is a temporal link whose source
sits on one of the (one or two) reflection planes. -/
def IsBridgeLink {L : Nat} (e : LatticeLink L) : Prop :=
  e.direction = LatticeDirection.time ∧ IsBridgeSite e.source

instance instDecidableIsBridgeLink {L : Nat} (e : LatticeLink L) :
    Decidable (IsBridgeLink e) := by
  unfold IsBridgeLink; infer_instance

/-! ## Core characterizations -/

/-- **Bridge characterization at the site level.**  A site is a bridge site
iff it is fixed by `euclideanTimeReflection`. -/
theorem isBridgeSite_iff_reflection_fixed {L : Nat} (p : FiniteTorus4 L) :
    IsBridgeSite p ↔ euclideanTimeReflection p = p := by
  unfold IsBridgeSite IsBridgeTime
  constructor
  · intro h
    cases p with
    | mk t x1 x2 x3 =>
      simp only [euclideanTimeReflection]
      have : -t = t := h.symm
      simp [this]
  · intro h
    cases p with
    | mk t x1 x2 x3 =>
      simp only [euclideanTimeReflection, FiniteTorus4.mk.injEq] at h
      exact h.1.symm

/-- The reflection plane `t = 0` is a bridge time. -/
theorem isBridgeTime_zero {L : Nat} : IsBridgeTime (0 : ZMod L) := by
  unfold IsBridgeTime; simp

/-! ## Disjointness lemmas -/

/-- Bridge times are disjoint from positive-bulk times. -/
theorem not_isPositiveBulkTime_of_isBridgeTime {L : Nat} [NeZero L]
    {t : ZMod L} (hB : IsBridgeTime t) : ¬ IsPositiveBulkTime t := by
  rintro ⟨hpos, hlt⟩
  -- t ≠ 0 since 0 < t.val
  have ht_ne : t ≠ 0 := by
    intro h; rw [h, ZMod.val_zero] at hpos; exact lt_irrefl 0 hpos
  -- IsBridgeTime t says t = -t, hence (-t).val = t.val.
  have hval : (-t).val = t.val := by
    have h_eq : -t = t := hB.symm
    rw [h_eq]
  -- Apply neg_val: (-t).val = L - t.val.
  haveI : NeZero t := ⟨ht_ne⟩
  have hneg : (-t).val = L - t.val := ZMod.val_neg_of_ne_zero t
  -- t.val < L always
  have htlt : t.val < L := ZMod.val_lt t
  -- So t.val = L - t.val ⇒ 2 * t.val = L ⇒ contradicts 2 * t.val < L.
  have h2 : 2 * t.val = L := by rw [hval] at hneg; omega
  omega

/-! ## Coverage theorem -/

/-- **A3 — Coverage**: every time coordinate is bridge, positive-bulk, or
negative-bulk.  These three cases are mutually exhaustive. -/
theorem time_classification_covers {L : Nat} [NeZero L] (t : ZMod L) :
    IsBridgeTime t ∨ IsPositiveBulkTime t ∨ IsNegativeBulkTime t := by
  by_cases h0 : t = 0
  · left; rw [h0]; exact isBridgeTime_zero
  · -- t ≠ 0, so t.val > 0 and (-t).val = L - t.val.
    have hpos : 0 < t.val := by
      have := (ZMod.val_eq_zero t).not.mpr h0
      omega
    haveI : NeZero t := ⟨h0⟩
    have hneg : (-t).val = L - t.val := ZMod.val_neg_of_ne_zero t
    -- t.val < L (always)
    have htlt : t.val < L := ZMod.val_lt t
    by_cases hlt2 : 2 * t.val < L
    · right; left; exact ⟨hpos, hlt2⟩
    · -- 2 * t.val ≥ L
      by_cases heq : 2 * t.val = L
      · -- Reflection-fixed: 2 * t.val = L ⇒ t + t = 0 ⇒ t = -t.
        left
        show t = -t
        have hsum : t + t = 0 := by
          have hn : t.val + t.val = L := by omega
          have hcast : (((t.val + t.val : ℕ)) : ZMod L) = (0 : ZMod L) := by
            rw [hn]; exact_mod_cast ZMod.natCast_self L
          calc t + t
              = ((t.val : ℕ) : ZMod L) + ((t.val : ℕ) : ZMod L) := by
                rw [ZMod.natCast_zmod_val]
            _ = ((t.val + t.val : ℕ) : ZMod L) := by push_cast; rfl
            _ = 0 := hcast
        exact eq_neg_of_add_eq_zero_left hsum
      · -- 2 * t.val > L strictly: negative bulk.
        right; right
        refine ⟨?_, ?_⟩
        · rw [hneg]; omega
        · rw [hneg]; omega

/-! ## `LatticeLink.reflected` as a bundled `Equiv`

This is a lookahead for WILSONRP-0002 (obligation B3): the measure-preserving
proof needs `LatticeLink.reflected` packaged as a self-equivalence. -/

/-- `LatticeLink.reflected` is an involution. -/
theorem LatticeLink.reflected_involutive {L : Nat} :
    Function.Involutive (@LatticeLink.reflected L) := by
  intro e
  cases e with
  | mk source direction =>
    simp only [LatticeLink.reflected]
    congr 1
    exact euclideanTimeReflection_involutive source

/-- `LatticeLink.reflected` as a self-equivalence on `LatticeLink L`. -/
def LatticeLink.reflectedEquiv (L : Nat) : LatticeLink L ≃ LatticeLink L :=
  Function.Involutive.toPerm _ LatticeLink.reflected_involutive

@[simp] theorem LatticeLink.reflectedEquiv_apply (L : Nat) (e : LatticeLink L) :
    LatticeLink.reflectedEquiv L e = e.reflected := rfl

@[simp] theorem LatticeLink.reflectedEquiv_symm_apply (L : Nat)
    (e : LatticeLink L) :
    (LatticeLink.reflectedEquiv L).symm e = e.reflected := rfl

end

end FiniteLatticeLinks
