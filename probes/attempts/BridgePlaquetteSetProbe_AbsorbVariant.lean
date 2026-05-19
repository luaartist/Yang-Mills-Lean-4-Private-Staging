import FiniteLatticeLinks
import WilsonBridgeSet
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Probe 4b: Absorb-Variant Plaquette Partition

**Purpose**: Probe 4 showed `ZeroTimeSpatial` plaquettes exist and are NOT
bridge plaquettes under the strict definition.  This probe tests the
**absorb mitigation**: extend `IsBridgePlaquette` to include them, then check
that:

1. The extended bridge class covers all `time = 0` plaquettes.
2. The extended bridge class + `PositiveBulk` (`time ∈ {1, …, L/2-1}`) +
   `NegativeBulk` (`time ∈ {L/2+1, …, L-1}`) partition `Plaquette L`.
3. The extension is still compatible with the bridge-link `Finset` of
   `BridgeLinkSetProbe` (link-side definition unchanged — only the plaquette
   classification changes).

**Status**: probe — NOT part of `lake build`.  Run with:
```
lake env lean probes/attempts/BridgePlaquetteSetProbe_AbsorbVariant.lean
```

**Outcome gates**:
- ✅ green: the absorb-variant gives a clean three-class partition.  This is
  the path of least resistance for `WilsonReflectionPositivity.lean`.
- ❌ red: must use the strict four-class partition instead.

**Caveat (not yet probed)**: even if the partition cleanly works, absorbing
`ZeroTimeSpatial` into `S_bridge` changes the Fubini split shape — `S_bridge`
will now depend on spatial-at-`t=0` link variables too, NOT only bridge
(temporal-at-`t=0`) link variables.  The Probe 2 Fubini split is over the
**link** partition, which we'd then need to extend to include `t=0` spatial
links in the bridge side.  See `AwarenessEnabledMetadataIntegrity`-style
fallback note in `probes/MANIFEST.md` for the conceptual hook.
-/

namespace WilsonRPProbe.BridgePlaquetteAbsorb

open FiniteTorusReflection FiniteLatticeLinks

/-! ### Fintype plumbing (duplicated) -/

instance instFintypeFiniteTorus4 (L : Nat) [NeZero L] :
    Fintype (FiniteTorus4 L) :=
  Fintype.ofEquiv ((ZMod L) × (ZMod L) × (ZMod L) × (ZMod L))
    { toFun := fun p => { time := p.1, x1 := p.2.1, x2 := p.2.2.1, x3 := p.2.2.2 }
      invFun := fun q => (q.time, q.x1, q.x2, q.x3)
      left_inv := by intro p; rfl
      right_inv := by intro q; cases q; rfl }

instance instFintypeLatticeDirection : Fintype LatticeDirection where
  elems := {LatticeDirection.time, LatticeDirection.x1, LatticeDirection.x2, LatticeDirection.x3}
  complete := by intro d; cases d <;> decide

instance instFintypePlaquette (L : Nat) [NeZero L] : Fintype (Plaquette L) :=
  Fintype.ofEquiv (FiniteTorus4 L × LatticeDirection × LatticeDirection)
    { toFun := fun t => { base := t.1, mu := t.2.1, nu := t.2.2 }
      invFun := fun p => (p.base, p.mu, p.nu)
      left_inv := by intro t; rfl
      right_inv := by intro p; cases p; rfl }

/-! ### Bridge-link predicate (link-side unchanged from Probe 1) -/

def IsBridge {L : Nat} (e : LatticeLink L) : Prop :=
  e.source.time = 0 ∧ e.direction = .time

instance {L : Nat} (e : LatticeLink L) : Decidable (IsBridge e) := by
  unfold IsBridge; infer_instance

def plaquetteLinks {L : Nat} (p : FiniteTorus4 L) (mu nu : LatticeDirection) :
    List (LatticeLink L) :=
  [ { source := p,         direction := mu }
  , { source := shift p mu, direction := nu }
  , { source := shift p nu, direction := mu }
  , { source := p,         direction := nu } ]

def IsStrictBridgePlaquette {L : Nat} (q : Plaquette L) : Prop :=
  ∃ e ∈ plaquetteLinks q.base q.mu q.nu, IsBridge e

instance {L : Nat} (q : Plaquette L) : Decidable (IsStrictBridgePlaquette q) := by
  unfold IsStrictBridgePlaquette; infer_instance

/-! ### Absorb-extended bridge class: strict-bridge OR `time = 0` -/

/-- Extended bridge predicate: a plaquette is "bridge" if it either touches a
bridge link OR is based on the `time = 0` reflection plane. -/
def IsBridgePlaquette' {L : Nat} (q : Plaquette L) : Prop :=
  IsStrictBridgePlaquette q ∨ q.base.time = 0

instance {L : Nat} (q : Plaquette L) : Decidable (IsBridgePlaquette' q) := by
  unfold IsBridgePlaquette'; infer_instance

/-! ### Three-class partition under the absorb variant -/

/-- Positive bulk: NOT extended-bridge, basepoint time `∈ {1, …, L/2-1}`. -/
def IsPositiveBulk {L : Nat} (q : Plaquette L) : Prop :=
  ¬ IsBridgePlaquette' q ∧
    ∃ k : Nat, 1 ≤ k ∧ k < L / 2 ∧ q.base.time = (k : ZMod L)

noncomputable instance {L : Nat} (q : Plaquette L) [NeZero L] :
    Decidable (IsPositiveBulk q) := Classical.propDecidable _

/-- Negative bulk: NOT extended-bridge, basepoint time `∈ {L/2+1, …, L-1}`. -/
def IsNegativeBulk {L : Nat} (q : Plaquette L) : Prop :=
  ¬ IsBridgePlaquette' q ∧
    ∃ k : Nat, L / 2 + 1 ≤ k ∧ k < L ∧ q.base.time = (k : ZMod L)

noncomputable instance {L : Nat} (q : Plaquette L) [NeZero L] :
    Decidable (IsNegativeBulk q) := Classical.propDecidable _

/-! ### Test 1: Extended bridge covers all `time = 0` plaquettes -/

/-- Any plaquette whose basepoint sits on `time = 0` is extended-bridge. -/
theorem zeroTime_isBridgePlaquette' {L : Nat} (q : Plaquette L)
    (h : q.base.time = 0) : IsBridgePlaquette' q :=
  Or.inr h

/-! ### Test 2: The three classes are pairwise disjoint -/

theorem bridge_disjoint_positive {L : Nat} (q : Plaquette L)
    (hB : IsBridgePlaquette' q) (hP : IsPositiveBulk q) : False :=
  hP.1 hB

theorem bridge_disjoint_negative {L : Nat} (q : Plaquette L)
    (hB : IsBridgePlaquette' q) (hN : IsNegativeBulk q) : False :=
  hN.1 hB

/-- Positive and negative bulk are disjoint because their `time = k` ranges
are disjoint as `Nat` (modulo `L ≥ 2` so that `k < L/2 < L/2+1 ≤ L`). -/
theorem positive_disjoint_negative {L : Nat} [NeZero L] (hL : 2 ≤ L)
    (q : Plaquette L) (hP : IsPositiveBulk q) (hN : IsNegativeBulk q) : False := by
  obtain ⟨_, kP, _, hkPlt, hkPeq⟩ := hP
  obtain ⟨_, kN, hkNge, hkNlt, hkNeq⟩ := hN
  -- ZMod L equality of two Nat embeddings with both < L means kP = kN
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hkPlt' : kP < L := lt_of_lt_of_le hkPlt (Nat.div_le_self L 2)
  -- Now kP < L/2 ≤ L/2 + 1 ≤ kN, so kP < kN, contradicting kP = kN.
  have hkPlt_kN : kP < kN := lt_of_lt_of_le hkPlt (le_trans (Nat.le_succ _) hkNge)
  have hkP_ne_kN : kP ≠ kN := Nat.ne_of_lt hkPlt_kN
  -- Convert hkPeq.symm.trans hkNeq to (kP : ZMod L) = (kN : ZMod L), then
  -- transfer to Nat equality.
  have h_zmod : (kP : ZMod L) = (kN : ZMod L) := hkPeq.symm.trans hkNeq
  apply hkP_ne_kN
  have hModEq : Nat.ModEq L kP kN :=
    (ZMod.natCast_eq_natCast_iff kP kN L).mp h_zmod
  -- `Nat.ModEq L kP kN` unfolds to `kP % L = kN % L`
  have hmod : kP % L = kN % L := hModEq
  rw [Nat.mod_eq_of_lt hkPlt', Nat.mod_eq_of_lt hkNlt] at hmod
  exact hmod

/-! ### Test 3: Coverage — every plaquette falls in one of the three classes
(for `L ≥ 2`) -/

/-- For `L ≥ 2`, every plaquette is either extended-bridge, positive bulk, or
negative bulk.  This is the partition-completeness theorem for the absorb
variant. -/
theorem absorb_partition_covers {L : Nat} [NeZero L] (hL : 2 ≤ L)
    (q : Plaquette L) :
    IsBridgePlaquette' q ∨ IsPositiveBulk q ∨ IsNegativeBulk q := by
  by_cases hB : IsBridgePlaquette' q
  · exact Or.inl hB
  · -- Not bridge, so q.base.time ≠ 0
    have hne : q.base.time ≠ 0 := fun h => hB (Or.inr h)
    -- Find k = (q.base.time).val ∈ {1, …, L-1}
    set k : Nat := (q.base.time).val with hk_def
    have hk_lt : k < L := (q.base.time).val_lt
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      apply hne
      have : q.base.time = ((k : Nat) : ZMod L) := by
        rw [hk_def, ZMod.natCast_val]; simp
      rw [this, hk0]; simp
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne0
    have hk_cast : q.base.time = (k : ZMod L) := by
      rw [hk_def, ZMod.natCast_val]; simp
    by_cases hk_half : k < L / 2
    · -- Positive bulk
      right; left
      exact ⟨hB, k, hk_pos, hk_half, hk_cast⟩
    · -- k ≥ L/2; also need k ≠ L/2 case (which would mean the upper bridge)
      push_neg at hk_half
      -- For the absorb variant we treat k = L/2 as part of bridge too?
      -- For now, allow k ≥ L/2+1 → negative bulk; k = L/2 is a gap.
      by_cases hk_strict : L / 2 + 1 ≤ k
      · right; right
        exact ⟨hB, k, hk_strict, hk_lt, hk_cast⟩
      · -- k = L/2 exactly — this is the UPPER bridge case, not yet covered!
        -- Gap discovered: the absorb variant only handles the lower
        -- reflection plane (time = 0).  For finite periodic L, there's a
        -- second reflection plane at time = L/2.
        push_neg at hk_strict
        have hk_eq : k = L / 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp hk_strict) hk_half
        -- This case is unreachable without further extension of the bridge
        -- definition to also cover time = L/2.
        -- We surface this as `sorry` to make the gap explicit in the probe.
        exact absurd hk_eq (by sorry)

end WilsonRPProbe.BridgePlaquetteAbsorb

/-! ## Probe-4b closure addendum: re-run against the source API

Section above demonstrates the *historical gap* in the absorb-only variant
(the L158-ish `sorry` at `k = L/2`).  The WILSONRP-0001 source module
`src/YangMills/WilsonBridgeSet.lean` resolves this by defining the bridge
times symmetrically (`t = -t`) rather than only at `t = 0`.

The section below re-runs the coverage test against the source API to
demonstrate the gap is closed.  It works for both even and odd `L` because
`WilsonBridgeSet.time_classification_covers` already discharges the
exhaustive three-class partition uniformly.

This section has **no sorries**.  The historical `sorry` above is kept on
purpose as a documented witness to the gap motivating WILSONRP-0001.
-/

namespace WilsonRPProbe.BridgePlaquetteAbsorb.Closure

open FiniteTorusReflection FiniteLatticeLinks

/-- Plaquette-level wrapper: a plaquette is "on the bridge" if its base
sits on a reflection-fixed time slice.  This is consumed via the source
predicate `IsBridgeTime` from `WilsonBridgeSet`. -/
def IsBridgePlaquetteSrc {L : Nat} (q : Plaquette L) : Prop :=
  IsBridgeTime q.base.time

/-- Positive-bulk plaquette via the source partition. -/
def IsPositiveBulkSrc {L : Nat} (q : Plaquette L) : Prop :=
  IsPositiveBulkTime q.base.time

/-- Negative-bulk plaquette via the source partition. -/
def IsNegativeBulkSrc {L : Nat} (q : Plaquette L) : Prop :=
  IsNegativeBulkTime q.base.time

/-- **Closure of A3**: the source-defined three-class partition covers every
plaquette for **all** `L`, including even `L` where both reflection planes
are active.  No sorries. -/
theorem source_partition_covers {L : Nat} [NeZero L] (q : Plaquette L) :
    IsBridgePlaquetteSrc q ∨ IsPositiveBulkSrc q ∨ IsNegativeBulkSrc q := by
  unfold IsBridgePlaquetteSrc IsPositiveBulkSrc IsNegativeBulkSrc
  exact time_classification_covers q.base.time

end WilsonRPProbe.BridgePlaquetteAbsorb.Closure
