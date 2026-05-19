import FiniteLatticeLinks

/-!
# Probe 1: Bridge-Link Set as a `Finset`

**Purpose**: Define the OS bridge-link set (temporal links from the reflection
plane into the positive half) as a `Finset (LatticeLink L)`, prove it is
nonempty for `0 < L`, and prove it is disjoint from the "strictly positive
time" links.

**Status**: probe — NOT part of `lake build`. Run with:
```
lake env lean probes/attempts/BridgeLinkSetProbe.lean
```

**Outcome gate**: Route A's Fubini split needs to refer to the bridge-link set
as a concrete `Finset` so we can equip it with a `Fintype` instance and feed
`MeasurableEquiv.sumPiEquivProdPi`.  If this probe fails, the Fubini split
will not type-check downstream.

**Convention** (locked in `probes/MANIFEST.md` decision 3):
  bridgeLinks L := links `e` with `e.source.time = 0 ∧ e.direction = .time`.

Rationale: simplest definition that gives a well-defined nonempty set for all
`0 < L`.  This is the "lower" reflection-plane bridge; the upper bridge at
`time = L/2` can be added in a follow-up probe once parity of `L` is fixed.
-/

namespace WilsonRPProbe.Bridge

open FiniteTorusReflection FiniteLatticeLinks

/-- A `LatticeLink` is in the bridge set if its source sits on the reflection
plane (`time = 0`) and its direction is temporal. -/
def IsBridge {L : Nat} (e : LatticeLink L) : Prop :=
  e.source.time = 0 ∧ e.direction = .time

instance {L : Nat} (e : LatticeLink L) : Decidable (IsBridge e) := by
  unfold IsBridge; infer_instance

/-- `Fintype (FiniteTorus4 L)` instance derived from `ZMod` (needs `0 < L`). -/
instance instFintypeFiniteTorus4 (L : Nat) [NeZero L] :
    Fintype (FiniteTorus4 L) := by
  exact Fintype.ofEquiv ((ZMod L) × (ZMod L) × (ZMod L) × (ZMod L))
    { toFun := fun p => { time := p.1, x1 := p.2.1, x2 := p.2.2.1, x3 := p.2.2.2 }
      invFun := fun q => (q.time, q.x1, q.x2, q.x3)
      left_inv := by intro p; rfl
      right_inv := by intro q; cases q; rfl }

/-- `Fintype LatticeDirection` (4-element enum). -/
instance instFintypeLatticeDirection : Fintype LatticeDirection where
  elems := {LatticeDirection.time, LatticeDirection.x1, LatticeDirection.x2, LatticeDirection.x3}
  complete := by intro d; cases d <;> decide

/-- `Fintype (LatticeLink L)`. -/
instance instFintypeLatticeLink (L : Nat) [NeZero L] :
    Fintype (LatticeLink L) :=
  Fintype.ofEquiv (FiniteTorus4 L × LatticeDirection)
    { toFun := fun p => { source := p.1, direction := p.2 }
      invFun := fun e => (e.source, e.direction)
      left_inv := by intro p; rfl
      right_inv := by intro e; cases e; rfl }

/-- Decidable equality on `LatticeLink L`. -/
example (L : Nat) : DecidableEq (LatticeLink L) := inferInstance

/-- The bridge-link finset: temporal links sourced at `time = 0`. -/
noncomputable def bridgeLinks (L : Nat) [NeZero L] : Finset (LatticeLink L) :=
  (Finset.univ : Finset (LatticeLink L)).filter IsBridge

/-- The canonical bridge witness: the temporal link sourced at the all-zero
site. -/
def bridgeWitness (L : Nat) : LatticeLink L :=
  { source := { time := 0, x1 := 0, x2 := 0, x3 := 0 }
    direction := .time }

theorem bridgeWitness_isBridge (L : Nat) : IsBridge (bridgeWitness L) := by
  refine ⟨?_, rfl⟩
  rfl

/-- The bridge-link set is nonempty for every `0 < L`. -/
theorem bridgeLinks_nonempty (L : Nat) [NeZero L] :
    (bridgeLinks L).Nonempty := by
  refine ⟨bridgeWitness L, ?_⟩
  simp [bridgeLinks, bridgeWitness_isBridge]

/-- The "strictly positive time" predicate on a link: source has nonzero time. -/
def IsStrictlyPositive {L : Nat} (e : LatticeLink L) : Prop :=
  e.source.time ≠ 0

instance {L : Nat} (e : LatticeLink L) : Decidable (IsStrictlyPositive e) := by
  unfold IsStrictlyPositive; infer_instance

/-- Strictly-positive-time links as a `Finset`. -/
noncomputable def positiveLinks (L : Nat) [NeZero L] : Finset (LatticeLink L) :=
  (Finset.univ : Finset (LatticeLink L)).filter IsStrictlyPositive

/-- Bridge links and strictly-positive-time links are disjoint:
`IsBridge` forces `source.time = 0` and `IsStrictlyPositive` forbids it. -/
theorem bridgeLinks_disjoint_positiveLinks (L : Nat) [NeZero L] :
    Disjoint (bridgeLinks L) (positiveLinks L) := by
  rw [Finset.disjoint_left]
  intro e he hpos
  simp [bridgeLinks, IsBridge] at he
  simp [positiveLinks, IsStrictlyPositive] at hpos
  exact hpos he.1

/-- Bridge-link cardinality lower bound (sanity check: at least one). -/
theorem bridgeLinks_card_pos (L : Nat) [NeZero L] :
    0 < (bridgeLinks L).card :=
  (bridgeLinks_nonempty L).card_pos

end WilsonRPProbe.Bridge
