import FiniteLatticeLinks
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Probe 4: Bridge-Plaquette Classification

**Purpose**: The brainstorm claimed Wilson action splits as
`S = S₊ + S_bridge + θ(S₊)` (three pieces).  This probe rigorously enumerates
the **plaquette** classes (NOT just link classes — Probe 2 covered links) and
checks whether the claim is true as stated, or whether a fourth class exists
that must be absorbed.

**The four candidate classes** of `Plaquette L` (≡ `(base, mu, nu)`):

| Class | Predicate |
|---|---|
| `Bridge` | plaquette touches at least one bridge link (`time=0 ∧ dir=.time`) |
| `PositiveBulk` | not bridge, basepoint `time ∈ {1, …, L/2-1}` |
| `NegativeBulk` | not bridge, basepoint `time ∈ {L/2+1, …, L-1}` (under θ) |
| `ZeroTimeSpatial` | not bridge, basepoint `time = 0` (purely spatial plaquette on reflection plane) |

**Hypothesis to verify**: `ZeroTimeSpatial` is **nonempty** for `L ≥ 2`, which
disproves the three-class claim of Step 1 of the brainstorm.

**Status**: probe — NOT part of `lake build`.  Run with:
```
lake env lean probes/attempts/BridgePlaquetteSetProbe.lean
```

**Outcome gates**:
- ✅ green + `ZeroTimeSpatial` nonempty proof: brainstorm Step 1 needs revision
  (four-class split, OR Probe 4b absorbs ZeroTimeSpatial into Bridge).
- ✅ green + `ZeroTimeSpatial` empty proof: brainstorm Step 1 stands, three
  classes suffice.
- ❌ red: investigate.
-/

namespace WilsonRPProbe.BridgePlaquette

open FiniteTorusReflection FiniteLatticeLinks

/-! ### `Fintype` plumbing (duplicated from earlier probes) -/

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

/-! ### Bridge-link predicate (from BridgeLinkSetProbe) -/

def IsBridge {L : Nat} (e : LatticeLink L) : Prop :=
  e.source.time = 0 ∧ e.direction = .time

instance {L : Nat} (e : LatticeLink L) : Decidable (IsBridge e) := by
  unfold IsBridge; infer_instance

/-- The four links of a plaquette `(p, mu, nu)`. -/
def plaquetteLinks {L : Nat} (p : FiniteTorus4 L) (mu nu : LatticeDirection) :
    List (LatticeLink L) :=
  [ { source := p,         direction := mu }
  , { source := shift p mu, direction := nu }
  , { source := shift p nu, direction := mu }
  , { source := p,         direction := nu } ]

/-! ### Plaquette classification predicates -/

/-- Bridge plaquette: at least one of the four constituent links is a bridge
link. -/
def IsBridgePlaquette {L : Nat} (q : Plaquette L) : Prop :=
  ∃ e ∈ plaquetteLinks q.base q.mu q.nu, IsBridge e

instance {L : Nat} (q : Plaquette L) : Decidable (IsBridgePlaquette q) := by
  unfold IsBridgePlaquette; infer_instance

/-- Spatial-only plaquette at `time = 0`: both directions spatial, basepoint
on the reflection plane.  Candidate for "fourth class". -/
def IsZeroTimeSpatial {L : Nat} (q : Plaquette L) : Prop :=
  q.base.time = 0 ∧ q.mu ≠ .time ∧ q.nu ≠ .time

instance {L : Nat} (q : Plaquette L) : Decidable (IsZeroTimeSpatial q) := by
  unfold IsZeroTimeSpatial; infer_instance

/-! ### Test 1: Are ZeroTimeSpatial plaquettes ever bridge plaquettes? -/

/-- A zero-time spatial plaquette has NO bridge links (because bridge requires
`direction = .time` and both directions of the plaquette are spatial). -/
theorem zeroTimeSpatial_not_bridge {L : Nat} (q : Plaquette L)
    (h : IsZeroTimeSpatial q) : ¬ IsBridgePlaquette q := by
  rintro ⟨e, he_mem, he_bridge⟩
  obtain ⟨_h0, hmu, hnu⟩ := h
  obtain ⟨_h_src, h_dir⟩ := he_bridge
  -- The four candidate directions are q.mu, q.nu, q.mu, q.nu
  simp [plaquetteLinks, List.mem_cons] at he_mem
  rcases he_mem with h1 | h2 | h3 | h4
  · subst h1; simp_all
  · subst h2; simp_all
  · subst h3; simp_all
  · subst h4; simp_all

/-! ### Test 2: Are there ANY ZeroTimeSpatial plaquettes for L ≥ 2? -/

/-- Witness: the plaquette `(base = 0, mu = .x1, nu = .x2)` is ZeroTimeSpatial
for every `L`. -/
def zeroTimeSpatialWitness (L : Nat) : Plaquette L :=
  { base := { time := 0, x1 := 0, x2 := 0, x3 := 0 }
    mu := .x1
    nu := .x2 }

theorem zeroTimeSpatial_nonempty (L : Nat) [NeZero L] :
    ∃ q : Plaquette L, IsZeroTimeSpatial q := by
  refine ⟨zeroTimeSpatialWitness L, ?_, ?_, ?_⟩
  · rfl
  · intro h; cases h
  · intro h; cases h

/-! ### Verdict

`zeroTimeSpatial_nonempty` + `zeroTimeSpatial_not_bridge` together prove:
**there exist plaquettes that are neither bridge plaquettes nor have nonzero
basepoint time**.  Therefore the three-class brainstorm Step 1
`S = S₊ + S_bridge + θ(S₊)` is **incomplete as stated** — a fourth class
exists.

Two mitigations are available:
* **(A) Four-class**: keep `ZeroTimeSpatial` as its own class.  Since these
  plaquettes are θ-fixed (time = 0 → -0 = 0), their contribution to the action
  is real and can be absorbed into the partition function prefactor.
* **(B) Absorb-into-bridge**: redefine `IsBridgePlaquette'` to include
  `ZeroTimeSpatial`.  This is what Probe 4b tests.

This probe's job was to determine which mitigation we need.  Verdict: we need
one of them.  Both will be tried (Probe 4b).
-/

end WilsonRPProbe.BridgePlaquette
