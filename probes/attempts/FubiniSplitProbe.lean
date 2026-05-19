import FiniteLatticeLinks
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Logic.Equiv.Basic

/-!
# Probe 2: Fubini Bridge-Link Split

**Purpose**: Check that, on top of `LinkFieldMeasureData` (the product Haar
measure on `LinkField L`), Mathlib's `MeasurableEquiv.sumPiEquivProdPi`
machinery composes with `MeasurableEquiv.piCongrLeft` and a bridge/rest
partition `Equiv.sumCompl`, yielding
`LinkField L ≃ᵐ (BridgeIdx L → SU3) × (RestIdx L → SU3)`
whose pushforward is `μ_bridge ×ˢ μ_rest` by
`measurePreserving_sumPiEquivProdPi` and `measurePreserving_piCongrLeft`.

**Status**: probe — NOT part of `lake build`.  Run with:
```
lake env lean probes/attempts/FubiniSplitProbe.lean
```

**Outcome gate**: We need the *type signatures* to elaborate; proof bodies
that would only re-derive Mathlib boilerplate are left as `sorry`.  If the
shape elaborates, the OS factorization can be written without inventing new
measure-theoretic plumbing.

**Self-contained**: probes intentionally avoid importing each other; bridge
predicate and `Fintype` plumbing are duplicated from `BridgeLinkSetProbe`.
-/

namespace WilsonRPProbe.Fubini

open FiniteTorusReflection FiniteLatticeLinks MeasureTheory

/-- (Inlined from `BridgeLinkSetProbe`.) Bridge-link predicate. -/
def IsBridge {L : Nat} (e : LatticeLink L) : Prop :=
  e.source.time = 0 ∧ e.direction = .time

instance {L : Nat} (e : LatticeLink L) : Decidable (IsBridge e) := by
  unfold IsBridge; infer_instance

/-! ### `Fintype` plumbing duplicated from `BridgeLinkSetProbe` -/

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

instance instFintypeLatticeLink (L : Nat) [NeZero L] :
    Fintype (LatticeLink L) :=
  Fintype.ofEquiv (FiniteTorus4 L × LatticeDirection)
    { toFun := fun p => { source := p.1, direction := p.2 }
      invFun := fun e => (e.source, e.direction)
      left_inv := by intro p; rfl
      right_inv := by intro e; cases e; rfl }

/-! ### Bridge/Rest subtypes and Fintype -/

abbrev BridgeIdx (L : Nat) : Type := { e : LatticeLink L // IsBridge e }
abbrev RestIdx   (L : Nat) : Type := { e : LatticeLink L // ¬ IsBridge e }
abbrev BridgeField (L : Nat) : Type := BridgeIdx L → SU3
abbrev RestField   (L : Nat) : Type := RestIdx L → SU3

instance (L : Nat) [NeZero L] : Fintype (BridgeIdx L) := by
  unfold BridgeIdx; infer_instance
instance (L : Nat) [NeZero L] : Fintype (RestIdx L) := by
  unfold RestIdx; infer_instance

/-! ### Type-level index split -/

/-- Type-level equivalence: `BridgeIdx L ⊕ RestIdx L ≃ LatticeLink L`.
Built from `Equiv.sumCompl` on the decidable predicate `IsBridge`. -/
noncomputable def latticeLinkSumEquiv (L : Nat) :
    BridgeIdx L ⊕ RestIdx L ≃ LatticeLink L :=
  Equiv.sumCompl IsBridge

/-! ### Measurable-space level: the three equivalences compose -/

section MeasurableLevel
variable (L : Nat) [NeZero L] [MeasurableSpace SU3]

/-- Constant-fiber Mathlib equivalence:
`(BridgeIdx L ⊕ RestIdx L → SU3) ≃ᵐ BridgeField L × RestField L`. -/
noncomputable def sumPiEquiv :
    (BridgeIdx L ⊕ RestIdx L → SU3) ≃ᵐ BridgeField L × RestField L :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ => SU3)

/-- Index reshape:
`(BridgeIdx L ⊕ RestIdx L → SU3) ≃ᵐ (LatticeLink L → SU3)`
via `MeasurableEquiv.piCongrLeft`. -/
noncomputable def piReshapeEquiv :
    (BridgeIdx L ⊕ RestIdx L → SU3) ≃ᵐ (LatticeLink L → SU3) :=
  MeasurableEquiv.piCongrLeft (fun _ : LatticeLink L => SU3) (latticeLinkSumEquiv L)

/-- Full Fubini-shape isomorphism `LinkField L ≃ᵐ BridgeField L × RestField L`. -/
noncomputable def linkFieldSplitEquiv :
    (LinkField L) ≃ᵐ BridgeField L × RestField L :=
  (piReshapeEquiv L).symm.trans (sumPiEquiv L)

end MeasurableLevel

/-! ### Probe-target shape: pushforward and Fubini iterated integral -/

section PushforwardShape

variable (base : SU3HaarMeasureData) (L : Nat) [NeZero L]

/-- The bridge-side product Haar measure. -/
noncomputable def bridgeMeasure :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    Measure (BridgeField L) :=
  letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
  letI : MeasureSpace SU3 := base.measureSpace
  Measure.pi (fun _ : BridgeIdx L => (base.measureSpace.volume : Measure SU3))

/-- The rest-side product Haar measure. -/
noncomputable def restMeasure :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    Measure (RestField L) :=
  letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
  letI : MeasureSpace SU3 := base.measureSpace
  Measure.pi (fun _ : RestIdx L => (base.measureSpace.volume : Measure SU3))

/-- **Probe target (pushforward)**: pushing `MeasureSpace.volume` on
`LinkField L` through `linkFieldSplitEquiv` yields the product
`bridgeMeasure ×ˢ restMeasure`.  Proof body sorried — the probe only checks
the **type shape** elaborates. -/
private theorem linkFieldMeasure_pushforward_split_shape :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    letI : MeasureSpace SU3 := base.measureSpace
    letI := base.linkFieldMeasureSpace L
    Measure.map (linkFieldSplitEquiv L) (MeasureSpace.volume : Measure (LinkField L))
      = (bridgeMeasure base L).prod (restMeasure base L) := by
  sorry

/-- **Probe target (integral)**: for any measurable `f : LinkField L → ℝ`,
its integral factors as a Fubini iterated integral over bridge × rest.
Proof body sorried — the probe only checks the type shape. -/
private theorem integral_linkField_split_shape
    (f : LinkField L → ℝ)
    (_hf : letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
           letI := base.linkFieldMeasureSpace L
           Measurable f) :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    letI : MeasureSpace SU3 := base.measureSpace
    letI := base.linkFieldMeasureSpace L
    ∫ U, f U =
      ∫ Ub, ∫ Ur, f ((linkFieldSplitEquiv L).symm (Ub, Ur))
        ∂(restMeasure base L) ∂(bridgeMeasure base L) := by
  sorry

end PushforwardShape

end WilsonRPProbe.Fubini
