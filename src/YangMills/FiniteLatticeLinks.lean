import PositiveTimeRegion
import LGTBridge
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace FiniteLatticeLinks

noncomputable section

open FiniteTorusReflection
open scoped BigOperators

/-!
# Finite Lattice Links

Search tags: `YM-FINITE-LINKS`, `YM-WILSON-PLAQUETTE`,
`YM-PRODUCT-HAAR-OBLIGATION`, `YM-RP-RECEIVER`.

This module introduces the finite-lattice Wilson-action geometry that will feed
the reflection-positivity receiver from `PositiveTimeRegion`.  It does not prove
Wilson-action reflection positivity and it does not construct Haar product
measure.  Those remain load-bearing theorem obligations.

The layer here is intentionally finite and periodic:

* sites are `FiniteTorus4 L = (ZMod L)^4`;
* oriented links are a site plus one of four coordinate directions;
* an SU(3) link field assigns a concrete `SU3` matrix to each oriented link;
* plaquette holonomy is the ordered product around a coordinate square;
* Wilson action is recorded as a finite sum of real plaquette trace terms.
-/

/-- Coordinate directions on the four-dimensional lattice. -/
inductive LatticeDirection where
  | time
  | x1
  | x2
  | x3
deriving DecidableEq, Repr, Fintype

/-- Shift one lattice site forward by one unit in the chosen periodic direction. -/
def shift {L : Nat} (p : FiniteTorus4 L) : LatticeDirection -> FiniteTorus4 L
  | .time => { p with time := p.time + 1 }
  | .x1 => { p with x1 := p.x1 + 1 }
  | .x2 => { p with x2 := p.x2 + 1 }
  | .x3 => { p with x3 := p.x3 + 1 }

/-- Shift one lattice site backward by one unit in the chosen periodic direction. -/
def backshift {L : Nat} (p : FiniteTorus4 L) : LatticeDirection -> FiniteTorus4 L
  | .time => { p with time := p.time - 1 }
  | .x1 => { p with x1 := p.x1 - 1 }
  | .x2 => { p with x2 := p.x2 - 1 }
  | .x3 => { p with x3 := p.x3 - 1 }

@[simp] theorem shift_time_time {L : Nat} (p : FiniteTorus4 L) :
    (shift p .time).time = p.time + 1 :=
  rfl

@[simp] theorem shift_x1_x1 {L : Nat} (p : FiniteTorus4 L) :
    (shift p .x1).x1 = p.x1 + 1 :=
  rfl

@[simp] theorem shift_x2_x2 {L : Nat} (p : FiniteTorus4 L) :
    (shift p .x2).x2 = p.x2 + 1 :=
  rfl

@[simp] theorem shift_x3_x3 {L : Nat} (p : FiniteTorus4 L) :
    (shift p .x3).x3 = p.x3 + 1 :=
  rfl

/-- A directed nearest-neighbor link on the finite periodic lattice. -/
structure LatticeLink (L : Nat) where
  source : FiniteTorus4 L
  direction : LatticeDirection
deriving DecidableEq

/-- Target endpoint of a directed link. -/
def LatticeLink.target {L : Nat} (e : LatticeLink L) : FiniteTorus4 L :=
  shift e.source e.direction

/-- Support-level time reflection of a directed link.  Exact orientation
reversal for time-like links is left to the Wilson-RP theorem layer. -/
def LatticeLink.reflected {L : Nat} (e : LatticeLink L) : LatticeLink L where
  source := euclideanTimeReflection e.source
  direction := e.direction

/-- SU(3)-valued link field on the finite lattice. -/
abbrev LinkField (L : Nat) := LatticeLink L -> SU3

/-- The link variable based at site `p` in direction `mu`. -/
def linkAt {L : Nat} (U : LinkField L)
    (p : FiniteTorus4 L) (mu : LatticeDirection) : SU3 :=
  U { source := p, direction := mu }

/-- A coordinate plaquette, named by basepoint and two directions. -/
structure Plaquette (L : Nat) where
  base : FiniteTorus4 L
  mu : LatticeDirection
  nu : LatticeDirection
deriving DecidableEq

/-- Ordered SU(3) holonomy around the coordinate plaquette at `p` in directions
`mu, nu`.  This is the lattice geometry input for the Wilson action. -/
def plaquetteHolonomy {L : Nat} (U : LinkField L)
    (p : FiniteTorus4 L) (mu nu : LatticeDirection) : SU3 :=
  linkAt U p mu *
    linkAt U (shift p mu) nu *
      (linkAt U (shift p nu) mu)⁻¹ *
        (linkAt U p nu)⁻¹

/-- Plaquette holonomy as a matrix trace in the fundamental SU(3) representation. -/
def plaquetteTrace {L : Nat} (U : LinkField L)
    (p : FiniteTorus4 L) (mu nu : LatticeDirection) : ℂ :=
  Matrix.trace ((plaquetteHolonomy U p mu nu : SU3) : Matrix (Fin 3) (Fin 3) ℂ)

/-- Real Wilson plaquette term.  Normalization conventions can be adjusted later;
the current layer only records the finite trace geometry. -/
def wilsonPlaquetteTerm {L : Nat} (β : ℝ) (U : LinkField L)
    (p : FiniteTorus4 L) (mu nu : LatticeDirection) : ℝ :=
  -β * (plaquetteTrace U p mu nu).re

/-- Finite Wilson action as a sum over a supplied finite site set and ordered
direction pairs.  We keep the site set explicit because `ZMod 0` is not a
finite cyclic group in this Lean API; later theorem layers can add `0 < L` and
choose the canonical full-site `Finset`. -/
def wilsonActionOn {L : Nat} (sites : Finset (FiniteTorus4 L))
    (β : ℝ) (U : LinkField L) : ℝ :=
  sites.sum fun p =>
    ∑ mu : LatticeDirection,
      ∑ nu : LatticeDirection,
        wilsonPlaquetteTerm β U p mu nu

/-- Product-measure input for SU(3) link variables.  This is data, not an axiom:
the Haar/product construction is the next hard measure-theory obligation. -/
structure LinkFieldMeasureData (L : Nat) where
  measureSpace : MeasureTheory.MeasureSpace (LinkField L)
  measure_comment : String :=
    "Future obligation: construct product Haar measure over finite SU3 link fields."

/-- Base SU(3) Haar-measure prerequisites.  This is not a construction of Haar
measure; it is the exact finite-volume input needed before the link-field
product measure can be produced by `MeasureTheory.MeasureSpace.pi`. -/
structure SU3HaarMeasureData where
  measureSpace : MeasureTheory.MeasureSpace SU3
  probability :
    letI : MeasureTheory.MeasureSpace SU3 := measureSpace
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure SU3)
  leftInvariant :
    letI : MeasureTheory.MeasureSpace SU3 := measureSpace
    MeasureTheory.Measure.IsMulLeftInvariant (MeasureTheory.volume : MeasureTheory.Measure SU3)
  rightInvariant :
    letI : MeasureTheory.MeasureSpace SU3 := measureSpace
    MeasureTheory.Measure.IsMulRightInvariant (MeasureTheory.volume : MeasureTheory.Measure SU3)

namespace SU3HaarMeasureData

/-- Once base SU(3) Haar data is supplied, mathlib's Pi construction gives the
product measure space over all finite-lattice link variables. -/
@[reducible] noncomputable def linkFieldMeasureSpace
  (base : SU3HaarMeasureData) (L : Nat) [Fintype (LatticeLink L)] :
    MeasureTheory.MeasureSpace (LinkField L) := by
  letI : MeasureTheory.MeasureSpace SU3 := base.measureSpace
  infer_instance

/-- Package the Pi-produced product measure in the existing finite-lattice
receiver data format. -/
noncomputable def toLinkFieldMeasureData
  (base : SU3HaarMeasureData) (L : Nat) [Fintype (LatticeLink L)] :
    LinkFieldMeasureData L where
  measureSpace := base.linkFieldMeasureSpace L
  measure_comment :=
    "Conditional construction: product measure over link fields from supplied SU3 Haar data via MeasureTheory.MeasureSpace.pi."

end SU3HaarMeasureData

/-- Conditional MEASURE-0001 progress: the product over link fields is available
as soon as the base SU(3) Haar measure data is supplied. -/
theorem linkFieldMeasureData_nonempty_of_su3Haar {L : Nat}
  [Fintype (LatticeLink L)] (base : SU3HaarMeasureData) :
    Nonempty (LinkFieldMeasureData L) :=
  ⟨base.toLinkFieldMeasureData L⟩

/-- Geometry package available before the Wilson reflection-positivity theorem. -/
structure FiniteWilsonGeometry (L : Nat) where
  sites : Finset (FiniteTorus4 L)
  β : ℝ
  linkField : LinkField L
  measureData : LinkFieldMeasureData L

/-- The packaged Wilson action of finite lattice geometry. -/
def FiniteWilsonGeometry.action {L : Nat} (G : FiniteWilsonGeometry L) : ℝ :=
  wilsonActionOn G.sites G.β G.linkField

/-- Receiver interface connecting finite Wilson plaquette geometry to the
positive-time support algebra.  It states which plaquette observables are on
the positive side of a chosen cut, but it does not assert reflection positivity
for the Wilson action. -/
structure WilsonActionReceiver
    (L : Nat) (H : Type) [Zero H] [Add H] [SMul ℝ H] where
  cut : PositiveTimeRegion.PositiveTimeCut L
  supportRules : PositiveTimeRegion.ObservableSupportRules L H
  plaquetteObservable : Plaquette L -> H
  positivePlaquette : Plaquette L -> Prop
  positivePlaquette_supported :
    ∀ P : Plaquette L, positivePlaquette P ->
      PositiveTimeRegion.PositiveTimeObservable cut supportRules
        (plaquetteObservable P)

/-- The receiver supplies exactly the positive-time support predicate consumed
by `PositiveTimeRegion`. -/
theorem WilsonActionReceiver.positivePlaquette_is_positive_time
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (R : WilsonActionReceiver L H) {P : Plaquette L}
    (hP : R.positivePlaquette P) :
    PositiveTimeRegion.PositiveTimeObservable R.cut R.supportRules
      (R.plaquetteObservable P) :=
  R.positivePlaquette_supported P hP

/-- The local LGT trace mirror is available for the SU(3) link values used here. -/
theorem linkField_trace_input_available {L : Nat} (U : LinkField L)
    (e : LatticeLink L) :
    LGTBridge.gaugeTraceMirror SU3 3 (U e) =
      Matrix.trace ((U e : SU3) : Matrix (Fin 3) (Fin 3) ℂ) :=
  LGTBridge.su3_gaugeTraceMirror_eq_matrix_trace (U e)

end

end FiniteLatticeLinks