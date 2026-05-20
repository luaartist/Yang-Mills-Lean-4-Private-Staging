import TorusChart4D
import Z3TernaryInvariant

open Z3Ternary
open MassGapB4DVortex

noncomputable section

namespace TorusBranchInvariant

/-!
# Torus Branch Invariant (Option 1)

This file sketches the first branch convention:

* horizontal pair = `±2` via `left/right`
* vertical pair = `±1` via `up/down`
* center = `0`

The point is not to finish the SU(3) diagonal proof here. The point is to make
the torus branch symmetries explicit and feed them into the existing `foldQ`
and `sTop` machinery.
-/

/-- Five branch classes: two horizontal, two vertical, and one center. -/
inductive Branch5
  | left
  | up
  | center
  | down
  | right
  deriving DecidableEq, Repr

/-- Option 1 signed branch code: horizontal pair is `±2`, vertical pair is `±1`. -/
def branchSigned : Branch5 → ℤ
  | .left => -2
  | .up => -1
  | .center => 0
  | .down => 1
  | .right => 2

/-- Encode the signed branch class into the `Fin 5` input used by `foldQ`. -/
def branchCode : Branch5 → Fin 5
  | .left => 0
  | .up => 1
  | .center => 2
  | .down => 3
  | .right => 4

/-- Collapse the five branch classes into the ternary `Z₃` center classes. -/
def branchToZ3 : Branch5 → Fin 3 :=
  fun b => Z3Ternary.foldQ (branchCode b)

/-- Imaginary-number encoding of the branch directions. -/
def branchPhase : Branch5 → ℂ
  | .left => 1
  | .up => Complex.I
  | .center => 0
  | .down => -Complex.I
  | .right => -1

/-- Return to a real observable using squared complex norm. -/
def branchMass : Branch5 → ℝ :=
  fun b => Complex.normSq (branchPhase b)

/-- Vertical branch involution `φ ↦ -φ`. -/
def verticalBranch (a : TorusAngle) : TorusAngle :=
  fun
  | 0 => a 0
  | 1 => -a 1

/-- Horizontal branch involution `θ ↦ θ + π`. -/
def horizontalBranch (a : TorusAngle) : TorusAngle :=
  fun
  | 0 => a 0 + Real.pi
  | 1 => a 1

/-- Vertical branch flip on the discrete branch labels. -/
def flipVertical : Branch5 → Branch5
  | .up => .down
  | .down => .up
  | b => b

/-- Horizontal branch flip on the discrete branch labels. -/
def flipHorizontal : Branch5 → Branch5
  | .left => .right
  | .right => .left
  | b => b

theorem horizontal_pair_cancels :
    branchPhase Branch5.left + branchPhase Branch5.right = 0 := by
  simp [branchPhase]

theorem vertical_pair_cancels :
    branchPhase Branch5.up + branchPhase Branch5.down = 0 := by
  simp [branchPhase]

theorem branchMass_left : branchMass Branch5.left = 1 := by
  simp [branchMass, branchPhase, Complex.normSq]

theorem branchMass_up : branchMass Branch5.up = 1 := by
  simp [branchMass, branchPhase, Complex.normSq]

theorem branchMass_center : branchMass Branch5.center = 0 := by
  simp [branchMass, branchPhase, Complex.normSq]

theorem branchToZ3_flipVertical (b : Branch5) :
    branchToZ3 (flipVertical b) = branchToZ3 b := by
  cases b <;> decide

theorem branchToZ3_flipHorizontal (b : Branch5) :
    branchToZ3 (flipHorizontal b) = branchToZ3 b := by
  cases b <;> decide

theorem fold_collapses_horizontal_pair :
    branchToZ3 Branch5.left = branchToZ3 Branch5.right := by
  decide

theorem fold_collapses_vertical_pair :
    branchToZ3 Branch5.up = branchToZ3 Branch5.down := by
  decide

theorem fold_separates_horizontal_from_vertical :
    branchToZ3 Branch5.left ≠ branchToZ3 Branch5.up := by
  decide

theorem fold_separates_center :
    branchToZ3 Branch5.center ≠ branchToZ3 Branch5.left ∧
      branchToZ3 Branch5.center ≠ branchToZ3 Branch5.up := by
  decide

theorem standardTorusChart_vertical_x
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius (verticalBranch a) 0 =
      standardTorusChart majorRadius minorRadius a 0 := by
  simp [standardTorusChart, verticalBranch, Real.cos_neg]

theorem standardTorusChart_vertical_y
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius (verticalBranch a) 1 =
      standardTorusChart majorRadius minorRadius a 1 := by
  simp [standardTorusChart, verticalBranch, Real.cos_neg]

theorem standardTorusChart_vertical_z
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius (verticalBranch a) 2 =
      -standardTorusChart majorRadius minorRadius a 2 := by
  simp [standardTorusChart, verticalBranch, Real.sin_neg]

theorem standardTorusChart_horizontal_x
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius (horizontalBranch a) 0 =
      -standardTorusChart majorRadius minorRadius a 0 := by
  simp [standardTorusChart, horizontalBranch, Real.cos_add]

theorem standardTorusChart_horizontal_y
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius (horizontalBranch a) 1 =
      -standardTorusChart majorRadius minorRadius a 1 := by
  simp [standardTorusChart, horizontalBranch, Real.sin_add]

theorem standardTorusChart_horizontal_z
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius (horizontalBranch a) 2 =
      standardTorusChart majorRadius minorRadius a 2 := by
  simp [standardTorusChart, horizontalBranch]

/-- Average over the vertical branch orbit `φ ↦ -φ`. -/
def verticalOrbitAverage (majorRadius minorRadius : ℝ) (a : TorusAngle) : FourPoint :=
  fun i =>
    (standardTorusChart majorRadius minorRadius a i +
      standardTorusChart majorRadius minorRadius (verticalBranch a) i) / 2

/-- Average over the horizontal branch orbit `θ ↦ θ + π`. -/
def horizontalOrbitAverage (majorRadius minorRadius : ℝ) (a : TorusAngle) : FourPoint :=
  fun i =>
    (standardTorusChart majorRadius minorRadius a i +
      standardTorusChart majorRadius minorRadius (horizontalBranch a) i) / 2

/-- A point lies in the base plane when its `z` and fourth coordinates vanish. -/
def onBasePlane (p : FourPoint) : Prop :=
  p 2 = 0 ∧ p 3 = 0

/-- A point lies on the central axis when its `x` and `y` coordinates vanish. -/
def onCentralAxis (p : FourPoint) : Prop :=
  p 0 = 0 ∧ p 1 = 0

theorem verticalOrbitAverage_x
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalOrbitAverage majorRadius minorRadius a 0 =
      standardTorusChart majorRadius minorRadius a 0 := by
  unfold verticalOrbitAverage
  rw [standardTorusChart_vertical_x]
  ring

theorem verticalOrbitAverage_y
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalOrbitAverage majorRadius minorRadius a 1 =
      standardTorusChart majorRadius minorRadius a 1 := by
  unfold verticalOrbitAverage
  rw [standardTorusChart_vertical_y]
  ring

theorem verticalOrbitAverage_z
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalOrbitAverage majorRadius minorRadius a 2 = 0 := by
  unfold verticalOrbitAverage
  rw [standardTorusChart_vertical_z]
  ring

theorem verticalOrbitAverage_w
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalOrbitAverage majorRadius minorRadius a 3 = 0 := by
  simp [verticalOrbitAverage, standardTorusChart]

theorem horizontalOrbitAverage_x
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalOrbitAverage majorRadius minorRadius a 0 = 0 := by
  unfold horizontalOrbitAverage
  rw [standardTorusChart_horizontal_x]
  ring

theorem horizontalOrbitAverage_y
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalOrbitAverage majorRadius minorRadius a 1 = 0 := by
  unfold horizontalOrbitAverage
  rw [standardTorusChart_horizontal_y]
  ring

theorem horizontalOrbitAverage_z
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalOrbitAverage majorRadius minorRadius a 2 =
      standardTorusChart majorRadius minorRadius a 2 := by
  unfold horizontalOrbitAverage
  rw [standardTorusChart_horizontal_z]
  ring

theorem horizontalOrbitAverage_w
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalOrbitAverage majorRadius minorRadius a 3 = 0 := by
  simp [horizontalOrbitAverage, standardTorusChart]

theorem verticalOrbitAverage_onBasePlane
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    onBasePlane (verticalOrbitAverage majorRadius minorRadius a) := by
  constructor
  · exact verticalOrbitAverage_z majorRadius minorRadius a
  · exact verticalOrbitAverage_w majorRadius minorRadius a

theorem horizontalOrbitAverage_onCentralAxis
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    onCentralAxis (horizontalOrbitAverage majorRadius minorRadius a) := by
  constructor
  · exact horizontalOrbitAverage_x majorRadius minorRadius a
  · exact horizontalOrbitAverage_y majorRadius minorRadius a

/-- Residual after removing the vertical branch average. -/
def verticalResidual (majorRadius minorRadius : ℝ) (a : TorusAngle) : FourPoint :=
  fun i => standardTorusChart majorRadius minorRadius a i -
    verticalOrbitAverage majorRadius minorRadius a i

/-- Residual after removing the horizontal branch average. -/
def horizontalResidual (majorRadius minorRadius : ℝ) (a : TorusAngle) : FourPoint :=
  fun i => standardTorusChart majorRadius minorRadius a i -
    horizontalOrbitAverage majorRadius minorRadius a i

theorem standardTorusChart_eq_verticalOrbitAverage_add_verticalResidual
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius a =
      verticalOrbitAverage majorRadius minorRadius a +
        verticalResidual majorRadius minorRadius a := by
  funext i
  fin_cases i <;>
    simp [verticalResidual, verticalOrbitAverage, standardTorusChart, verticalBranch,
      sub_eq_add_neg]

theorem standardTorusChart_eq_horizontalOrbitAverage_add_horizontalResidual
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    standardTorusChart majorRadius minorRadius a =
      horizontalOrbitAverage majorRadius minorRadius a +
        horizontalResidual majorRadius minorRadius a := by
  funext i
  fin_cases i <;>
    simp [horizontalResidual, horizontalOrbitAverage, standardTorusChart,
      horizontalBranch, sub_eq_add_neg, Real.cos_add, Real.sin_add]

theorem verticalResidual_x
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalResidual majorRadius minorRadius a 0 = 0 := by
  unfold verticalResidual
  rw [verticalOrbitAverage_x]
  ring

theorem verticalResidual_y
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalResidual majorRadius minorRadius a 1 = 0 := by
  unfold verticalResidual
  rw [verticalOrbitAverage_y]
  ring

theorem verticalResidual_z
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalResidual majorRadius minorRadius a 2 =
      standardTorusChart majorRadius minorRadius a 2 := by
  unfold verticalResidual
  rw [verticalOrbitAverage_z]
  ring

theorem verticalResidual_w
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    verticalResidual majorRadius minorRadius a 3 = 0 := by
  unfold verticalResidual
  rw [verticalOrbitAverage_w]
  simp [standardTorusChart]

theorem verticalResidual_onCentralAxis
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    onCentralAxis (verticalResidual majorRadius minorRadius a) := by
  constructor
  · exact verticalResidual_x majorRadius minorRadius a
  · exact verticalResidual_y majorRadius minorRadius a

theorem horizontalResidual_x
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalResidual majorRadius minorRadius a 0 =
      standardTorusChart majorRadius minorRadius a 0 := by
  unfold horizontalResidual
  rw [horizontalOrbitAverage_x]
  ring

theorem horizontalResidual_y
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalResidual majorRadius minorRadius a 1 =
      standardTorusChart majorRadius minorRadius a 1 := by
  unfold horizontalResidual
  rw [horizontalOrbitAverage_y]
  ring

theorem horizontalResidual_z
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalResidual majorRadius minorRadius a 2 = 0 := by
  unfold horizontalResidual
  rw [horizontalOrbitAverage_z]
  ring

theorem horizontalResidual_w
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    horizontalResidual majorRadius minorRadius a 3 = 0 := by
  unfold horizontalResidual
  rw [horizontalOrbitAverage_w]
  simp [standardTorusChart]

theorem horizontalResidual_onBasePlane
    (majorRadius minorRadius : ℝ) (a : TorusAngle) :
    onBasePlane (horizontalResidual majorRadius minorRadius a) := by
  constructor
  · exact horizontalResidual_z majorRadius minorRadius a
  · exact horizontalResidual_w majorRadius minorRadius a

/-- Finite branch data extracted from a torus-based computation. -/
structure BranchLiftData (N : ℕ) where
  links : LinkSet N
  angle : Fin N → TorusAngle
  classify : Fin N → Branch5

/--
A proof-facing discrete acquisition label for archive data.

Lean treats this only as an external natural-number selector. It may later be
matched with iteration counts, F-control reindexing, or other archive-side
conventions, but it carries no render or camera semantics in the formal layer.
-/
structure DiscreteSampleIndex where
  val : Nat

namespace DiscreteSampleIndex

/-- Reindex a discrete acquisition label by an external natural-number map. -/
def reindex (f : Nat → Nat) (k : DiscreteSampleIndex) : DiscreteSampleIndex :=
  ⟨f k.val⟩

@[simp] theorem reindex_val (f : Nat → Nat) (k : DiscreteSampleIndex) :
    (reindex f k).val = f k.val := rfl

end DiscreteSampleIndex

/--
A finite extracted torus sample carrying actual points, angles, and branches.
The `sampleIndex` field is a neutral discrete archive label rather than a claim
about rendered frames.
-/
structure TorusFrameSample (N : ℕ) extends BranchLiftData N where
  sampleIndex : DiscreteSampleIndex
  majorRadius : ℝ
  minorRadius : ℝ
  point : Fin N → FourPoint
  point_eq_chart : ∀ i, point i = standardTorusChart majorRadius minorRadius (angle i)

namespace TorusFrameSample

def verticalOrbitAverageAt {N : ℕ} (S : TorusFrameSample N) (i : Fin N) : FourPoint :=
  verticalOrbitAverage S.majorRadius S.minorRadius (S.angle i)

def verticalResidualAt {N : ℕ} (S : TorusFrameSample N) (i : Fin N) : FourPoint :=
  verticalResidual S.majorRadius S.minorRadius (S.angle i)

def horizontalOrbitAverageAt {N : ℕ} (S : TorusFrameSample N) (i : Fin N) : FourPoint :=
  horizontalOrbitAverage S.majorRadius S.minorRadius (S.angle i)

def horizontalResidualAt {N : ℕ} (S : TorusFrameSample N) (i : Fin N) : FourPoint :=
  horizontalResidual S.majorRadius S.minorRadius (S.angle i)

theorem point_eq_verticalOrbitAverage_add_verticalResidual
    {N : ℕ} (S : TorusFrameSample N) (i : Fin N) :
    S.point i = verticalOrbitAverageAt S i + verticalResidualAt S i := by
  rw [S.point_eq_chart i]
  exact standardTorusChart_eq_verticalOrbitAverage_add_verticalResidual
    S.majorRadius S.minorRadius (S.angle i)

theorem point_eq_horizontalOrbitAverage_add_horizontalResidual
    {N : ℕ} (S : TorusFrameSample N) (i : Fin N) :
    S.point i = horizontalOrbitAverageAt S i + horizontalResidualAt S i := by
  rw [S.point_eq_chart i]
  exact standardTorusChart_eq_horizontalOrbitAverage_add_horizontalResidual
    S.majorRadius S.minorRadius (S.angle i)

theorem verticalOrbitAverageAt_onBasePlane
    {N : ℕ} (S : TorusFrameSample N) (i : Fin N) :
    onBasePlane (verticalOrbitAverageAt S i) :=
  verticalOrbitAverage_onBasePlane S.majorRadius S.minorRadius (S.angle i)

theorem horizontalOrbitAverageAt_onCentralAxis
    {N : ℕ} (S : TorusFrameSample N) (i : Fin N) :
    onCentralAxis (horizontalOrbitAverageAt S i) :=
  horizontalOrbitAverage_onCentralAxis S.majorRadius S.minorRadius (S.angle i)

def occupancy {N : ℕ} (S : TorusFrameSample N) : Fin N → Fin 3 :=
  fun i => branchToZ3 (S.classify i)

def invariantWitness {N : ℕ}
    (S : TorusFrameSample N) (gapValue : ℝ) (gapPos : 0 < gapValue) :
    Z3TernaryInvariant N :=
  Z3TernaryInvariant.ofWilson S.links (occupancy S) gapValue gapPos

theorem sTop_flip_invariant {N : ℕ} (S : TorusFrameSample N) :
    Z3Ternary.sTop S.links
        (fun i => branchToZ3 (flipVertical (S.classify i)))
        (fun i => branchToZ3 (flipHorizontal (S.classify i))) =
      Z3Ternary.sTop S.links (occupancy S) (occupancy S) := by
  have hV : (fun i => branchToZ3 (flipVertical (S.classify i))) = occupancy S := by
    funext i
    exact branchToZ3_flipVertical (S.classify i)
  have hH : (fun i => branchToZ3 (flipHorizontal (S.classify i))) = occupancy S := by
    funext i
    exact branchToZ3_flipHorizontal (S.classify i)
  rw [hV, hH]

end TorusFrameSample

/-- Package a torus frame sample as a finite `Z₃` invariant witness. -/
def mkZ3FromTorus {N : ℕ}
    (S : TorusFrameSample N) (gapValue : ℝ) (gapPos : 0 < gapValue) :
    Z3TernaryInvariant N :=
  TorusFrameSample.invariantWitness S gapValue gapPos

/--
Canonical neutral torus frame used only as a concrete `Q` scaffold source.
It chooses empty links, zero angles, and the center branch at every lattice site.
-/
def canonicalTorusFrameSample (N : ℕ) : TorusFrameSample N where
  links := ∅
  angle := fun _ _ => 0
  classify := fun _ => Branch5.center
  sampleIndex := ⟨N⟩
  majorRadius := 1
  minorRadius := 0
  point := fun _ => standardTorusChart 1 0 (fun _ => 0)
  point_eq_chart := fun _ => rfl

/-- Canonical finite-`N` `Z₃` family built from the neutral torus frame scaffold. -/
def canonicalZ3TernaryInvariant (N : ℕ) : Z3TernaryInvariant N :=
  mkZ3FromTorus (canonicalTorusFrameSample N) Z3Ternary.cFold Z3Ternary.cFold_pos

@[simp] theorem canonicalZ3TernaryInvariant_eq_mkZ3FromTorus (N : ℕ) :
    canonicalZ3TernaryInvariant N =
      mkZ3FromTorus (canonicalTorusFrameSample N) Z3Ternary.cFold Z3Ternary.cFold_pos :=
  rfl

/-- Occupancy field induced by the option-1 branch fold. -/
def branchOccupancy {N : ℕ} (B : BranchLiftData N) : Fin N → Fin 3 :=
  fun i => branchToZ3 (B.classify i)

/-- Occupancy after a vertical branch flip. -/
def branchOccupancyVerticalFlip {N : ℕ} (B : BranchLiftData N) : Fin N → Fin 3 :=
  fun i => branchToZ3 (flipVertical (B.classify i))

/-- Occupancy after a horizontal branch flip. -/
def branchOccupancyHorizontalFlip {N : ℕ} (B : BranchLiftData N) : Fin N → Fin 3 :=
  fun i => branchToZ3 (flipHorizontal (B.classify i))

theorem branchOccupancyVerticalFlip_eq {N : ℕ} (B : BranchLiftData N) :
    branchOccupancyVerticalFlip B = branchOccupancy B := by
  funext i
  exact branchToZ3_flipVertical (B.classify i)

theorem branchOccupancyHorizontalFlip_eq {N : ℕ} (B : BranchLiftData N) :
    branchOccupancyHorizontalFlip B = branchOccupancy B := by
  funext i
  exact branchToZ3_flipHorizontal (B.classify i)

/-- The branch-extracted occupancy can be packaged as a finite `Z₃` invariant witness. -/
def branchInvariantWitness {N : ℕ}
    (B : BranchLiftData N) (gapValue : ℝ) (gapPos : 0 < gapValue) :
    Z3TernaryInvariant N :=
  Z3TernaryInvariant.ofWilson B.links (branchOccupancy B) gapValue gapPos

/-- The Wilson-style `sTop` action is unchanged by the vertical and horizontal flips. -/
theorem sTop_branch_flip_invariant {N : ℕ} (B : BranchLiftData N) :
    Z3Ternary.sTop B.links (branchOccupancyVerticalFlip B) (branchOccupancyHorizontalFlip B) =
      Z3Ternary.sTop B.links (branchOccupancy B) (branchOccupancy B) := by
  rw [branchOccupancyVerticalFlip_eq, branchOccupancyHorizontalFlip_eq]

end TorusBranchInvariant