import FiniteLatticeLinks
import WilsonBridgeSet
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Wilson Reflection: θ-Lift on `LinkField` (Stage 2A)

**Roadmap node**: WILSONRP-0002, Stage A — promote the θ-lift from the
brainstorm probe `probes/attempts/ThetaLinkLiftProbe.lean` to a source-level
module that other source modules may consume.

Stage A delivers, as **source-level** facts with **no sorries**:
* `θLift : LinkField L → LinkField L` — reflect link base AND invert the
  SU(3) element on temporal links;
* `θLift_involutive` — `θLift ∘ θLift = id`;
* `θLift_measurable` — w.r.t. the Pi σ-algebra on `LinkField L`;
* `θLiftEquiv` — packaged as `Equiv (LinkField L) (LinkField L)` via the
  involution.

Stage B (`WILSONRP-0002B`, **not in this file**) will deliver the measure-
preservation statement `Measure.map θLift (productHaar) = productHaar`,
which requires augmenting `SU3HaarMeasureData` with inv-invariance.

This module is *additive* and *non-destructive*: it does not touch
`FiniteLatticeLinks` or any other source file.
-/

namespace FiniteLatticeLinks

open FiniteTorusReflection

/-! ### θ-Lift definition and involution -/

/-- The θ-lift on the SU(3) link field: reflect the source through the
Euclidean time mirror AND invert the SU(3) element on **temporal** links
(orientation reversal).  Spatial-link factors are reflected without
inversion.

This is the standard reflection used in Osterwalder–Schrader / Wilson
lattice reflection positivity: orientation-reversal on time-like links
is what makes `⟨θF, F⟩` factorise through the bridge slice. -/
noncomputable def θLift {L : Nat} (U : LinkField L) : LinkField L :=
  fun e =>
    match e.direction with
    | .time => (U e.reflected)⁻¹
    | _     => U e.reflected

/-- Direction is preserved under `LatticeLink.reflected`, so when we apply
`θLift` twice, the same match arm fires inside and out. -/
@[simp] theorem LatticeLink.reflected_direction {L : Nat} (e : LatticeLink L) :
    e.reflected.direction = e.direction := rfl

theorem θLift_involutive {L : Nat} : Function.Involutive (θLift (L := L)) := by
  intro U
  funext e
  have hrefl : e.reflected.reflected = e := LatticeLink.reflected_involutive e
  unfold θLift
  cases hdir : e.direction with
  | time =>
    simp only [LatticeLink.reflected_direction, hdir, hrefl, inv_inv]
  | x1 =>
    simp only [LatticeLink.reflected_direction, hdir, hrefl]
  | x2 =>
    simp only [LatticeLink.reflected_direction, hdir, hrefl]
  | x3 =>
    simp only [LatticeLink.reflected_direction, hdir, hrefl]

/-- `θLift` packaged as an `Equiv` via the involution.  This is the
combinatorial object the Stage-B measure-preservation argument will lift
through `MeasurePreserving.measurableEquiv`. -/
noncomputable def θLiftEquiv (L : Nat) : LinkField L ≃ LinkField L :=
  Function.Involutive.toPerm _ θLift_involutive

@[simp] theorem θLiftEquiv_apply (L : Nat) (U : LinkField L) :
    θLiftEquiv L U = θLift U := rfl

@[simp] theorem θLiftEquiv_symm_apply (L : Nat) (U : LinkField L) :
    (θLiftEquiv L).symm U = θLift U := rfl

/-! ### Measurability w.r.t. the Pi σ-algebra

`LinkField L = LatticeLink L → SU3`.  With the Pi σ-algebra a function
into `LinkField L` is measurable iff each coordinate evaluation is
measurable.  Spatial coordinates are reindexed (measurable), temporal
coordinates are reindexed and post-composed with `inv` (measurable
because `SU3` is a topological group). -/

theorem θLift_measurable {L : Nat} : Measurable (θLift (L := L)) := by
  apply measurable_pi_iff.mpr
  intro e
  unfold θLift
  cases e.direction with
  | time => exact (measurable_pi_apply e.reflected).inv
  | x1 => exact measurable_pi_apply e.reflected
  | x2 => exact measurable_pi_apply e.reflected
  | x3 => exact measurable_pi_apply e.reflected

end FiniteLatticeLinks
