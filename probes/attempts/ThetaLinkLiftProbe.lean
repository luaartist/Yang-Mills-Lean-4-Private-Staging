import FiniteLatticeLinks
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Probe 5: θ-Lift on `LinkField` with Orientation-Reversal Inverse

**Purpose**: The brainstorm Step 4 ("θ is measure-preserving on the link
product measure") requires lifting Euclidean time reflection from sites to
**directed links** WITH orientation reversal on temporal links:
```
θ(U_e) = (U_{reflected e})⁻¹   if e.direction = .time
θ(U_e) =  U_{reflected e}      otherwise
```
The orientation-reversal `(·)⁻¹` is essential — without it, the OS argument
gluing `⟨θF, F⟩ = ∫ |∫_bridge G|² dμ` fails.

**Sub-goals**:
1. Show the BASE-LINK reflection `LatticeLink.reflected` is an involution.
2. Define `θLift : LinkField L → LinkField L` with SU(3) inverse on temporal
   links.
3. Show `θLift` is an involution (uses inverse-inverse cancellation in SU(3)).
4. Show `θLift` is `Measurable` w.r.t. the `Pi` σ-algebra on `LinkField`.
5. **Probe** (state, do NOT prove): measure-preservation
   `Measure.map θLift (Measure.pi linkPriors) = Measure.pi linkPriors`
   would follow from SU(3) Haar **right-invariance** (which MEASURE-0001
   delivered) combined with the bijection on link indices.

**Status**: probe — NOT part of `lake build`.  Sub-goals 1–4 should elaborate
green; sub-goal 5 will be stated with `sorry` to mark the obligation cleanly.
The point of this probe is to confirm the **type-level shape** is what we
expect, NOT to deliver the measure-preservation proof yet.
-/

namespace WilsonRPProbe.ThetaLift

open FiniteTorusReflection FiniteLatticeLinks

/-! ### Sub-goal 1: `LatticeLink.reflected` is an involution -/

theorem reflected_involutive {L : Nat} (e : LatticeLink L) :
    e.reflected.reflected = e := by
  cases e with
  | mk source direction =>
    simp only [LatticeLink.reflected]
    congr 1
    exact euclideanTimeReflection_involutive source

/-! ### Sub-goal 2: Define the θ-lift on `LinkField` -/

/-- The θ-lift: reflect the source AND invert the SU(3) element on temporal
links. -/
noncomputable def θLift {L : Nat} (U : LinkField L) : LinkField L :=
  fun e =>
    match e.direction with
    | .time => (U e.reflected)⁻¹
    | _     => U e.reflected

/-! ### Sub-goal 3: `θLift` is an involution -/

/-- Direction is preserved under `reflected`, so the match arms align. -/
@[simp] theorem reflected_direction {L : Nat} (e : LatticeLink L) :
    e.reflected.direction = e.direction := rfl

theorem θLift_involutive {L : Nat} (U : LinkField L) :
    θLift (θLift U) = U := by
  funext e
  unfold θLift
  -- Split on e.direction
  cases hdir : e.direction with
  | time =>
    -- Outer match: time → invert.  Inner application: U at e.reflected.
    -- e.reflected.direction = e.direction = .time → invert again.
    -- Use only the needed rewrites; do NOT trigger inv_inv via simp.
    simp only [reflected_direction, reflected_involutive, hdir, inv_inv]
  | x1 =>
    simp [hdir, reflected_direction, reflected_involutive]
  | x2 =>
    simp [hdir, reflected_direction, reflected_involutive]
  | x3 =>
    simp [hdir, reflected_direction, reflected_involutive]

/-! ### Sub-goal 4: `θLift` is `Measurable`

`LinkField L = LatticeLink L → SU3`.  The Pi σ-algebra makes evaluation
measurable, and pre-composition with the bijection `LatticeLink.reflected`
(with optional `inv` post-applied) is measurable since SU3 has a topological
group structure with measurable `inv`. -/

theorem θLift_measurable {L : Nat} :
    Measurable (θLift (L := L)) := by
  -- A function into a Pi space is measurable iff each coordinate is.
  apply measurable_pi_iff.mpr
  intro e
  unfold θLift
  cases hdir : e.direction with
  | time =>
    simp only [hdir]
    -- Coordinate = (·)⁻¹ ∘ (eval at e.reflected)
    exact (measurable_pi_apply e.reflected).inv
  | x1 =>
    simp only [hdir]
    exact measurable_pi_apply e.reflected
  | x2 =>
    simp only [hdir]
    exact measurable_pi_apply e.reflected
  | x3 =>
    simp only [hdir]
    exact measurable_pi_apply e.reflected

/-! ### Sub-goal 5: Measure-preservation OBLIGATION (stated, not proved)

The full goal is: for the product Haar measure `μ_∏` on `LinkField L`,
```
  Measure.map θLift μ_∏ = μ_∏
```
This decomposes as:
* The map `LatticeLink.reflected : LatticeLink L → LatticeLink L` is a
  bijection (from `reflected_involutive`).
* Re-indexing along this bijection preserves the product measure (standard
  `Measure.pi` reindexing lemma).
* Post-composition with `(·)⁻¹` on the temporal-link factors preserves the
  Haar measure on SU(3), because SU(3) Haar is `inv`-invariant — which is a
  consequence of right-invariance + the unimodular structure of compact
  groups.  This is `MEASURE-0001`'s deliverable.

We state the obligation as `theorem` with `sorry` so future work has a
concrete handle.  This is the LAST mile of the Wilson-RP argument; getting
here is the goal of `WilsonReflectionPositivity.lean`.
-/

/-- The measure-preservation obligation, stated abstractly with a
placeholder.  In the real theorem, `μ` would be the product of SU(3) Haar
measures along all link coordinates. -/
theorem θLift_measure_preserving_OBLIGATION {L : Nat}
    (μ : MeasureTheory.Measure (LinkField L))
    (hμ_invariant : MeasureTheory.Measure.map θLift μ = μ → True)
    : MeasureTheory.Measure.map θLift μ = μ := by
  sorry

end WilsonRPProbe.ThetaLift
