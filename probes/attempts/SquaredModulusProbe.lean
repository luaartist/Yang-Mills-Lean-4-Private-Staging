import FiniteLatticeLinks
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Probe 3: Squared-Modulus Nonnegativity After Bridge Integration

**Purpose**: Verify that after the Fubini split of Probe 2 produces
`g(U_rest) := ∫ F(U_bridge, U_rest) dμ_bridge`, the half-line inner product
`⟨θF, F⟩ = ∫ |g|² dμ_rest` is manifestly `≥ 0` via `MeasureTheory.integral_nonneg`.

**Status**: probe — NOT part of `lake build`.  Run with:
```
lake env lean probes/attempts/SquaredModulusProbe.lean
```

**Outcome gate**: If this elaborates green, the final positivity step in the
OS factorization proof is a one-liner: `integral_nonneg (fun x => sq_nonneg _)`
or its `mul_self`/`norm_sq` variant.

**Self-contained**: predicate `IsBridge` and the `RestField` shape are inlined
from `BridgeLinkSetProbe`/`FubiniSplitProbe` to keep this file independent of
the others (probes do not import probes).
-/

namespace WilsonRPProbe.SqMod

open FiniteTorusReflection FiniteLatticeLinks MeasureTheory

/-- Inlined predicate (matches `BridgeLinkSetProbe.IsBridge`). -/
def IsBridge {L : Nat} (e : LatticeLink L) : Prop :=
  e.source.time = 0 ∧ e.direction = .time

instance {L : Nat} (e : LatticeLink L) : Decidable (IsBridge e) := by
  unfold IsBridge; infer_instance

abbrev RestIdx (L : Nat) : Type := { e : LatticeLink L // ¬ IsBridge e }
abbrev RestField (L : Nat) : Type := RestIdx L → SU3

/-! ### Nonnegativity of `∫ g² dμ` for real `g` -/

section RealSquare
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- For any real-valued function `g`, the integral of `g x * g x` is `≥ 0`. -/
theorem integral_mul_self_nonneg (g : α → ℝ) :
    0 ≤ ∫ x, g x * g x ∂μ :=
  integral_nonneg (fun x => mul_self_nonneg (g x))

/-- Equivalent: `∫ (g x)^2 ∂μ ≥ 0`. -/
theorem integral_sq_nonneg (g : α → ℝ) :
    0 ≤ ∫ x, (g x)^2 ∂μ :=
  integral_nonneg (fun x => sq_nonneg (g x))

end RealSquare

/-! ### Nonnegativity for `‖·‖²` of vector-valued functions -/

section NormSq
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
variable {E : Type*} [NormedAddCommGroup E]

/-- The integral of `‖g x‖^2` is `≥ 0` for any normed-group-valued `g`. -/
theorem integral_normSq_nonneg (g : α → E) :
    0 ≤ ∫ x, ‖g x‖^2 ∂μ :=
  integral_nonneg (fun x => sq_nonneg _)

end NormSq

/-! ### Specialization to the post-bridge function shape

After Probe 2's Fubini split, the OS half-line inner product takes the form
`∫_{RestField} |g(U_rest)|² dμ_rest` where
`g(U_rest) := ∫_{BridgeField} F(U_bridge, U_rest) dμ_bridge`.

The nonnegativity of this quantity needs no information about the Wilson
action, gauge invariance, or `θ`: it follows purely from `g² ≥ 0` pointwise.
-/

section PostBridgeShape

variable (base : SU3HaarMeasureData) (L : Nat) [NeZero L]
variable (μRest :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    Measure (RestField L))

/-- **Probe target**: for any real `g : RestField L → ℝ`, the half-line
inner-product expression `∫ g² dμ_rest` is `≥ 0`. -/
theorem osHalfLineInnerProduct_real_nonneg (g : RestField L → ℝ) :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    (0 : ℝ) ≤ ∫ Ur, g Ur * g Ur ∂μRest := by
  letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
  exact integral_mul_self_nonneg μRest g

/-- **Probe target (complex variant)**: for any `g : RestField L → ℂ`, the
quantity `∫ ‖g‖² dμ_rest` is `≥ 0`. -/
theorem osHalfLineInnerProduct_complex_nonneg (g : RestField L → ℂ) :
    letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
    (0 : ℝ) ≤ ∫ Ur, ‖g Ur‖^2 ∂μRest := by
  letI : MeasurableSpace SU3 := base.measureSpace.toMeasurableSpace
  exact integral_normSq_nonneg μRest g

end PostBridgeShape

end WilsonRPProbe.SqMod
