/-
# Lie algebra of a subgroup of SU(3) — definition layer

This file introduces the **Lie algebra (carrier set) of a subgroup `H ≤ SU(3)`**:
```
  L(H) := { X ∈ su3LieSubalgebra | ∀ t : ℝ, (exp (t • X) : SU(3)) ∈ H.topologicalClosure }
```
— the set of skew-Hermitian traceless matrices whose entire one-parameter
subgroup stays inside the topological closure of `H`.  This is the standard
carrier of the Lie-ideal correspondence; using `H.topologicalClosure` makes
the construction work for arbitrary (not-necessarily-closed) subgroups.

## Contents

* `IsTopologicalGroup SU3` is registered (via `ContinuousInv` from `star`).
* `oneParamSubgroup X hX t : SU3` (the curve `t ↦ exp (tX)`).
* `lieAlgebraOfSubgroup H : Set (Matrix (Fin 3) (Fin 3) ℂ)` — the carrier.
* `lieAlgebraOfClosedSubgroup H` — the same carrier with `H` in place of
  `H.topologicalClosure`, plus equivalence back to `lieAlgebraOfSubgroup` when
  `H` is closed.
* Containment in `su3LieSubalgebra`.
* `0 ∈ L(H)` and closure under real-scalar multiplication.
* `Ad`-invariance:  `g · X · star g ∈ L(H)` for `H ⊴ SU(3)` and `g : SU(3)`,
  via `Matrix.exp_conj` and `Subgroup.is_normal_topologicalClosure`.
* Additivity, using the matrix Lie--Trotter theorem from `SU3LieTrotter.lean`
  and closedness of `H.topologicalClosure`.
* Bracket closure, using the derivative of `g · Y · g⁻¹` along `g = exp(tX)`.
* **Top reflection** (using `log_mem_su3` from `SU3Connected`):
  if `L(H) ⊇ su3LieSubalgebra` then `H.topologicalClosure = ⊤`.
* Local exponential infrastructure at `0` and compactness of the unit sphere in
  `SU3LieAlgebraModel`, used to isolate the remaining bottom-branch theorem.
-/
import SU3
import SU3Simplicity
import SU3ExponentialMap
import SU3Connected
import SU3LieTrotter
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Connected

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3NormalSubgroupLieIdeal

set_option maxHeartbeats 800000

/-! ### §0 — `IsTopologicalGroup SU3` -/

/-- Inversion on `SU3` is the restriction of `star = conjTranspose` on matrices,
which is continuous. -/
instance : ContinuousInv SU3 where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

/-- Topological group structure on `SU3`: `ContinuousMul` is inherited from the
ambient matrix monoid via `Submonoid.continuousMul`, combined with `ContinuousInv`. -/
instance : IsTopologicalGroup SU3 := ⟨⟩

/-! ### §1 — Matrix-side helpers for `SU3` -/

/-- For `g : SU3`, the underlying matrix is in the unitary group. -/
lemma coe_mem_unitaryGroup (g : SU3) :
    (g : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1

/-- `g * (star g) = 1` for `g : SU3` viewed as a matrix. -/
lemma coe_mul_star (g : SU3) :
    (g : Matrix (Fin 3) (Fin 3) ℂ) * star (g : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (coe_mem_unitaryGroup g)

/-- `(star g) * g = 1` for `g : SU3` viewed as a matrix. -/
lemma star_mul_coe (g : SU3) :
    star (g : Matrix (Fin 3) (Fin 3) ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (coe_mem_unitaryGroup g)

/-- The matrix inverse of `(↑g : Matrix _ _ ℂ)` equals `star (↑g)`. -/
lemma coe_inv_eq_star (g : SU3) :
    ((g : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ = star (g : Matrix (Fin 3) (Fin 3) ℂ) :=
  Matrix.inv_eq_left_inv (star_mul_coe g)

/-- `↑g` is a unit in the matrix ring. -/
lemma isUnit_coe (g : SU3) : IsUnit (g : Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨⟨(g : Matrix (Fin 3) (Fin 3) ℂ),
     star (g : Matrix (Fin 3) (Fin 3) ℂ),
     coe_mul_star g, star_mul_coe g⟩, rfl⟩

/-- The coercion of the `SU3`-inverse equals `star` of the coercion. -/
lemma SU3_coe_inv (g : SU3) :
    ((g⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ) = star (g : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h₁ : (g⁻¹ : SU3) = (star g : SU3) := (Matrix.star_eq_inv g).symm
  rw [h₁]
  exact Matrix.specialUnitaryGroup.coe_star g

/-! ### §2 — One-parameter subgroup of `SU3` -/

/-- For `X ∈ su3LieSubalgebra` and `t : ℝ`, the matrix `exp (t • X)` lies in `SU3`. -/
lemma exp_realSmul_mem_SU3 (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra)
    (t : ℝ) : NormedSpace.exp ((t : ℝ) • X) ∈ SU3 :=
  SU3ExponentialMap.exp_mem_SU3_of_mem_su3LieSubalgebra ((t : ℝ) • X)
    (SMulMemClass.smul_mem t hX)

/-- The one-parameter subgroup `t ↦ exp (tX) : SU3` associated to `X ∈ su(3)`. -/
noncomputable def oneParamSubgroup (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) : SU3 :=
  ⟨NormedSpace.exp ((t : ℝ) • X), exp_realSmul_mem_SU3 X hX t⟩

@[simp] lemma oneParamSubgroup_coe (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    ((oneParamSubgroup X hX t : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
      = NormedSpace.exp ((t : ℝ) • X) := rfl

/-- Real scalar multiplication on complex matrices agrees with complex scalar
multiplication by the real scalar's image in `ℂ`. -/
lemma real_smul_eq_complex_smul (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

/-- For `X ∈ su(3)`, the inverse of `exp(tX)` is `exp(t(-X))`, written through `star`. -/
lemma star_exp_real_smul_of_mem_su3LieSubalgebra
    {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    star (NormedSpace.exp ((t : ℝ) • X)) =
      NormedSpace.exp ((t : ℝ) • (-X)) := by
  have hmul : NormedSpace.exp ((t : ℝ) • X) *
        NormedSpace.exp ((t : ℝ) • (-X)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hComm : Commute ((t : ℝ) • X) ((t : ℝ) • (-X)) := by
      rw [smul_neg]
      exact (Commute.refl ((t : ℝ) • X)).neg_right
    rw [← Matrix.exp_add_of_commute _ _ hComm]
    have hsum : (t : ℝ) • X + (t : ℝ) • (-X) =
        (0 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [smul_neg, add_neg_cancel]
    rw [hsum, NormedSpace.exp_zero]
  have hinv : (NormedSpace.exp ((t : ℝ) • X))⁻¹ =
      NormedSpace.exp ((t : ℝ) • (-X)) := Matrix.inv_eq_right_inv hmul
  have hstar : (NormedSpace.exp ((t : ℝ) • X))⁻¹ =
      star (NormedSpace.exp ((t : ℝ) • X)) := by
    simpa [oneParamSubgroup_coe] using
      coe_inv_eq_star (oneParamSubgroup X hX t)
  rw [← hstar]
  exact hinv

/-! ### §3 — The carrier set `L(H)` -/

/-- **Lie algebra of a subgroup `H ≤ SU(3)`** as a `Set` of matrices:
skew-Hermitian, traceless matrices whose one-parameter subgroup stays in
`H.topologicalClosure`. -/
def lieAlgebraOfSubgroup (H : Subgroup SU3) : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  { X | ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, oneParamSubgroup X hX t ∈ H.topologicalClosure }

lemma mem_lieAlgebraOfSubgroup_iff {H : Subgroup SU3}
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebraOfSubgroup H ↔
      ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, oneParamSubgroup X hX t ∈ H.topologicalClosure := Iff.rfl

lemma lieAlgebraOfSubgroup_subset_su3 (H : Subgroup SU3) :
    lieAlgebraOfSubgroup H ⊆ (su3LieSubalgebra : Set (Matrix (Fin 3) (Fin 3) ℂ)) :=
  fun _ hX => hX.1

/-- Closed-subgroup variant of `lieAlgebraOfSubgroup`: the one-parameter
subgroup is required to lie in `H` itself rather than in `H.topologicalClosure`.

This is the natural carrier for the closed-subgroup Lie correspondence.  The
closure-based carrier remains the default because it is available for arbitrary
algebraic subgroups. -/
def lieAlgebraOfClosedSubgroup (H : Subgroup SU3) : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  { X | ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, oneParamSubgroup X hX t ∈ H }

lemma mem_lieAlgebraOfClosedSubgroup_iff {H : Subgroup SU3}
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebraOfClosedSubgroup H ↔
      ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, oneParamSubgroup X hX t ∈ H := Iff.rfl

lemma lieAlgebraOfClosedSubgroup_subset_su3 (H : Subgroup SU3) :
    lieAlgebraOfClosedSubgroup H ⊆
      (su3LieSubalgebra : Set (Matrix (Fin 3) (Fin 3) ℂ)) :=
  fun _ hX => hX.1

/-- The closed-subgroup carrier maps into the closure-based carrier for every
subgroup. -/
lemma lieAlgebraOfClosedSubgroup_subset_lieAlgebraOfSubgroup (H : Subgroup SU3) :
    lieAlgebraOfClosedSubgroup H ⊆ lieAlgebraOfSubgroup H := by
  intro X hX
  rcases hX with ⟨hX_su3, hX_oneParam⟩
  refine ⟨hX_su3, ?_⟩
  intro t
  change oneParamSubgroup X hX_su3 t ∈ (H.topologicalClosure : Set SU3)
  rw [Subgroup.topologicalClosure_coe]
  exact subset_closure (hX_oneParam t)

/-- If `H` is closed, the closure-based carrier maps back into the
closed-subgroup carrier. -/
lemma lieAlgebraOfSubgroup_subset_lieAlgebraOfClosedSubgroup_of_isClosed
    (H : Subgroup SU3) (h_closed : IsClosed (H : Set SU3)) :
    lieAlgebraOfSubgroup H ⊆ lieAlgebraOfClosedSubgroup H := by
  intro X hX
  rcases hX with ⟨hX_su3, hX_oneParam⟩
  refine ⟨hX_su3, ?_⟩
  intro t
  have ht : oneParamSubgroup X hX_su3 t ∈ closure (H : Set SU3) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact hX_oneParam t
  change oneParamSubgroup X hX_su3 t ∈ (H : Set SU3)
  exact h_closed.closure_eq ▸ ht

/-- For closed subgroups, the closure-based and closed one-parameter carriers
are equal. -/
theorem lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed
    (H : Subgroup SU3) (h_closed : IsClosed (H : Set SU3)) :
    lieAlgebraOfSubgroup H = lieAlgebraOfClosedSubgroup H := by
  ext X
  constructor
  · intro hX
    exact lieAlgebraOfSubgroup_subset_lieAlgebraOfClosedSubgroup_of_isClosed H h_closed hX
  · intro hX
    exact lieAlgebraOfClosedSubgroup_subset_lieAlgebraOfSubgroup H hX

/-! ### §4 — Zero and real-scalar closure -/

/-- The zero matrix is in `L(H)` for any `H` because `exp 0 = 1 ∈ H.topologicalClosure`. -/
lemma zero_mem_lieAlgebraOfSubgroup (H : Subgroup SU3) :
    (0 : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfSubgroup H := by
  refine ⟨zero_mem _, ?_⟩
  intro t
  have h_one : oneParamSubgroup 0 (zero_mem _) t = (1 : SU3) := by
    apply Subtype.ext
    show NormedSpace.exp ((t : ℝ) • (0 : Matrix (Fin 3) (Fin 3) ℂ))
        = (1 : Matrix (Fin 3) (Fin 3) ℂ)
    simp [smul_zero, NormedSpace.exp_zero]
  rw [h_one]
  exact H.topologicalClosure.one_mem

/-- `L(H)` is closed under real-scalar multiplication. -/
lemma realSmul_mem_lieAlgebraOfSubgroup {H : Subgroup SU3}
    (s : ℝ) {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ lieAlgebraOfSubgroup H) :
    (s • X) ∈ lieAlgebraOfSubgroup H := by
  obtain ⟨hX_su3, hX_oneParam⟩ := hX
  refine ⟨SMulMemClass.smul_mem s hX_su3, ?_⟩
  intro t
  have h_eq : oneParamSubgroup (s • X) (SMulMemClass.smul_mem s hX_su3) t
              = oneParamSubgroup X hX_su3 (t * s) := by
    apply Subtype.ext
    show NormedSpace.exp ((t : ℝ) • (s • X))
        = NormedSpace.exp (((t * s) : ℝ) • X)
    rw [smul_smul]
  rw [h_eq]
  exact hX_oneParam (t * s)

/-! ### §4.5 — Additivity

The commuting specialization uses `Matrix.exp_add_of_commute` directly.  The
full additive closure below uses the matrix Lie--Trotter theorem proved in
`SU3LieTrotter.lean`: every finite Trotter product lies in the closed subgroup
`H.topologicalClosure`, and its limit is `exp (t • (X + Y))`. -/

/-- **Exponential reflection.**  For `X ∈ L(H)` and any real `t`, the matrix
`exp (t • X)` lies in `H.topologicalClosure` (viewed via the `SU3 → Matrix`
coercion through `oneParamSubgroup`).  This is the single workhorse that
turns "`X ∈ L(H)`" into a concrete membership in the closure subgroup. -/
lemma exp_smul_mem_closure {H : Subgroup SU3}
    {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ lieAlgebraOfSubgroup H) (t : ℝ) :
    oneParamSubgroup X hX.1 t ∈ H.topologicalClosure :=
  hX.2 t

/-- **Commuting additivity.**  If `X, Y ∈ L(H)` commute as matrices, then
`X + Y ∈ L(H)`. -/
lemma add_mem_lieAlgebraOfSubgroup_of_commute {H : Subgroup SU3}
    {X Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ lieAlgebraOfSubgroup H) (hY : Y ∈ lieAlgebraOfSubgroup H)
    (hComm : Commute X Y) :
    (X + Y) ∈ lieAlgebraOfSubgroup H := by
  refine ⟨add_mem hX.1 hY.1, ?_⟩
  intro t
  -- `Commute` is preserved by scalar multiplication on both sides.
  have hComm_t : Commute ((t : ℝ) • X) ((t : ℝ) • Y) :=
    (hComm.smul_left t).smul_right t
  -- `oneParamSubgroup (X+Y) t = oneParamSubgroup X t * oneParamSubgroup Y t`
  -- via `Matrix.exp_add_of_commute` applied to `t•X` and `t•Y`.
  have h_eq : oneParamSubgroup (X + Y) (add_mem hX.1 hY.1) t
              = (oneParamSubgroup X hX.1 t) * (oneParamSubgroup Y hY.1 t) := by
    apply Subtype.ext
    -- Unfold both sides to bare matrix exponentials.
    change NormedSpace.exp ((t : ℝ) • (X + Y))
        = NormedSpace.exp ((t : ℝ) • X) * NormedSpace.exp ((t : ℝ) • Y)
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ hComm_t
  rw [h_eq]
  -- `H.topologicalClosure` is a subgroup, so it is closed under multiplication.
  exact H.topologicalClosure.mul_mem (exp_smul_mem_closure hX t)
                                     (exp_smul_mem_closure hY t)

/-! ### §4.6 — Noncommuting additivity via Lie--Trotter -/

/-- The `SU3`-valued positive-index Trotter product associated to
`X, Y ∈ su(3)`. -/
noncomputable def trotterProductSU3
    (X Y : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (hY : Y ∈ su3LieSubalgebra)
    (t : ℝ) (n : ℕ) : SU3 :=
  ((oneParamSubgroup X hX (t / ((n + 1 : ℕ) : ℝ))) *
      (oneParamSubgroup Y hY (t / ((n + 1 : ℕ) : ℝ)))) ^ (n + 1)

@[simp] lemma trotterProductSU3_coe
    (X Y : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (hY : Y ∈ su3LieSubalgebra)
    (t : ℝ) (n : ℕ) :
    ((trotterProductSU3 X Y hX hY t n : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
      = SU3LieTrotter.trotterSeq X Y t n := by
  unfold trotterProductSU3 SU3LieTrotter.trotterSeq SU3LieTrotter.trotterStep
  simp [Submonoid.coe_mul]

lemma trotterProductSU3_mem_closure {H : Subgroup SU3}
    {X Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ lieAlgebraOfSubgroup H) (hY : Y ∈ lieAlgebraOfSubgroup H)
    (t : ℝ) (n : ℕ) :
    trotterProductSU3 X Y hX.1 hY.1 t n ∈ H.topologicalClosure := by
  exact H.topologicalClosure.pow_mem (H.topologicalClosure.mul_mem
    (exp_smul_mem_closure hX (t / ((n + 1 : ℕ) : ℝ)))
    (exp_smul_mem_closure hY (t / ((n + 1 : ℕ) : ℝ)))) (n + 1)

lemma trotterProductSU3_tendsto_oneParamSubgroup
    (X Y : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (hY : Y ∈ su3LieSubalgebra)
    (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => trotterProductSU3 X Y hX hY t n) Filter.atTop
      (𝓝 (oneParamSubgroup (X + Y) (add_mem hX hY) t)) := by
  have hX_skew : Xᴴ = -X := (mem_su3LieSubalgebra_iff X).mp hX |>.1
  have hY_skew : Yᴴ = -Y := (mem_su3LieSubalgebra_iff Y).mp hY |>.1
  apply tendsto_subtype_rng.mpr
  simpa [oneParamSubgroup_coe] using
    (SU3LieTrotter.trotterSeq_tendsto_exp_of_skew X Y hX_skew hY_skew t)

/-- **Additivity.**  If `X, Y ∈ L(H)`, then `X + Y ∈ L(H)`. -/
lemma add_mem_lieAlgebraOfSubgroup {H : Subgroup SU3}
    {X Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ lieAlgebraOfSubgroup H) (hY : Y ∈ lieAlgebraOfSubgroup H) :
    (X + Y) ∈ lieAlgebraOfSubgroup H := by
  refine ⟨add_mem hX.1 hY.1, ?_⟩
  intro t
  have hlim := trotterProductSU3_tendsto_oneParamSubgroup X Y hX.1 hY.1 t
  exact (Subgroup.isClosed_topologicalClosure H).mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => trotterProductSU3_mem_closure hX hY t n)

/-- `L(H)` is sequentially closed under matrix-norm limits, provided the limit
matrix is already known to lie in `su3LieSubalgebra`.

This is the limit-passage lemma needed for the infinitesimal `Ad` argument:
once a sequence of difference quotients is shown to lie in `L(H)` and to tend to
a bracket, closedness of `H.topologicalClosure` at each exponential time puts
the bracket back in `L(H)`. -/
lemma mem_lieAlgebraOfSubgroup_of_tendsto {H : Subgroup SU3}
    {Z : Matrix (Fin 3) (Fin 3) ℂ} {Zseq : ℕ → Matrix (Fin 3) (Fin 3) ℂ}
    (hZ_su3 : Z ∈ su3LieSubalgebra)
    (hZseq : ∀ n : ℕ, Zseq n ∈ lieAlgebraOfSubgroup H)
    (hlim : Filter.Tendsto Zseq Filter.atTop (𝓝 Z)) :
    Z ∈ lieAlgebraOfSubgroup H := by
  refine ⟨hZ_su3, ?_⟩
  intro t
  have hlim_smul : Filter.Tendsto (fun n : ℕ => (t : ℝ) • Zseq n) Filter.atTop
      (𝓝 ((t : ℝ) • Z)) := by
    exact hlim.const_smul t
  have hlim_exp : Filter.Tendsto
      (fun n : ℕ => oneParamSubgroup (Zseq n) (hZseq n).1 t)
      Filter.atTop (𝓝 (oneParamSubgroup Z hZ_su3 t)) := by
    apply tendsto_subtype_rng.mpr
    simpa [oneParamSubgroup_coe, Function.comp_def] using
      (NormedSpace.exp_analytic (𝕂 := ℂ) ((t : ℝ) • Z)).continuousAt.tendsto.comp hlim_smul
  exact (Subgroup.isClosed_topologicalClosure H).mem_of_tendsto hlim_exp
    (Filter.Eventually.of_forall fun n => (hZseq n).2 t)

/-! ### §4.7 — Infinitesimal conjugation quotient -/

/-- The derivative at the identity of `z ↦ exp(zX) · Y · exp(z(-X))` is the
matrix commutator `[X,Y]`.  The proof is over `ℂ`, where the matrix exponential
derivative API applies directly to complex matrices. -/
lemma hasDerivAt_exp_conj_zero_complex (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    HasDerivAt
      (fun z : ℂ =>
        NormedSpace.exp ((z : ℂ) • X) * Y *
          NormedSpace.exp ((z : ℂ) • (-X)))
      (X * Y - Y * X) 0 := by
  have hleft : HasDerivAt (fun z : ℂ => NormedSpace.exp ((z : ℂ) • X)) X 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ))
  have hright : HasDerivAt (fun z : ℂ => NormedSpace.exp ((z : ℂ) • (-X))) (-X) 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-X) (0 : ℂ))
  simpa [Pi.mul_def, sub_eq_add_neg] using (hleft.mul_const Y).mul hright

/-- Complex-scalar quotient convergence for the conjugation derivative. -/
lemma exp_conj_complex_quotient_tendsto (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((((n + 1 : ℕ) : ℂ)) •
          (NormedSpace.exp (((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) • X) * Y *
              NormedSpace.exp (((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) • (-X)) - Y)))
      Filter.atTop (𝓝 (X * Y - Y * X)) := by
  let F : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z =>
    NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X))
  have hderiv : HasDerivAt F (X * Y - Y * X) 0 := by
    simpa [F] using hasDerivAt_exp_conj_zero_complex X Y
  have hs : Filter.Tendsto (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ))
      Filter.atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    · filter_upwards with n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero n : n + 1 ≠ 0)
      exact div_ne_zero one_ne_zero hn
  have hcomp := hderiv.tendsto_slope.comp hs
  simpa [Function.comp_def, F, slope_def_module, div_eq_mul_inv, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using hcomp

/-- Real-scalar quotient convergence for the conjugation derivative, matching the
real one-parameter subgroup used in `lieAlgebraOfSubgroup`. -/
lemma exp_conj_real_quotient_tendsto (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((((n + 1 : ℕ) : ℝ)) •
          (NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • X) * Y *
              NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • (-X)) - Y)))
      Filter.atTop (𝓝 (X * Y - Y * X)) := by
  have hcomplex := exp_conj_complex_quotient_tendsto X Y
  refine hcomplex.congr' ?_
  filter_upwards with n
  let r : ℝ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  let c : ℂ := (1 : ℂ) / ((n + 1 : ℕ) : ℂ)
  have hc : c = (r : ℂ) := by
    simp [r, c]
  have hXsmul : c • X = r • X := by
    calc
      c • X = (r : ℂ) • X := by rw [hc]
      _ = r • X := (real_smul_eq_complex_smul r X).symm
  have hNegXsmul : c • (-X) = r • (-X) := by
    calc
      c • (-X) = (r : ℂ) • (-X) := by rw [hc]
      _ = r • (-X) := (real_smul_eq_complex_smul r (-X)).symm
  let innerC : Matrix (Fin 3) (Fin 3) ℂ :=
    NormedSpace.exp (c • X) * Y * NormedSpace.exp (c • (-X)) - Y
  let innerR : Matrix (Fin 3) (Fin 3) ℂ :=
    NormedSpace.exp (r • X) * Y * NormedSpace.exp (r • (-X)) - Y
  have hinner : innerC = innerR := by
    simp [innerC, innerR, hXsmul, hNegXsmul]
  calc
    (((n + 1 : ℕ) : ℂ) • innerC)
        = ((((n + 1 : ℕ) : ℝ) : ℂ) • innerC) := by norm_num
    _ = (((n + 1 : ℕ) : ℝ) • innerC) :=
      (real_smul_eq_complex_smul (((n + 1 : ℕ) : ℝ)) innerC).symm
    _ = (((n + 1 : ℕ) : ℝ) • innerR) := by rw [hinner]

/-! ### §5 — `Ad`-invariance under normality -/

/-- For `g : SU(3)` and `X ∈ su3LieSubalgebra`, the conjugate
`↑g * X * star ↑g` lies in `su3LieSubalgebra`. -/
lemma conj_mem_su3LieSubalgebra (g : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) :
    ((g : Matrix (Fin 3) (Fin 3) ℂ) * X * star (g : Matrix (Fin 3) (Fin 3) ℂ))
      ∈ su3LieSubalgebra := by
  rcases (mem_su3LieSubalgebra_iff X).mp hX with ⟨hSkew, hTr⟩
  -- Translate `conjTranspose = -·` into star formulation.
  have hSkew_star : star X = -X := by
    have : star X = X.conjTranspose := Matrix.star_eq_conjTranspose X
    rw [this, hSkew]
  refine (mem_su3LieSubalgebra_iff _).mpr ⟨?_, ?_⟩
  · -- conjTranspose (↑g * X * star ↑g) = -(↑g * X * star ↑g)
    show ((g : Matrix (Fin 3) (Fin 3) ℂ) * X * star (g : Matrix _ _ ℂ)).conjTranspose
          = -((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
    have step : star ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
              = (g : Matrix _ _ ℂ) * (-X) * star (g : Matrix _ _ ℂ) := by
      rw [star_mul, star_mul, star_star, hSkew_star]
      rw [Matrix.mul_assoc]
    -- conjTranspose = star on square matrices.
    rw [← Matrix.star_eq_conjTranspose, step]
    rw [mul_neg, neg_mul]
  · -- trace (↑g * X * star ↑g) = 0
    show ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ)).trace = 0
    rw [Matrix.trace_mul_cycle, star_mul_coe, Matrix.one_mul]
    exact hTr

/-- The exp-conjugation identity:
`exp (↑g * X * star ↑g) = ↑g * exp X * star ↑g` for `g : SU(3)`. -/
lemma exp_conj_SU3 (g : SU3) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    NormedSpace.exp ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
      = (g : Matrix _ _ ℂ) * NormedSpace.exp X * star (g : Matrix _ _ ℂ) := by
  -- Replace `star ↑g` by `(↑g)⁻¹` on both sides, then apply `Matrix.exp_conj`.
  have h_swap : star (g : Matrix (Fin 3) (Fin 3) ℂ)
              = ((g : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ := (coe_inv_eq_star g).symm
  rw [h_swap]
  exact Matrix.exp_conj _ _ (isUnit_coe g)

/-- One-parameter subgroup of the conjugate, as a matrix identity. -/
lemma oneParamSubgroup_conj_matrix (g : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    ((oneParamSubgroup
          ((↑g : Matrix (Fin 3) (Fin 3) ℂ) * X * star (↑g : Matrix (Fin 3) (Fin 3) ℂ))
        (conj_mem_su3LieSubalgebra g hX) t : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
      = (↑g : Matrix (Fin 3) (Fin 3) ℂ) *
          ((oneParamSubgroup X hX t : SU3) : Matrix (Fin 3) (Fin 3) ℂ) *
          star (↑g : Matrix (Fin 3) (Fin 3) ℂ) := by
  -- Unfold both sides to bare matrix exponentials, then use exp_conj_SU3.
  change NormedSpace.exp ((t : ℝ) •
            ((↑g : Matrix (Fin 3) (Fin 3) ℂ) * X * star (↑g : Matrix (Fin 3) (Fin 3) ℂ)))
      = (↑g : Matrix (Fin 3) (Fin 3) ℂ) * NormedSpace.exp ((t : ℝ) • X)
          * star (↑g : Matrix (Fin 3) (Fin 3) ℂ)
  have h_smul :
      (t : ℝ) • ((↑g : Matrix (Fin 3) (Fin 3) ℂ) * X * star (↑g : Matrix (Fin 3) (Fin 3) ℂ))
        = (↑g : Matrix (Fin 3) (Fin 3) ℂ) * ((t : ℝ) • X)
            * star (↑g : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h_smul, exp_conj_SU3]

/-- **`Ad`-invariance under normality.**  For `H ⊴ SU(3)`, `g : SU(3)`, and `X ∈ L(H)`,
the conjugate `↑g · X · star ↑g` lies in `L(H)`. -/
theorem ad_invariant_matrix {H : Subgroup SU3} [hN : H.Normal]
    {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ lieAlgebraOfSubgroup H) (g : SU3) :
    ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ)) ∈ lieAlgebraOfSubgroup H := by
  obtain ⟨hX_su3, hX_oneParam⟩ := hX
  have hN_closure : H.topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure H
  refine ⟨conj_mem_su3LieSubalgebra g hX_su3, ?_⟩
  intro t
  -- Identify the new oneParamSubgroup with `g * oneParamSubgroup X t * g⁻¹` in SU3.
  have h_eq : oneParamSubgroup ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
                  (conj_mem_su3LieSubalgebra g hX_su3) t
              = g * (oneParamSubgroup X hX_su3 t) * g⁻¹ := by
    apply Subtype.ext
    rw [oneParamSubgroup_conj_matrix g hX_su3 t]
    have h1 : ((g * oneParamSubgroup X hX_su3 t * g⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
              = (↑g : Matrix (Fin 3) (Fin 3) ℂ) *
                  ((oneParamSubgroup X hX_su3 t : SU3) : Matrix (Fin 3) (Fin 3) ℂ) *
                  ((↑(g⁻¹) : Matrix (Fin 3) (Fin 3) ℂ)) := by
      simp [Submonoid.coe_mul]
    rw [h1, SU3_coe_inv g]
  rw [h_eq]
  exact hN_closure.conj_mem (oneParamSubgroup X hX_su3 t) (hX_oneParam t) g

/-! ### §5.5 — Bracket closure -/

/-- If `H ⊴ SU(3)`, `Y ∈ L(H)`, and `X ∈ su(3)`, then the matrix commutator
`[X,Y] = XY - YX` is in `L(H)`.  This is the ideal-strength version of
bracket closure: the left input only needs to be in the ambient `su(3)`. -/
lemma bracket_mem_lieAlgebraOfSubgroup_of_left_su3 {H : Subgroup SU3} [H.Normal]
    {X Y : Matrix (Fin 3) (Fin 3) ℂ}
  (hX_su3 : X ∈ su3LieSubalgebra)
    (hY : Y ∈ lieAlgebraOfSubgroup H) :
    X * Y - Y * X ∈ lieAlgebraOfSubgroup H := by
  let Zseq : ℕ → Matrix (Fin 3) (Fin 3) ℂ := fun n =>
    (((n + 1 : ℕ) : ℝ) •
      (NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • X) * Y *
          NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • (-X)) - Y))
  have hZ_su3 : X * Y - Y * X ∈ su3LieSubalgebra := by
    simpa [Ring.lie_def] using su3LieSubalgebra.lie_mem hX_su3 hY.1
  have hZseq : ∀ n : ℕ, Zseq n ∈ lieAlgebraOfSubgroup H := by
    intro n
    let r : ℝ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
    let g : SU3 := oneParamSubgroup X hX_su3 r
    have hconj :
        (NormedSpace.exp (r • X) * Y * star (NormedSpace.exp (r • X)))
          ∈ lieAlgebraOfSubgroup H := by
      simpa [g, oneParamSubgroup_coe] using ad_invariant_matrix hY g
    have hstar : star (NormedSpace.exp (r • X)) = NormedSpace.exp (r • (-X)) :=
      star_exp_real_smul_of_mem_su3LieSubalgebra hX_su3 r
    have hconj' :
        (NormedSpace.exp (r • X) * Y * NormedSpace.exp (r • (-X)))
          ∈ lieAlgebraOfSubgroup H := by
      simpa [hstar] using hconj
    have hnegY : (-Y) ∈ lieAlgebraOfSubgroup H := by
      simpa using realSmul_mem_lieAlgebraOfSubgroup (-1 : ℝ) hY
    have hdiff :
        (NormedSpace.exp (r • X) * Y * NormedSpace.exp (r • (-X)) - Y)
          ∈ lieAlgebraOfSubgroup H := by
      simpa [sub_eq_add_neg] using add_mem_lieAlgebraOfSubgroup hconj' hnegY
    simpa [Zseq, r] using
      realSmul_mem_lieAlgebraOfSubgroup (((n + 1 : ℕ) : ℝ)) hdiff
  have hlim : Filter.Tendsto Zseq Filter.atTop (𝓝 (X * Y - Y * X)) := by
    simpa [Zseq] using exp_conj_real_quotient_tendsto X Y
  exact mem_lieAlgebraOfSubgroup_of_tendsto hZ_su3 hZseq hlim

/-- **Bracket closure.**  If `H ⊴ SU(3)` and `X, Y ∈ L(H)`, then the matrix
commutator `[X,Y] = XY - YX` is again in `L(H)`. -/
lemma bracket_mem_lieAlgebraOfSubgroup {H : Subgroup SU3} [H.Normal]
    {X Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ lieAlgebraOfSubgroup H)
    (hY : Y ∈ lieAlgebraOfSubgroup H) :
    X * Y - Y * X ∈ lieAlgebraOfSubgroup H :=
  bracket_mem_lieAlgebraOfSubgroup_of_left_su3 hX.1 hY

/-! ### §5.6 — Lie-ideal packaging -/

/-- The Lie ideal in `su(3)` associated to a normal subgroup `H ≤ SU(3)`.

Its carrier is the subgroup Lie algebra `L(H)`, retyped from ambient matrices
to the concrete Lie algebra `su3LieSubalgebra`. -/
noncomputable def lieIdealOfNormalSubgroup (H : Subgroup SU3) [H.Normal] :
    LieIdeal ℝ su3LieSubalgebra where
  carrier := { Z | (Z : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfSubgroup H }
  add_mem' := by
    intro X Y hX hY
    change (((X + Y : su3LieSubalgebra) : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      lieAlgebraOfSubgroup H
    simpa using add_mem_lieAlgebraOfSubgroup hX hY
  zero_mem' := by
    change (((0 : su3LieSubalgebra) : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      lieAlgebraOfSubgroup H
    simpa using zero_mem_lieAlgebraOfSubgroup H
  smul_mem' := by
    intro r X hX
    change (((r • X : su3LieSubalgebra) : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      lieAlgebraOfSubgroup H
    simpa using realSmul_mem_lieAlgebraOfSubgroup r hX
  lie_mem := by
    intro X Y hY
    change (((⁅X, Y⁆ : su3LieSubalgebra) : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      lieAlgebraOfSubgroup H
    simpa [Ring.lie_def] using
      bracket_mem_lieAlgebraOfSubgroup_of_left_su3 X.property hY

/-- The Lie ideal of a normal connected subgroup of `SU(3)`.  The connectedness
hypothesis is part of the interface expected by the normal-subgroup bridge;
normality supplies the ideal property. -/
noncomputable def lieIdealOfNormalConnectedSubgroup
    (H : Subgroup SU3) [H.Normal]
    (_hH_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)) :
    LieIdeal ℝ su3LieSubalgebra :=
  lieIdealOfNormalSubgroup H

/-- Membership in the normal-subgroup Lie ideal is membership in the
closure-based carrier, retyped to `su3LieSubalgebra`. -/
theorem mem_lieIdealOfNormalSubgroup_iff {H : Subgroup SU3} [H.Normal]
    (Z : su3LieSubalgebra) :
    Z ∈ lieIdealOfNormalSubgroup H ↔
      (Z : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfSubgroup H :=
  Iff.rfl

/-- For closed normal subgroups, the existing normal-subgroup Lie ideal has the
closed one-parameter carrier. -/
theorem mem_lieIdealOfNormalSubgroup_iff_closed_of_isClosed
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (Z : su3LieSubalgebra) :
    Z ∈ lieIdealOfNormalSubgroup H ↔
      (Z : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfClosedSubgroup H := by
  change (Z : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfSubgroup H ↔
    (Z : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfClosedSubgroup H
  rw [lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed H h_closed]

/-- Closed-carrier view of `lieIdealOfNormalConnectedSubgroup`. -/
theorem mem_lieIdealOfNormalConnectedSubgroup_iff_closed_of_isClosed
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (Z : su3LieSubalgebra) :
    Z ∈ lieIdealOfNormalConnectedSubgroup H h_connected ↔
      (Z : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfClosedSubgroup H := by
  simpa [lieIdealOfNormalConnectedSubgroup] using
    mem_lieIdealOfNormalSubgroup_iff_closed_of_isClosed (H := H) h_closed Z

/-- Closed-carrier `Ad`-invariance for closed normal subgroups, transported
from the closure-based carrier. -/
theorem ad_invariant_closed_matrix {H : Subgroup SU3} [H.Normal]
    (h_closed : IsClosed (H : Set SU3))
  {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ lieAlgebraOfClosedSubgroup H) (g : SU3) :
  ((g : Matrix (Fin 3) (Fin 3) ℂ) * X *
    star (g : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      lieAlgebraOfClosedSubgroup H := by
  have hX_open : X ∈ lieAlgebraOfSubgroup H := by
    rw [lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed H h_closed]
    exact hX
  have hAd_open := ad_invariant_matrix hX_open g
  rwa [lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed H h_closed]
    at hAd_open

/-- A nonzero closed-carrier element gives a nonzero normal-subgroup Lie ideal. -/
theorem lieIdealOfNormalSubgroup_ne_bot_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
  (hX_mem : (X : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfClosedSubgroup H) :
    lieIdealOfNormalSubgroup H ≠ ⊥ := by
  intro hbot
  have hXI : X ∈ lieIdealOfNormalSubgroup H := by
    exact (mem_lieIdealOfNormalSubgroup_iff_closed_of_isClosed
      (H := H) h_closed X).mpr hX_mem
  have hX_bot : X ∈ (⊥ : LieIdeal ℝ SU3LieAlgebraModel) := by
    simpa [hbot] using hXI
  exact hX_ne ((LieSubmodule.mem_bot X).mp hX_bot)

/-- A nonzero closed-carrier element forces the normal-subgroup Lie ideal to be
all of `su(3)`, by simplicity of `SU3LieAlgebraModel`. -/
theorem lieIdealOfNormalSubgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
  (hX_mem : (X : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfClosedSubgroup H) :
    lieIdealOfNormalSubgroup H = ⊤ := by
  have h_ne_bot : lieIdealOfNormalSubgroup H ≠ ⊥ :=
    lieIdealOfNormalSubgroup_ne_bot_of_nonzero_closed_carrier
      (H := H) h_closed hX_ne hX_mem
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top
      (I := lieIdealOfNormalSubgroup H) with hbot | htop
  · exact False.elim (h_ne_bot hbot)
  · exact htop

/-- Connected-wrapper version of the nonzero-carrier top Lie-ideal bridge. -/
theorem lieIdealOfNormalConnectedSubgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
  (hX_mem : (X : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfClosedSubgroup H) :
    lieIdealOfNormalConnectedSubgroup H h_connected = ⊤ := by
  simpa [lieIdealOfNormalConnectedSubgroup] using
    lieIdealOfNormalSubgroup_eq_top_of_nonzero_closed_carrier
      (H := H) h_closed hX_ne hX_mem

/-! ### §6 — Closure support for normal connected subgroups -/

/-- Convert the project-local connectedness predicate to Mathlib's `IsConnected`. -/
theorem mathlib_isConnected_of_millennium {X : Type} [TopologicalSpace X]
    {S : Set X} (hS : MillenniumYangMillsDefs.IsConnected S) :
    _root_.IsConnected S := by
  refine ⟨hS.1, ?_⟩
  intro U V hU hV hsub hSU hSV
  have hSU_ne : S ∩ U ≠ ∅ := hSU.ne_empty
  have hSV_ne : S ∩ V ≠ ∅ := hSV.ne_empty
  have hSUV_ne : S ∩ U ∩ V ≠ ∅ := hS.2 U V hU hV hsub hSU_ne hSV_ne
  rcases Set.nonempty_iff_ne_empty.mpr hSUV_ne with ⟨x, hx⟩
  rcases hx with ⟨⟨hxS, hxU⟩, hxV⟩
  exact ⟨x, hxS, hxU, hxV⟩

/-- Convert Mathlib's `IsConnected` to the project-local connectedness predicate. -/
theorem millennium_isConnected_of_mathlib {X : Type} [TopologicalSpace X]
    {S : Set X} (hS : _root_.IsConnected S) :
    MillenniumYangMillsDefs.IsConnected S := by
  refine ⟨hS.1, ?_⟩
  intro U V hU hV hsub hSU_ne hSV_ne
  have hSU : (S ∩ U).Nonempty := Set.nonempty_iff_ne_empty.mpr hSU_ne
  have hSV : (S ∩ V).Nonempty := Set.nonempty_iff_ne_empty.mpr hSV_ne
  have hSUV : (S ∩ (U ∩ V)).Nonempty := hS.2 U V hU hV hsub hSU hSV
  exact Set.nonempty_iff_ne_empty.mp <| by
    rcases hSUV with ⟨x, hxS, hxU, hxV⟩
    exact ⟨x, ⟨⟨hxS, hxU⟩, hxV⟩⟩

/-- The topological closure of a project-connected subgroup is project-connected. -/
theorem topologicalClosure_connected_of_connected {H : Subgroup SU3}
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)) :
    MillenniumYangMillsDefs.IsConnected (H.topologicalClosure : Set SU3) := by
  have h_math : _root_.IsConnected (H : Set SU3) :=
    mathlib_isConnected_of_millennium h_connected
  have h_closure : _root_.IsConnected (closure (H : Set SU3)) := h_math.closure
  exact millennium_isConnected_of_mathlib <| by
    simpa [Subgroup.topologicalClosure_coe] using h_closure

/-- The closure of a normal connected subgroup is closed, normal, and connected.

This records the exact Mathlib-supported closure route. It does not say that
`H` itself is closed. -/
theorem topologicalClosure_closed_normal_connected {H : Subgroup SU3} [H.Normal]
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)) :
    IsClosed (H.topologicalClosure : Set SU3) ∧
      (H.topologicalClosure).Normal ∧
      MillenniumYangMillsDefs.IsConnected (H.topologicalClosure : Set SU3) := by
  exact ⟨Subgroup.isClosed_topologicalClosure H,
    Subgroup.is_normal_topologicalClosure H,
    topologicalClosure_connected_of_connected h_connected⟩

/-- SU(3) is compact as a topological space; equivalently, its whole carrier is compact. -/
theorem su3_isCompact_univ : IsCompact (Set.univ : Set SU3) :=
  CompactSpace.isCompact_univ

/-! ### §7 — Local exponential and compact unit sphere support -/

abbrev SU3Matrix := Matrix (Fin 3) (Fin 3) ℂ

noncomputable instance instNormedSpaceSU3LieAlgebraModel : NormedSpace ℝ SU3LieAlgebraModel where
  norm_smul_le r X := by
    simpa using (norm_smul_le (r : ℂ) (X : SU3Matrix))

/-- The ambient matrix exponential has invertible strict derivative at `0`. -/
lemma ambient_exp_hasStrictFDerivAt_zero :
    HasStrictFDerivAt (fun X : SU3Matrix => NormedSpace.exp X)
      ((ContinuousLinearEquiv.refl ℝ SU3Matrix : SU3Matrix ≃L[ℝ] SU3Matrix) :
        SU3Matrix →L[ℝ] SU3Matrix) 0 := by
  exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := SU3Matrix)

/-- The local chart supplied by the inverse function theorem for ambient matrix exp at `0`. -/
noncomputable def ambientExpLocalChart : OpenPartialHomeomorph SU3Matrix SU3Matrix :=
  ambient_exp_hasStrictFDerivAt_zero.toOpenPartialHomeomorph
    (fun X : SU3Matrix => NormedSpace.exp X)

/-- The local inverse to ambient matrix exp near `1`. -/
noncomputable def ambientExpLocalInverse : SU3Matrix → SU3Matrix :=
  ambient_exp_hasStrictFDerivAt_zero.localInverse
    (fun X : SU3Matrix => NormedSpace.exp X) (ContinuousLinearEquiv.refl ℝ SU3Matrix) 0

lemma ambient_exp_eventually_left_inverse :
    ∀ᶠ X in 𝓝 (0 : SU3Matrix), ambientExpLocalInverse (NormedSpace.exp X) = X := by
  simpa [ambientExpLocalInverse] using
    ambient_exp_hasStrictFDerivAt_zero.eventually_left_inverse

lemma zero_mem_ambientExpLocalChart_source :
    (0 : SU3Matrix) ∈ ambientExpLocalChart.source := by
  simpa [ambientExpLocalChart] using
    ambient_exp_hasStrictFDerivAt_zero.mem_toOpenPartialHomeomorph_source

lemma ambientExpLocalChart_open_source : IsOpen ambientExpLocalChart.source :=
  ambientExpLocalChart.open_source

lemma ambient_exp_injOn_source :
    Set.InjOn (fun X : SU3Matrix => NormedSpace.exp X) ambientExpLocalChart.source := by
  simpa [ambientExpLocalChart] using ambientExpLocalChart.injOn

lemma one_mem_ambientExpLocalChart_target :
    (1 : SU3Matrix) ∈ ambientExpLocalChart.target := by
  simpa [ambientExpLocalChart, NormedSpace.exp_zero] using
    ambient_exp_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target

lemma seq_matrix_tendsto_one
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => ((seq n : SU3) : SU3Matrix))
      Filter.atTop (nhds (1 : SU3Matrix)) := by
  have hcoe : Filter.Tendsto (fun n => ((seq n : SU3) : SU3Matrix))
      Filter.atTop (nhds (((1 : SU3) : SU3Matrix))) :=
    (continuous_subtype_val.tendsto (1 : SU3)).comp hseq_lim
  simpa using hcoe

lemma eventually_seq_matrix_mem_ambientExp_target
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      ((seq n : SU3) : SU3Matrix) ∈ ambientExpLocalChart.target := by
  exact (seq_matrix_tendsto_one seq hseq_lim).eventually
    (ambientExpLocalChart.open_target.mem_nhds one_mem_ambientExpLocalChart_target)

lemma ambient_inverse_mem_source_of_target
    {Y : SU3Matrix} (hY : Y ∈ ambientExpLocalChart.target) :
    ambientExpLocalInverse Y ∈ ambientExpLocalChart.source := by
  have hsource : ambientExpLocalChart.symm Y ∈ ambientExpLocalChart.symm.target :=
    ambientExpLocalChart.symm.map_source hY
  change ambientExpLocalChart.symm Y ∈ ambientExpLocalChart.source
  simpa using hsource

lemma eventually_ambient_inverse_mem_source
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) ∈ ambientExpLocalChart.source := by
  exact (eventually_seq_matrix_mem_ambientExp_target seq hseq_lim).mono
    (fun _n hn => ambient_inverse_mem_source_of_target hn)

lemma ambient_inverse_seq_tendsto_zero
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n => ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))
      Filter.atTop (nhds (0 : SU3Matrix)) := by
  have hinv : Filter.Tendsto ambientExpLocalInverse
      (nhds (1 : SU3Matrix)) (nhds (0 : SU3Matrix)) := by
    simpa [ambientExpLocalInverse, NormedSpace.exp_zero] using
      ambient_exp_hasStrictFDerivAt_zero.localInverse_tendsto
  exact hinv.comp (seq_matrix_tendsto_one seq hseq_lim)

lemma eventually_star_ambient_inverse_mem_source
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      star (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) ∈
        ambientExpLocalChart.source := by
  have hstar_tendsto : Filter.Tendsto
      (fun n => star (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))))
      Filter.atTop (nhds (0 : SU3Matrix)) := by
    simpa [Function.comp_def] using
      (continuous_star.tendsto (0 : SU3Matrix)).comp
        (ambient_inverse_seq_tendsto_zero seq hseq_lim)
  exact hstar_tendsto.eventually
    (ambientExpLocalChart_open_source.mem_nhds zero_mem_ambientExpLocalChart_source)

lemma eventually_neg_ambient_inverse_mem_source
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      -ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) ∈
        ambientExpLocalChart.source := by
  have hneg_tendsto : Filter.Tendsto
      (fun n => -ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))
      Filter.atTop (nhds (0 : SU3Matrix)) := by
    simpa [Function.comp_def] using
      (continuous_neg.tendsto (0 : SU3Matrix)).comp
        (ambient_inverse_seq_tendsto_zero seq hseq_lim)
  exact hneg_tendsto.eventually
    (ambientExpLocalChart_open_source.mem_nhds zero_mem_ambientExpLocalChart_source)

lemma eventually_exp_ambient_inverse_seq_eq_seq_matrix
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      NormedSpace.exp (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) =
        ((seq n : SU3) : SU3Matrix) := by
  have hright : ∀ᶠ Y in nhds (1 : SU3Matrix),
      NormedSpace.exp (ambientExpLocalInverse Y) = Y := by
    simpa [ambientExpLocalInverse, NormedSpace.exp_zero] using
      ambient_exp_hasStrictFDerivAt_zero.eventually_right_inverse
  exact (seq_matrix_tendsto_one seq hseq_lim).eventually hright

lemma exp_star_eq_exp_neg_of_exp_eq_su3
    (g : SU3) (Z : SU3Matrix)
    (hZ : NormedSpace.exp Z = (g : SU3Matrix)) :
    NormedSpace.exp (star Z) = NormedSpace.exp (-Z) := by
  calc
    NormedSpace.exp (star Z)
        = star (NormedSpace.exp Z) := by
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.exp_conjTranspose (A := Z))
    _ = star (g : SU3Matrix) := by rw [hZ]
    _ = ((g : SU3Matrix))⁻¹ := (coe_inv_eq_star g).symm
    _ = (NormedSpace.exp Z)⁻¹ := by rw [hZ]
    _ = NormedSpace.exp (-Z) := (Matrix.exp_neg Z).symm

lemma eventually_ambientLocalLog_skew_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      star (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) =
        -ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) := by
  filter_upwards
    [eventually_star_ambient_inverse_mem_source seq hseq_lim,
     eventually_neg_ambient_inverse_mem_source seq hseq_lim,
     eventually_exp_ambient_inverse_seq_eq_seq_matrix seq hseq_lim]
    with n hstar_source hneg_source hExp
  exact ambient_exp_injOn_source hstar_source hneg_source
    (exp_star_eq_exp_neg_of_exp_eq_su3 (seq n)
      (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) hExp)

lemma det_exp_eq_exp_trace_of_skew
    (X : SU3Matrix) (hSkew : star X = -X) :
    (NormedSpace.exp X).det = NormedSpace.exp X.trace := by
  have hSkew' : Xᴴ = -X := by
    simpa [Matrix.star_eq_conjTranspose] using hSkew
  have hH : (-Complex.I • X).IsHermitian :=
    SU3ExponentialMap.negI_smul_isHermitian_of_skew X hSkew'
  rw [SU3ExponentialMap.exp_X_conj X hH]
  rw [SU3ExponentialMap.exp_diag_X X hH]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUU :
      (SU3ExponentialMap.specU X hH).det *
        (star hH.eigenvectorUnitary : SU3Matrix).det = 1 := by
    rw [← Matrix.det_mul, SU3ExponentialMap.specU_mul_star X hH, Matrix.det_one]
  rw [show
        (SU3ExponentialMap.specU X hH).det *
          (∏ i : Fin 3, NormedSpace.exp (Complex.I *
            (SU3ExponentialMap.specEigs X hH i : ℂ))) *
          (star hH.eigenvectorUnitary : SU3Matrix).det
        = ((SU3ExponentialMap.specU X hH).det *
            (star hH.eigenvectorUnitary : SU3Matrix).det) *
          (∏ i : Fin 3, NormedSpace.exp (Complex.I *
            (SU3ExponentialMap.specEigs X hH i : ℂ))) from by ring]
  rw [hUU, one_mul]
  rw [SU3ExponentialMap.prod_exp_eq_exp_sum,
      SU3ExponentialMap.sum_smul_eq_smul_sum]
  have hTrace :
      X.trace = Complex.I *
        (∑ i : Fin 3, (SU3ExponentialMap.specEigs X hH i : ℂ)) := by
    have hSpec := SU3ExponentialMap.trace_negI_smul_eq_sum_eigen X hH
    have hTraceS : (-Complex.I • X).trace = -Complex.I * X.trace := by
      rw [Matrix.trace_smul]
      ring
    rw [hTraceS] at hSpec
    have hRecover : Complex.I * (-Complex.I * X.trace) = X.trace := by
      calc
        Complex.I * (-Complex.I * X.trace) = (Complex.I * -Complex.I) * X.trace := by ring
        _ = 1 * X.trace := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        _ = X.trace := by rw [one_mul]
    calc
      X.trace = Complex.I * (-Complex.I * X.trace) := hRecover.symm
      _ = Complex.I *
          (∑ i : Fin 3, (SU3ExponentialMap.specEigs X hH i : ℂ)) := by rw [hSpec]
  rw [hTrace]

lemma exp_trace_eq_one_of_exp_eq_su3
    (g : SU3) (Z : SU3Matrix)
    (hSkew : star Z = -Z)
    (hZ : NormedSpace.exp Z = (g : SU3Matrix)) :
    NormedSpace.exp Z.trace = 1 := by
  have hdetTrace := det_exp_eq_exp_trace_of_skew Z hSkew
  have hdetG : (g : SU3Matrix).det = 1 := SU3Connected.SU3.det_eq_one g
  rw [hZ, hdetG] at hdetTrace
  exact hdetTrace.symm

lemma complex_exp_eq_one_of_normed_exp_eq_one {z : ℂ}
    (hz : NormedSpace.exp z = 1) : Complex.exp z = 1 := by
  rwa [Complex.exp_eq_exp_ℂ]

lemma complex_exp_eq_one_near_zero {z : ℂ}
    (hzExp : NormedSpace.exp z = 1)
    (hzImLower : -Real.pi < z.im)
    (hzImUpper : z.im ≤ Real.pi) :
    z = 0 := by
  have hzExpC : Complex.exp z = Complex.exp 0 := by
    rw [Complex.exp_zero]
    exact complex_exp_eq_one_of_normed_exp_eq_one hzExp
  have hzeroLower : -Real.pi < (0 : ℂ).im := by
    simp
    linarith [Real.pi_pos]
  have hzeroUpper : (0 : ℂ).im ≤ Real.pi := by
    simp
    linarith [Real.pi_pos]
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
    hzImLower hzImUpper hzeroLower hzeroUpper hzExpC

lemma trace_ambient_inverse_seq_tendsto_zero
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n => Matrix.trace (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))))
      Filter.atTop (nhds (0 : ℂ)) := by
  have hcont : Continuous fun X : SU3Matrix => Matrix.trace X := by
    simpa using (continuous_id.matrix_trace : Continuous fun X : SU3Matrix => Matrix.trace X)
  simpa [Function.comp_def] using hcont.tendsto (0 : SU3Matrix) |>.comp
    (ambient_inverse_seq_tendsto_zero seq hseq_lim)

lemma eventually_trace_im_in_exp_strip_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      -Real.pi < (Matrix.trace
        (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))).im ∧
      (Matrix.trace
        (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))).im ≤ Real.pi := by
  have him_tendsto : Filter.Tendsto
      (fun n => (Matrix.trace
        (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))).im)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa [Function.comp_def] using (continuous_im.tendsto (0 : ℂ)).comp
      (trace_ambient_inverse_seq_tendsto_zero seq hseq_lim)
  exact (him_tendsto.eventually
    (isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).mono
    (fun _ hn => ⟨hn.1, hn.2.le⟩)

lemma eventually_ambientLocalLog_trace_zero_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      Matrix.trace (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) = 0 := by
  filter_upwards
    [eventually_ambientLocalLog_skew_of_seq seq hseq_lim,
     eventually_exp_ambient_inverse_seq_eq_seq_matrix seq hseq_lim,
     eventually_trace_im_in_exp_strip_of_seq seq hseq_lim]
    with n hSkew hExp hStrip
  exact complex_exp_eq_one_near_zero
    (exp_trace_eq_one_of_exp_eq_su3 (seq n)
      (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) hSkew hExp)
    hStrip.1 hStrip.2

lemma eventually_ambientLocalLog_mem_su3LieSubalgebra_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) ∈ su3LieSubalgebra := by
  filter_upwards
    [eventually_ambientLocalLog_skew_of_seq seq hseq_lim,
     eventually_ambientLocalLog_trace_zero_of_seq seq hseq_lim]
    with n hSkew hTrace
  exact (mem_su3LieSubalgebra_iff _).mpr
    ⟨by simpa [Matrix.star_eq_conjTranspose] using hSkew, hTrace⟩

/-- The one-parameter exponential map at time `1`, typed on the concrete `su(3)` model. -/
noncomputable def localExpToSU3 (X : SU3LieAlgebraModel) : SU3 :=
  oneParamSubgroup (X : SU3Matrix) X.property 1

/-- The source neighborhood in `su(3)` inherited from the ambient local exp chart. -/
def su3LieExpSource : Set SU3LieAlgebraModel :=
  { X | (X : SU3Matrix) ∈ ambientExpLocalChart.source }

lemma zero_mem_su3LieExpSource : (0 : SU3LieAlgebraModel) ∈ su3LieExpSource := by
  simpa [su3LieExpSource] using zero_mem_ambientExpLocalChart_source

lemma su3LieExpSource_mem_nhds_zero : su3LieExpSource ∈ 𝓝 (0 : SU3LieAlgebraModel) := by
  change Subtype.val ⁻¹' ambientExpLocalChart.source ∈ 𝓝 (0 : SU3LieAlgebraModel)
  exact continuous_subtype_val.continuousAt
    (ambientExpLocalChart_open_source.mem_nhds zero_mem_ambientExpLocalChart_source)

lemma localExpToSU3_injOn_su3LieExpSource : Set.InjOn localExpToSU3 su3LieExpSource := by
  intro X hX Y hY hXY
  apply Subtype.ext
  have hmat : NormedSpace.exp (X : SU3Matrix) = NormedSpace.exp (Y : SU3Matrix) := by
    have hval := congrArg Subtype.val hXY
    simpa [localExpToSU3, oneParamSubgroup] using hval
  exact ambient_exp_injOn_source hX hY hmat

lemma su3LieAlgebraModel_properSpace : ProperSpace SU3LieAlgebraModel := by
  exact FiniteDimensional.proper ℝ SU3LieAlgebraModel

lemma su3LieAlgebraModel_unitSphere_compact :
    IsCompact (Metric.sphere (0 : SU3LieAlgebraModel) 1) := by
  haveI : ProperSpace SU3LieAlgebraModel := su3LieAlgebraModel_properSpace
  exact isCompact_sphere (0 : SU3LieAlgebraModel) 1

lemma su3LieAlgebraModel_unit_norm_set_eq_sphere :
    { X : SU3LieAlgebraModel | ‖X‖ = (1 : ℝ) } =
      Metric.sphere (0 : SU3LieAlgebraModel) 1 := by
  ext X
  simp [Metric.sphere, dist_eq_norm]

lemma su3LieAlgebraModel_unit_norm_set_compact :
    IsCompact { X : SU3LieAlgebraModel | ‖X‖ = (1 : ℝ) } := by
  rw [su3LieAlgebraModel_unit_norm_set_eq_sphere]
  exact su3LieAlgebraModel_unitSphere_compact

lemma unit_norm_sequence_has_convergent_subsequence
    (Y : ℕ → SU3LieAlgebraModel)
    (hY : ∀ n, ‖Y n‖ = (1 : ℝ)) :
    ∃ X : SU3LieAlgebraModel,
      ‖X‖ = (1 : ℝ) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun k => Y (φ k)) Filter.atTop (nhds X) := by
  obtain ⟨X, hX, φ, hφ, hlim⟩ :=
    su3LieAlgebraModel_unit_norm_set_compact.tendsto_subseq
      (x := Y) (fun n => hY n)
  exact ⟨X, hX, φ, hφ, hlim⟩

lemma unit_norm_limit_ne_zero
    {X : SU3LieAlgebraModel} (hX : ‖X‖ = (1 : ℝ)) : X ≠ 0 := by
  intro hzero
  have : ‖X‖ = (0 : ℝ) := by simp [hzero]
  linarith

lemma norm_inv_norm_smul_eq_one
    {X : SU3LieAlgebraModel} (hX : X ≠ 0) :
    ‖(‖X‖⁻¹ : ℝ) • X‖ = (1 : ℝ) := by
  have hnorm_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
  exact inv_mul_cancel₀ hnorm_pos.ne'

/-! ### §7.5 — Bottom-branch arithmetic support -/

/-- Integer multiples of a positive real `b` can approximate `t` from below
with error at most `b`, using the floor of `t / b`. -/
lemma floor_mul_error_bound (t b : ℝ) (hb : 0 < b) :
    |((⌊t / b⌋ : ℤ) : ℝ) * b - t| ≤ b := by
  have hfloor : ((⌊t / b⌋ : ℤ) : ℝ) ≤ t / b := Int.floor_le (t / b)
  have hlt : t / b < ((⌊t / b⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (t / b)
  have hnonneg : 0 ≤ t - ((⌊t / b⌋ : ℤ) : ℝ) * b := by
    have hmul := mul_le_mul_of_nonneg_right hfloor hb.le
    have hle : ((⌊t / b⌋ : ℤ) : ℝ) * b ≤ t := by
      simpa [div_mul_cancel₀ t hb.ne'] using hmul
    linarith
  have hle_bound : t - ((⌊t / b⌋ : ℤ) : ℝ) * b ≤ b := by
    have hmul := mul_lt_mul_of_pos_right hlt hb
    have hlt' : t < (((⌊t / b⌋ : ℤ) : ℝ) + 1) * b := by
      simpa [div_mul_cancel₀ t hb.ne'] using hmul
    linarith
  calc
    |((⌊t / b⌋ : ℤ) : ℝ) * b - t| = |t - ((⌊t / b⌋ : ℤ) : ℝ) * b| :=
      abs_sub_comm _ _
    _ = t - ((⌊t / b⌋ : ℤ) : ℝ) * b := abs_of_nonneg hnonneg
    _ ≤ b := hle_bound

theorem exists_int_multiples_tendsto
    (t : ℝ) (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop (𝓝 0))
    (ha_pos : ∀ n, 0 < a n) :
    ∃ m : ℕ → ℤ,
      Filter.Tendsto (fun n => (m n : ℝ) * a n) Filter.atTop (𝓝 t) := by
  refine ⟨fun n => ⌊t / a n⌋, ?_⟩
  have hbound : ∀ n,
      |(((⌊t / a n⌋ : ℤ) : ℝ) * a n) - t| ≤ a n := by
    intro n
    exact floor_mul_error_bound t (a n) (ha_pos n)
  have habs_tendsto :
      Filter.Tendsto (fun n => |(((⌊t / a n⌋ : ℤ) : ℝ) * a n) - t|)
        Filter.atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun n => abs_nonneg _)
      hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_tendsto

lemma matrix_exp_intCast_smul_eq_zpow
    (X : Matrix (Fin 3) (Fin 3) ℂ) (m : ℤ) :
    NormedSpace.exp ((m : ℝ) • X) = NormedSpace.exp X ^ m := by
  rw [Int.cast_smul_eq_zsmul ℝ m X]
  exact Matrix.exp_zsmul m X

lemma oneParamSubgroup_natCast_eq_pow
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra) (n : ℕ) :
    oneParamSubgroup X hX (n : ℝ) = (oneParamSubgroup X hX 1) ^ n := by
  apply Subtype.ext
  change NormedSpace.exp ((n : ℝ) • X) =
    (((oneParamSubgroup X hX 1 : SU3) ^ n : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
  have hcoe :
      (((oneParamSubgroup X hX 1 : SU3) ^ n : SU3) : Matrix (Fin 3) (Fin 3) ℂ) =
        ((oneParamSubgroup X hX 1 : SU3) : Matrix (Fin 3) (Fin 3) ℂ) ^ n := by
    exact SubmonoidClass.coe_pow (oneParamSubgroup X hX 1) n
  rw [hcoe]
  change NormedSpace.exp ((n : ℝ) • X) = NormedSpace.exp ((1 : ℝ) • X) ^ n
  rw [Nat.cast_smul_eq_nsmul ℝ n X]
  rw [Matrix.exp_nsmul]
  simp

lemma oneParamSubgroup_neg_eq_inv
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    oneParamSubgroup X hX (-t) = (oneParamSubgroup X hX t)⁻¹ := by
  apply Subtype.ext
  change NormedSpace.exp ((-t : ℝ) • X) =
    (((oneParamSubgroup X hX t : SU3)⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
  rw [SU3_coe_inv]
  rw [oneParamSubgroup_coe]
  rw [star_exp_real_smul_of_mem_su3LieSubalgebra hX t]
  congr 1
  rw [smul_neg, neg_smul]

lemma oneParamSubgroup_intCast_eq_zpow
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra) (m : ℤ) :
    oneParamSubgroup X hX (m : ℝ) = (oneParamSubgroup X hX 1) ^ m := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]
    exact oneParamSubgroup_natCast_eq_pow X hX n
  · rw [Int.cast_neg, _root_.zpow_neg, zpow_natCast]
    have hneg := oneParamSubgroup_neg_eq_inv X hX (n : ℝ)
    have hpow := oneParamSubgroup_natCast_eq_pow X hX n
    simpa [hpow] using hneg

theorem oneParamSubgroup_intCast_mem_of_unit_time_mem
    (H : Subgroup SU3) (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra)
    (hunit : oneParamSubgroup X hX 1 ∈ H) (m : ℤ) :
    oneParamSubgroup X hX (m : ℝ) ∈ H := by
  rw [oneParamSubgroup_intCast_eq_zpow]
  exact H.zpow_mem hunit m

theorem lieAlgebra_element_of_accumulating_seq
    {H : Subgroup SU3} (hH_closed : IsClosed (H : Set SU3))
    (seq : ℕ → SU3) (hseq_mem : ∀ n, seq n ∈ H)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1))
    (hseq_ne : ∀ n, seq n ≠ 1) :
    ∃ X : SU3LieAlgebraModel, X ≠ 0 ∧
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H := by
  let rawZ : ℕ → SU3Matrix := fun n =>
    ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))
  have hGood : ∀ᶠ n in Filter.atTop,
      rawZ n ∈ su3LieSubalgebra ∧
        NormedSpace.exp (rawZ n) = ((seq n : SU3) : SU3Matrix) :=
    (eventually_ambientLocalLog_mem_su3LieSubalgebra_of_seq seq hseq_lim).and
      (eventually_exp_ambient_inverse_seq_eq_seq_matrix seq hseq_lim)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hGood
  let Z : ℕ → SU3Matrix := fun k => rawZ (k + N)
  have hZ_su3 : ∀ k, Z k ∈ su3LieSubalgebra := by
    intro k
    exact (hN (k + N) (Nat.le_add_left N k)).1
  have hZ_exp : ∀ k,
      NormedSpace.exp (Z k) = ((seq (k + N) : SU3) : SU3Matrix) := by
    intro k
    exact (hN (k + N) (Nat.le_add_left N k)).2
  have hZ_ne : ∀ k, Z k ≠ 0 := by
    intro k hzero
    have hmat : ((seq (k + N) : SU3) : SU3Matrix) = 1 := by
      rw [← hZ_exp k, hzero, NormedSpace.exp_zero]
    exact hseq_ne (k + N) (Subtype.ext hmat)
  have hZ_tendsto_zero : Filter.Tendsto Z Filter.atTop (nhds (0 : SU3Matrix)) := by
    simpa [Z, rawZ, Function.comp_def] using
      (ambient_inverse_seq_tendsto_zero seq hseq_lim).comp (Filter.tendsto_add_atTop_nat N)
  let Zmodel : ℕ → SU3LieAlgebraModel := fun k => ⟨Z k, hZ_su3 k⟩
  have hZmodel_ne : ∀ k, Zmodel k ≠ 0 := by
    intro k hzero
    apply hZ_ne k
    simpa [Zmodel] using congrArg Subtype.val hzero
  have hZmodel_tendsto_zero :
      Filter.Tendsto Zmodel Filter.atTop (nhds (0 : SU3LieAlgebraModel)) := by
    apply tendsto_subtype_rng.mpr
    simpa [Zmodel] using hZ_tendsto_zero
  let Y : ℕ → SU3LieAlgebraModel := fun k => (‖Zmodel k‖⁻¹ : ℝ) • Zmodel k
  have hYnorm : ∀ k, ‖Y k‖ = (1 : ℝ) := by
    intro k
    exact norm_inv_norm_smul_eq_one (hZmodel_ne k)
  obtain ⟨X, hXnorm, φ, hφ, hYlim⟩ :=
    unit_norm_sequence_has_convergent_subsequence Y hYnorm
  refine ⟨X, unit_norm_limit_ne_zero hXnorm, ?_⟩
  refine ⟨X.property, ?_⟩
  intro t
  let b : ℕ → ℝ := fun k => ‖Zmodel k‖
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) := by
    simpa [b, Function.comp_def] using (continuous_norm.tendsto (0 : SU3LieAlgebraModel)).comp
      hZmodel_tendsto_zero
  have hbφ_tendsto :
      Filter.Tendsto (fun k => b (φ k)) Filter.atTop (nhds (0 : ℝ)) :=
    hb_tendsto.comp hφ.tendsto_atTop
  have hbφ_pos : ∀ k, 0 < b (φ k) := by
    intro k
    exact norm_pos_iff.mpr (hZmodel_ne (φ k))
  obtain ⟨mseq, hmseq⟩ := exists_int_multiples_tendsto t (fun k => b (φ k))
    hbφ_tendsto hbφ_pos
  let a : ℕ → ℝ := fun k => (mseq k : ℝ) * b (φ k)
  let xseq : ℕ → SU3 := fun k =>
    oneParamSubgroup (Y (φ k) : SU3Matrix) (Y (φ k)).property (a k)
  have hxseq_mem : ∀ k, xseq k ∈ H := by
    intro k
    let j : ℕ := φ k
    have hunit : oneParamSubgroup (Zmodel j : SU3Matrix) (Zmodel j).property 1 ∈ H := by
      have hEq : oneParamSubgroup (Zmodel j : SU3Matrix) (Zmodel j).property 1 =
          seq (j + N) := by
        apply Subtype.ext
        simpa [oneParamSubgroup_coe, one_smul, Zmodel, Z, rawZ, j] using hZ_exp j
      simpa [hEq] using hseq_mem (j + N)
    have hInt : oneParamSubgroup (Zmodel j : SU3Matrix) (Zmodel j).property (mseq k : ℝ) ∈ H :=
      oneParamSubgroup_intCast_mem_of_unit_time_mem H (Zmodel j : SU3Matrix)
        (Zmodel j).property hunit (mseq k)
    have hEq : xseq k =
        oneParamSubgroup (Zmodel j : SU3Matrix) (Zmodel j).property (mseq k : ℝ) := by
      apply Subtype.ext
      show NormedSpace.exp (a k • (Y (φ k) : SU3Matrix)) =
        NormedSpace.exp ((mseq k : ℝ) • (Zmodel j : SU3Matrix))
      have hj : φ k = j := rfl
      have hb_ne : b j ≠ 0 := (norm_pos_iff.mpr (hZmodel_ne j)).ne'
      have hcoef : a k * ‖Zmodel j‖⁻¹ = (mseq k : ℝ) := by
        calc
          a k * ‖Zmodel j‖⁻¹ = ((mseq k : ℝ) * b (φ k)) * ‖Zmodel j‖⁻¹ := by rfl
          _ = ((mseq k : ℝ) * b j) * ‖Zmodel j‖⁻¹ := by rw [hj]
          _ = ((mseq k : ℝ) * ‖Zmodel j‖) * ‖Zmodel j‖⁻¹ := by rfl
          _ = (mseq k : ℝ) * (‖Zmodel j‖ * ‖Zmodel j‖⁻¹) := by ring
          _ = (mseq k : ℝ) * 1 := by rw [mul_inv_cancel₀ hb_ne]
          _ = (mseq k : ℝ) := by rw [mul_one]
      have hsmul_eq : a k • (Y (φ k) : SU3Matrix) =
          (mseq k : ℝ) • (Zmodel j : SU3Matrix) := by
        calc
          a k • (Y (φ k) : SU3Matrix)
              = a k • ((‖Zmodel j‖⁻¹ : ℝ) • (Zmodel j : SU3Matrix)) := by
                  simp [Y, j]
          _ = (a k * ‖Zmodel j‖⁻¹ : ℝ) • (Zmodel j : SU3Matrix) := by
                  rw [smul_smul]
          _ = (mseq k : ℝ) • (Zmodel j : SU3Matrix) := by rw [hcoef]
      rw [hsmul_eq]
    rw [hEq]
    exact hInt
  have hYmat_lim : Filter.Tendsto (fun k => (Y (φ k) : SU3Matrix))
      Filter.atTop (nhds (X : SU3Matrix)) :=
    (continuous_subtype_val.tendsto X).comp hYlim
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds t) := by
    simpa [a] using hmseq
  have hsmul_lim : Filter.Tendsto
      (fun k => (a k : ℝ) • (Y (φ k) : SU3Matrix))
      Filter.atTop (nhds ((t : ℝ) • (X : SU3Matrix))) :=
    by
      have haC_lim : Filter.Tendsto (fun k => (a k : ℂ)) Filter.atTop (nhds (t : ℂ)) :=
        (Complex.continuous_ofReal.tendsto t).comp ha_lim
      exact haC_lim.smul hYmat_lim
  have hexp_lim : Filter.Tendsto
      (fun k => NormedSpace.exp ((a k : ℝ) • (Y (φ k) : SU3Matrix)))
      Filter.atTop (nhds (NormedSpace.exp ((t : ℝ) • (X : SU3Matrix)))) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) ((t : ℝ) • (X : SU3Matrix))).continuousAt.tendsto.comp
      hsmul_lim
  have hxseq_lim : Filter.Tendsto xseq Filter.atTop
      (nhds (oneParamSubgroup (X : SU3Matrix) X.property t)) := by
    apply tendsto_subtype_rng.mpr
    simpa [xseq, oneParamSubgroup_coe, a] using hexp_lim
  exact hH_closed.mem_of_tendsto hxseq_lim
    (Filter.Eventually.of_forall hxseq_mem)

/-! ### §8 — Bottom topology support -/

/-- A connected discrete subgroup is trivial.

This isolates the purely topological end of the bottom reflection branch: once
Lie theory supplies discreteness of a closed subgroup with zero infinitesimal
carrier, connectedness collapses the subgroup to `⊥`. -/
theorem subgroup_eq_bot_of_isConnected_of_discrete {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G)
    (h_connected : _root_.IsConnected (H : Set G))
    (h_discrete : DiscreteTopology H) :
    H = ⊥ := by
  haveI : PreconnectedSpace H := Subtype.preconnectedSpace h_connected.isPreconnected
  haveI : DiscreteTopology H := h_discrete
  have h_subsingleton : Subsingleton H := PreconnectedSpace.trivial_of_discrete
  refine eq_bot_iff.mpr ?_
  intro g hg
  have h_eq : (⟨g, hg⟩ : H) = ⟨1, H.one_mem⟩ := Subsingleton.elim _ _
  exact congrArg Subtype.val h_eq

/-- Project-connected version of `subgroup_eq_bot_of_isConnected_of_discrete`. -/
theorem subgroup_eq_bot_of_connected_of_discrete (H : Subgroup SU3)
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (h_discrete : DiscreteTopology H) :
    H = ⊥ :=
  subgroup_eq_bot_of_isConnected_of_discrete H
    (mathlib_isConnected_of_millennium h_connected) h_discrete

/-- A subgroup is discrete if it is isolated at the identity inside the ambient group. -/
theorem subgroup_discreteTopology_of_mem_nhds_one_isolated {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G))
    (h_isolated : ∀ {g : G}, g ∈ H → g ∈ U → g = 1) :
    DiscreteTopology H := by
  have hpre : (Subtype.val ⁻¹' U : Set H) ∈ 𝓝 (1 : H) :=
    continuous_subtype_val.continuousAt hU
  have hsingleton_mem : ({1} : Set H) ∈ 𝓝 (1 : H) := by
    refine Filter.mem_of_superset hpre ?_
    intro x hx
    apply Subtype.ext
    exact h_isolated x.property hx
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx_eq : x = 1 := by simpa using hx
  simpa [hx_eq] using hsingleton_mem

/-- A sequence with distance bounded by `1 / (n + 1)` tends to the identity. -/
lemma tendsto_one_of_dist_lt_inv_succ
    (seq : ℕ → SU3)
    (hseq_dist : ∀ n : ℕ,
      dist (seq n) (1 : SU3) < (1 : ℝ) / ((n : ℝ) + 1)) :
    Filter.Tendsto seq Filter.atTop (nhds (1 : SU3)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hbound := hseq_dist n
  have hsmall : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    have hdist := hN n hn
    have hden_pos : 0 < (n : ℝ) + 1 := by positivity
    have hdist' : |(n : ℝ) + 1|⁻¹ < ε := by
      simpa [Real.dist_eq, one_div] using hdist
    simpa [one_div, abs_of_pos hden_pos] using hdist'
  exact lt_trans hbound hsmall

/-- If the identity is not isolated in a subgroup, there is a nontrivial
sequence in the subgroup accumulating at the identity. -/
lemma exists_accumulating_seq_of_not_isolated
    {H : Subgroup SU3}
    (h_not_isolated :
      ¬ ∃ U : Set SU3, U ∈ 𝓝 (1 : SU3) ∧
        ∀ {g : SU3}, g ∈ H → g ∈ U → g = 1) :
    ∃ seq : ℕ → SU3,
      (∀ n : ℕ, seq n ∈ H) ∧
      Filter.Tendsto seq Filter.atTop (nhds (1 : SU3)) ∧
      ∀ n : ℕ, seq n ≠ 1 := by
  classical
  have hchoose : ∀ n : ℕ,
      ∃ g : SU3,
        g ∈ H ∧
        g ∈ Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)) ∧
        g ≠ 1 := by
    intro n
    have hr : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hball_nhds : Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)) ∈
        𝓝 (1 : SU3) :=
      Metric.ball_mem_nhds (1 : SU3) hr
    have hfail : ¬ ∀ {g : SU3},
        g ∈ H → g ∈ Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)) →
          g = 1 := by
      intro hgood
      exact h_not_isolated
        ⟨Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)), hball_nhds, hgood⟩
    push Not at hfail
    exact hfail
  choose seq hseq_mem hseq_ball hseq_ne using hchoose
  refine ⟨seq, hseq_mem, ?_, hseq_ne⟩
  apply tendsto_one_of_dist_lt_inv_succ
  intro n
  simpa [Metric.mem_ball] using hseq_ball n

/-- If the closed infinitesimal carrier of a closed subgroup is trivial, then
the identity is isolated in that subgroup. -/
theorem subgroup_identity_isolated_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    ∃ U : Set SU3, U ∈ 𝓝 (1 : SU3) ∧
      ∀ {g : SU3}, g ∈ H → g ∈ U → g = 1 := by
  by_contra h_not_isolated
  obtain ⟨seq, hseq_mem, hseq_lim, hseq_ne⟩ :=
    exists_accumulating_seq_of_not_isolated (H := H) h_not_isolated
  obtain ⟨X, hX_ne, hX_mem⟩ :=
    lieAlgebra_element_of_accumulating_seq h_closed seq hseq_mem hseq_lim hseq_ne
  exact hX_ne (h_trivial X hX_mem)

/-- A closed subgroup with trivial closed infinitesimal carrier is discrete. -/
theorem subgroup_discreteTopology_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    DiscreteTopology H := by
  obtain ⟨U, hU, h_isolated⟩ :=
    subgroup_identity_isolated_of_trivial_closed_lieAlgebra
      (H := H) h_closed h_trivial
  exact subgroup_discreteTopology_of_mem_nhds_one_isolated H hU
    (fun hg hmem => h_isolated hg hmem)

/-- Connected Case A: a closed connected subgroup with trivial closed carrier is
the bottom subgroup. -/
theorem subgroup_eq_bot_of_connected_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    H = ⊥ := by
  exact subgroup_eq_bot_of_connected_of_discrete H h_connected
    (subgroup_discreteTopology_of_trivial_closed_lieAlgebra
      (H := H) h_closed h_trivial)

/-! ### §9 — Top reflection via `log_mem_su3` -/

/-- **Top reflection.**  If every element of `su3LieSubalgebra` lies in `L(H)`,
then `H.topologicalClosure = ⊤`.

Proof: surjectivity of the exponential map `su3LieSubalgebra → SU(3)` (proved
as `log_mem_su3` in `SU3Connected.lean`) lifts every `g ∈ SU(3)` to a preimage
`X`; then `exp (1 • X) = g` and `g ∈ H.topologicalClosure`. -/
theorem topologicalClosure_eq_top_of_full_lieAlgebra {H : Subgroup SU3}
    (hFull : ∀ X ∈ su3LieSubalgebra, X ∈ lieAlgebraOfSubgroup H) :
    H.topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro g _
  obtain ⟨X, hX_su3, hExp⟩ := SU3Connected.log_mem_su3 g
  have hX_L : X ∈ lieAlgebraOfSubgroup H := hFull X hX_su3
  obtain ⟨hX_su3', hOne⟩ := hX_L
  have h1 : oneParamSubgroup X hX_su3' 1 ∈ H.topologicalClosure := hOne 1
  have h_eq : oneParamSubgroup X hX_su3' 1 = g := by
    apply Subtype.ext
    show NormedSpace.exp ((1 : ℝ) • X) = (g : Matrix _ _ ℂ)
    rw [one_smul]
    exact hExp
  rw [← h_eq]
  exact h1

/-- If the Lie ideal of a normal connected subgroup is all of `su(3)`, then the
subgroup is dense: its topological closure is `⊤`.

This is the direct reflection result supported by the closure-based definition
of `lieAlgebraOfSubgroup`. Turning this into `H = ⊤` requires an additional
closedness/open-neighborhood input for `H`. -/
theorem topologicalClosure_eq_top_of_lieIdeal_eq_top {H : Subgroup SU3} [H.Normal]
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (hTop : lieIdealOfNormalConnectedSubgroup H h_connected = ⊤) :
    H.topologicalClosure = ⊤ := by
  apply topologicalClosure_eq_top_of_full_lieAlgebra
  intro X hX
  let Z : su3LieSubalgebra := ⟨X, hX⟩
  have hZ : Z ∈ lieIdealOfNormalConnectedSubgroup H h_connected := by
    rw [hTop]
    exact LieSubmodule.mem_top Z
  simpa [Z, lieIdealOfNormalConnectedSubgroup, lieIdealOfNormalSubgroup] using hZ

/-- Closed-subgroup version of top reflection. If the Lie ideal is `⊤` and the
subgroup is known to be closed, then density upgrades to `H = ⊤`. -/
theorem subgroup_eq_top_of_lieIdeal_eq_top_of_isClosed {H : Subgroup SU3} [H.Normal]
    (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (hTop : lieIdealOfNormalConnectedSubgroup H h_connected = ⊤) :
    H = ⊤ := by
  have hclosure : H.topologicalClosure = ⊤ :=
    topologicalClosure_eq_top_of_lieIdeal_eq_top h_connected hTop
  refine eq_top_iff.mpr ?_
  intro g _
  have hg_closure : g ∈ H.topologicalClosure := by
    rw [hclosure]
    trivial
  have hg_set : g ∈ closure (H : Set SU3) := by
    change g ∈ (H.topologicalClosure : Set SU3)
    exact hg_closure
  rw [h_closed.closure_eq] at hg_set
  exact hg_set

/-- Connected Case B: a closed connected normal subgroup with nonzero closed
infinitesimal carrier is the top subgroup. -/
theorem subgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
    (hX_mem : (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H) :
    H = ⊤ := by
  have hTop : lieIdealOfNormalConnectedSubgroup H h_connected = ⊤ :=
    lieIdealOfNormalConnectedSubgroup_eq_top_of_nonzero_closed_carrier
      (H := H) h_closed h_connected hX_ne hX_mem
  exact subgroup_eq_top_of_lieIdeal_eq_top_of_isClosed h_closed h_connected hTop

/-- A subgroup containing a neighborhood of the identity is open. -/
theorem subgroup_isOpen_of_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G)
    (hH : (H : Set G) ∈ 𝓝 (1 : G)) :
    IsOpen (H : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [← map_mul_left_nhds_one x]
  rw [Filter.mem_map]
  convert hH using 1
  ext y
  constructor
  · intro hy
    have hxy : x⁻¹ * (x * y) ∈ H := H.mul_mem (H.inv_mem hx) hy
    simpa [mul_assoc] using hxy
  · intro hy
    exact H.mul_mem hx hy

/-- A dense open subgroup of a topological group is the whole group. -/
theorem subgroup_eq_top_of_dense_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G)
    (hDense : Dense (H : Set G))
    (hOpen : IsOpen (H : Set G)) :
    H = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro g _
  let U : Set G := (fun h : G => g * h) '' (H : Set G)
  have hU_open : IsOpen U := (isOpenMap_mul_left g) (H : Set G) hOpen
  have hU_nonempty : U.Nonempty := by
    exact ⟨g, ⟨1, H.one_mem, by simp⟩⟩
  obtain ⟨x, hxU, hxH⟩ := hDense.inter_open_nonempty U hU_open hU_nonempty
  rcases hxU with ⟨h, hhH, rfl⟩
  have hg : (g * h) * h⁻¹ ∈ H := H.mul_mem hxH (H.inv_mem hhH)
  simpa [mul_assoc] using hg

/-- Open-neighborhood version of top reflection. If `L(H) = ⊤` and `H` itself
contains a neighborhood of the identity, then the density result upgrades to
`H = ⊤`.

The remaining SU(3)-specific top-branch task is to supply the neighborhood
input from Lie-theoretic local exponential structure. -/
theorem subgroup_eq_top_of_lieIdeal_eq_top_of_mem_nhds_one {H : Subgroup SU3} [H.Normal]
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (hTop : lieIdealOfNormalConnectedSubgroup H h_connected = ⊤)
    (h_nhds : (H : Set SU3) ∈ 𝓝 (1 : SU3)) :
    H = ⊤ := by
  have hclosure : H.topologicalClosure = ⊤ :=
    topologicalClosure_eq_top_of_lieIdeal_eq_top h_connected hTop
  have hDense : Dense (H : Set SU3) := by
    rw [dense_iff_closure_eq]
    have hset := congrArg (fun K : Subgroup SU3 => (K : Set SU3)) hclosure
    simpa [Subgroup.topologicalClosure_coe] using hset
  exact subgroup_eq_top_of_dense_of_isOpen H hDense
    (subgroup_isOpen_of_mem_nhds_one H h_nhds)

/-- Closed connected normal subgroups of `SU(3)` are either bottom or top.

This composes the production bottom branch (trivial closed carrier gives
discreteness, and connected discrete subgroups are trivial) with the production
top branch (a nonzero closed-carrier element gives a nonzero Lie ideal; by
`su(3)` simplicity the ideal is top, and top reflection gives `H = ⊤`). -/
theorem no_normal_subgroups_lie_bridge
    (H : Subgroup SU3) (h_normal : H.Normal)
    (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)) :
    H = ⊥ ∨ H = ⊤ := by
  haveI : H.Normal := h_normal
  by_cases h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0
  · exact Or.inl
      (subgroup_eq_bot_of_connected_of_trivial_closed_lieAlgebra
        (H := H) h_closed h_connected h_trivial)
  · push Not at h_trivial
    rcases h_trivial with ⟨X, hX_mem, hX_ne⟩
    exact Or.inr
      (subgroup_eq_top_of_nonzero_closed_carrier
        (H := H) h_closed h_connected hX_ne hX_mem)

/-- SU(3) is a simple Lie group, backed by the promoted closed-connected-normal
subgroup theorem rather than by the former named axiom in `SU3.lean`. -/
instance : IsSimpleLieGroup SU3 where
  non_abelian := SU3_non_abelian
  no_normal_subgroups := no_normal_subgroups_lie_bridge

/-- Concrete compact simple gauge-group instance for `SU3`, with simplicity now
coming from `no_normal_subgroups_lie_bridge`. -/
noncomputable instance : CompactSimpleGaugeGroup SU3 where
  toCompactGaugeGroup := inferInstance
  simple := inferInstance

end SU3NormalSubgroupLieIdeal
