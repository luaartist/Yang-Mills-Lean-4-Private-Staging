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
* Containment in `su3LieSubalgebra`.
* `0 ∈ L(H)` and closure under real-scalar multiplication.
* `Ad`-invariance:  `g · X · star g ∈ L(H)` for `H ⊴ SU(3)` and `g : SU(3)`,
  via `Matrix.exp_conj` and `Subgroup.is_normal_topologicalClosure`.
* Additivity, using the matrix Lie--Trotter theorem from `SU3LieTrotter.lean`
  and closedness of `H.topologicalClosure`.
* Bracket closure, using the derivative of `g · Y · g⁻¹` along `g = exp(tX)`.
* **Top reflection** (using `log_mem_su3` from `SU3Connected`):
  if `L(H) ⊇ su3LieSubalgebra` then `H.topologicalClosure = ⊤`.
-/
import SU3
import SU3ExponentialMap
import SU3Connected
import SU3LieTrotter
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Group.Basic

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
    simpa [oneParamSubgroup_coe] using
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
  simpa [sub_eq_add_neg] using (hleft.mul_const Y).mul hright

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

/-! ### §6 — Top reflection via `log_mem_su3` -/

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

end SU3NormalSubgroupLieIdeal
