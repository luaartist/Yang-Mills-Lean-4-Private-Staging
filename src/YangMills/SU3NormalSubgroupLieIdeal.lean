/-
# Lie algebra of a subgroup of SU(3) — definition layer

This file introduces the **Lie algebra (carrier set) of a subgroup `H ≤ SU(3)`**,
defined as

```
  L(H) := { X ∈ su3LieSubalgebra | ∀ t : ℝ, (exp(tX) : SU(3)) ∈ closure H }
```

i.e. the set of skew-Hermitian traceless matrices whose entire one-parameter
subgroup stays inside the **topological closure** of `H`.

This is the standard definition behind the closed-subgroup / Lie-ideal
correspondence.  Working with `closure H` (rather than `H` itself) is what
makes the construction work for not-necessarily-closed subgroups and gives a
*closed* subset of `su3LieSubalgebra`.

## Scope of this layer

This file establishes the **structural foundation** with zero placeholders:

* `IsTopologicalGroup SU3` is registered.
* `oneParamSubgroup` : the curve `t ↦ exp(tX)` as an `SU(3)`-valued function.
* `lieAlgebraOfSubgroup H` : the carrier set above.
* Containment in `su3LieSubalgebra`.
* `0 ∈ L(H)` and closure under real-scalar multiplication.
* `Ad`-invariance:  `g ∈ SU(3) ⇒ g · L(H) · g⁻¹ ⊆ L(H)` when `H ⊴ SU(3)`,
  via `Matrix.exp_conj` and `Subgroup.is_normal_topologicalClosure`.
* **Top reflection** (using `log_mem_su3` from `SU3Connected`):
  if `L(H) ⊇ su3LieSubalgebra` then `H.topologicalClosure = ⊤`.

The further obligations to package `L(H)` as a full `LieIdeal` are:

* additivity (Trotter / Lie product formula),
* bracket-closure (derivative of the `Ad` action at the identity).

These are independent analytic theorems (neither in current Mathlib), and
will be added in follow-up files; this file is the load-bearing definition
they will all reference.
-/
import SU3
import SU3ExponentialMap
import SU3Connected
import Mathlib.Topology.Algebra.Group.Basic

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.Elementwise

namespace SU3NormalSubgroupLieIdeal

set_option maxHeartbeats 800000

/-! ### §0 — `IsTopologicalGroup SU3` -/

/-- The inversion `(·)⁻¹ : SU3 → SU3` is the restriction of `star = conjTranspose`
on matrices, which is continuous. -/
instance : ContinuousInv SU3 where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

/-- `ContinuousMul SU3` is inherited from the ambient matrix monoid via
`Submonoid.continuousMul`.  Combined with `ContinuousInv`, this gives the
topological group structure used by `Subgroup.topologicalClosure`. -/
instance : IsTopologicalGroup SU3 := ⟨⟩

/-! ### §1 — One-parameter subgroup of `SU3` -/

/-- For `X ∈ su3LieSubalgebra` and `t : ℝ`, the underlying matrix `exp (t • X)`
lies in the special unitary group. -/
lemma exp_realSmul_mem_SU3 (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra)
    (t : ℝ) : NormedSpace.exp ((t : ℝ) • X) ∈ SU3 :=
  SU3ExponentialMap.exp_mem_SU3_of_mem_su3LieSubalgebra ((t : ℝ) • X)
    (SMulMemClass.smul_mem t hX)

/-- The one-parameter subgroup `t ↦ exp(tX) : SU3` associated to `X ∈ su(3)`. -/
noncomputable def oneParamSubgroup (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) : SU3 :=
  ⟨NormedSpace.exp ((t : ℝ) • X), exp_realSmul_mem_SU3 X hX t⟩

@[simp] lemma oneParamSubgroup_zero (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) :
    oneParamSubgroup X hX 0 = (1 : SU3) := by
  apply Subtype.ext
  show NormedSpace.exp ((0 : ℝ) • X) = (1 : Matrix (Fin 3) (Fin 3) ℂ)
  simp [zero_smul, NormedSpace.exp_zero]

@[simp] lemma oneParamSubgroup_coe (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    ((oneParamSubgroup X hX t : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
      = NormedSpace.exp ((t : ℝ) • X) := rfl

/-! ### §2 — The carrier set `L(H)` -/

/-- **The Lie algebra of a subgroup `H ≤ SU(3)`**, defined as the set of
skew-Hermitian traceless matrices whose one-parameter subgroup stays in
`H.topologicalClosure` (the closed subgroup spanned by `H`). -/
def lieAlgebraOfSubgroup (H : Subgroup SU3) : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  { X | ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, oneParamSubgroup X hX t ∈ H.topologicalClosure }

lemma mem_lieAlgebraOfSubgroup_iff {H : Subgroup SU3}
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebraOfSubgroup H ↔
      ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, oneParamSubgroup X hX t ∈ H.topologicalClosure := Iff.rfl

lemma lieAlgebraOfSubgroup_subset_su3 (H : Subgroup SU3) :
    lieAlgebraOfSubgroup H ⊆ (su3LieSubalgebra : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  intro X hX
  exact hX.1

/-! ### §3 — Zero and real-scalar closure -/

/-- The zero matrix is in `L(H)` for any `H`, because `exp 0 = 1 ∈ H̄`. -/
lemma zero_mem_lieAlgebraOfSubgroup (H : Subgroup SU3) :
    (0 : Matrix (Fin 3) (Fin 3) ℂ) ∈ lieAlgebraOfSubgroup H := by
  refine ⟨zero_mem _, ?_⟩
  intro t
  -- exp(t • 0) = 1 ∈ H̄.
  have h_one : oneParamSubgroup 0 (zero_mem _) t = (1 : SU3) := by
    apply Subtype.ext
    show NormedSpace.exp ((t : ℝ) • (0 : Matrix (Fin 3) (Fin 3) ℂ))
        = (1 : Matrix (Fin 3) (Fin 3) ℂ)
    simp [smul_zero, NormedSpace.exp_zero]
  rw [h_one]
  exact H.topologicalClosure.one_mem

/-- `L(H)` is closed under real-scalar multiplication:
`(s • X) ∈ L(H)` because `exp(t • (s • X)) = exp((ts) • X)`. -/
lemma realSmul_mem_lieAlgebraOfSubgroup {H : Subgroup SU3}
    (s : ℝ) {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ lieAlgebraOfSubgroup H) :
    (s • X) ∈ lieAlgebraOfSubgroup H := by
  obtain ⟨hX_su3, hX_oneParam⟩ := hX
  refine ⟨SMulMemClass.smul_mem s hX_su3, ?_⟩
  intro t
  -- exp(t • (s • X)) = exp((t*s) • X) = oneParamSubgroup X hX_su3 (t*s)
  have h_eq : oneParamSubgroup (s • X) (SMulMemClass.smul_mem s hX_su3) t
              = oneParamSubgroup X hX_su3 (t * s) := by
    apply Subtype.ext
    show NormedSpace.exp ((t : ℝ) • (s • X))
        = NormedSpace.exp (((t * s) : ℝ) • X)
    rw [smul_smul]
  rw [h_eq]
  exact hX_oneParam (t * s)

/-! ### §4 — `Ad`-invariance under normality -/

/-- For `g : SU(3)` and `X ∈ su3LieSubalgebra`, the conjugate
`g · X · g⁻¹` lies in `su3LieSubalgebra`. -/
lemma conj_mem_su3LieSubalgebra (g : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) :
    ((g : Matrix _ _ ℂ) * X * (↑g)⁻¹) ∈ su3LieSubalgebra := by
  -- Skew-Hermitian and traceless are preserved by conjugation by a unitary.
  rcases (mem_su3LieSubalgebra_iff X).mp hX with ⟨hSkew, hTr⟩
  -- For g : SU3, g⁻¹ = star g = gᴴ (as matrices).
  have h_inv : ((g : Matrix _ _ ℂ))⁻¹ = ((g : Matrix _ _ ℂ))ᴴ := by
    -- g ∈ unitaryGroup ⇒ gᴴ * g = 1 ⇒ g⁻¹ = gᴴ.
    have hg_unit : (g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ := g.2.1
    rcases (Matrix.mem_unitaryGroup_iff'.mp hg_unit) with hUstar
    exact (Matrix.inv_eq_left_inv hUstar).symm
  refine (mem_su3LieSubalgebra_iff _).mpr ⟨?_, ?_⟩
  · -- ((gXg⁻¹)ᴴ = (g⁻¹)ᴴ Xᴴ gᴴ = g (-X) gᴴ = -(g X g⁻¹) using h_inv twice.
    rw [h_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hSkew]
    rw [← h_inv]
    ring
  · -- trace(g X g⁻¹) = trace(g⁻¹ g X) = trace(X) = 0.
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    have hg : ((g : Matrix _ _ ℂ))⁻¹ * (g : Matrix _ _ ℂ) = 1 := by
      have : (g⁻¹ * g : SU3) = (1 : SU3) := inv_mul_cancel g
      have := congrArg (fun x : SU3 => (x : Matrix _ _ ℂ)) this
      simpa using this
    rw [hg, Matrix.one_mul, hTr]

/-- For `g : SU(3)` and `X : Matrix _ _ ℂ`,
`exp (g X g⁻¹) = g (exp X) g⁻¹`. -/
lemma exp_conj_SU3 (g : SU3) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    NormedSpace.exp ((g : Matrix _ _ ℂ) * X * ((g : Matrix _ _ ℂ))⁻¹)
      = (g : Matrix _ _ ℂ) * NormedSpace.exp X * ((g : Matrix _ _ ℂ))⁻¹ := by
  -- `g : SU3` is a unit in the matrix ring.
  have h_unit : IsUnit (g : Matrix (Fin 3) (Fin 3) ℂ) := by
    -- g has determinant 1, hence is a unit.
    refine isUnit_of_invertible _
    -- We can use g⁻¹ to invertible, but here we have g.det = 1.
    -- Easier: use the fact that g ∈ unitaryGroup, so g * star g = 1.
    exact ⟨g⁻¹, by
      have : ((g⁻¹ * g : SU3) : Matrix _ _ ℂ) = (1 : Matrix _ _ ℂ) := by
        rw [show (g⁻¹ * g : SU3) = (1 : SU3) from inv_mul_cancel g]; rfl
      simpa using this,
      by
      have : ((g * g⁻¹ : SU3) : Matrix _ _ ℂ) = (1 : Matrix _ _ ℂ) := by
        rw [show (g * g⁻¹ : SU3) = (1 : SU3) from mul_inv_cancel g]; rfl
      simpa using this⟩
  exact Matrix.exp_conj _ _ h_unit

/-- For `g : SU(3)` and `X ∈ su3LieSubalgebra`,
the one-parameter subgroup of the conjugate is the conjugate of the
one-parameter subgroup. -/
lemma oneParamSubgroup_conj (g : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    ((oneParamSubgroup ((g : Matrix _ _ ℂ) * X * (↑g)⁻¹)
        (conj_mem_su3LieSubalgebra g hX) t : SU3) : Matrix _ _ ℂ)
      = (g : Matrix _ _ ℂ) *
          ((oneParamSubgroup X hX t : SU3) : Matrix _ _ ℂ) *
          ((g : Matrix _ _ ℂ))⁻¹ := by
  show NormedSpace.exp ((t : ℝ) • ((g : Matrix _ _ ℂ) * X * (↑g)⁻¹))
      = (g : Matrix _ _ ℂ) * NormedSpace.exp ((t : ℝ) • X) * ((g : Matrix _ _ ℂ))⁻¹
  -- (t • (g X g⁻¹)) = g (t • X) g⁻¹.
  have h_smul : (t : ℝ) • ((g : Matrix _ _ ℂ) * X * (↑g)⁻¹)
              = (g : Matrix _ _ ℂ) * ((t : ℝ) • X) * ((g : Matrix _ _ ℂ))⁻¹ := by
    rw [Matrix.smul_mul, Matrix.mul_smul]
  rw [h_smul, exp_conj_SU3]

/-- **`Ad`-invariance under normality.**  If `H ⊴ SU(3)` and `X ∈ L(H)`, then for
every `g : SU(3)`, the conjugate `g · X · g⁻¹` also lies in `L(H)`. -/
theorem ad_invariant {H : Subgroup SU3} [hN : H.Normal]
    {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ lieAlgebraOfSubgroup H) (g : SU3) :
    ((g : Matrix _ _ ℂ) * X * ((g : Matrix _ _ ℂ))⁻¹) ∈ lieAlgebraOfSubgroup H := by
  obtain ⟨hX_su3, hX_oneParam⟩ := hX
  have hN_closure : H.topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure H
  refine ⟨conj_mem_su3LieSubalgebra g hX_su3, ?_⟩
  intro t
  -- The one-parameter subgroup of g X g⁻¹ is the conjugate of the one of X,
  -- and conjugation of an element of H̄ by g ∈ SU3 stays in H̄ by normality.
  have h_old : oneParamSubgroup X hX_su3 t ∈ H.topologicalClosure := hX_oneParam t
  -- Identify the new oneParamSubgroup with g · oneParam X · g⁻¹ inside SU3.
  have h_eq : (oneParamSubgroup ((g : Matrix _ _ ℂ) * X * (↑g)⁻¹)
                  (conj_mem_su3LieSubalgebra g hX_su3) t)
              = g * (oneParamSubgroup X hX_su3 t) * g⁻¹ := by
    apply Subtype.ext
    rw [oneParamSubgroup_conj g hX_su3 t]
    show _ = ((g * oneParamSubgroup X hX_su3 t * g⁻¹ : SU3) : Matrix _ _ ℂ)
    -- compute the RHS matrix coercion
    have h1 : ((g * oneParamSubgroup X hX_su3 t * g⁻¹ : SU3) : Matrix _ _ ℂ)
              = (g : Matrix _ _ ℂ) *
                  ((oneParamSubgroup X hX_su3 t : SU3) : Matrix _ _ ℂ) *
                  ((g⁻¹ : SU3) : Matrix _ _ ℂ) := by
      simp [Submonoid.coe_mul]
    rw [h1]
    -- ((g⁻¹ : SU3) : Matrix _ _ ℂ) = ((g : Matrix _ _ ℂ))⁻¹
    have h2 : ((g⁻¹ : SU3) : Matrix _ _ ℂ) = ((g : Matrix _ _ ℂ))⁻¹ := by
      have : (g * g⁻¹ : SU3) = (1 : SU3) := mul_inv_cancel g
      have hM := congrArg (fun x : SU3 => (x : Matrix _ _ ℂ)) this
      simp [Submonoid.coe_mul] at hM
      -- Now hM : (g : Matrix) * ((g⁻¹ : SU3) : Matrix) = 1.
      exact (Matrix.inv_eq_right_inv hM).symm
    rw [h2]
  rw [h_eq]
  -- Use normality: g (oneParam) g⁻¹ ∈ H̄.
  -- Subgroup.Normal.conj_mem : ∀ n ∈ N, ∀ g, g * n * g⁻¹ ∈ N
  have := hN_closure.conj_mem (oneParamSubgroup X hX_su3 t) h_old g
  -- `this : g * (oneParam) * g⁻¹ ∈ H̄`
  exact this

/-! ### §5 — Top reflection via `log_mem_su3` -/

open SU3Connected in
/-- **Top reflection.**  If every element of `su3LieSubalgebra` lies in `L(H)`,
then `H.topologicalClosure = ⊤`.

The proof uses surjectivity of the exponential map `su3LieSubalgebra → SU(3)`,
proved as `log_mem_su3` in `SU3Connected.lean`. -/
theorem topologicalClosure_eq_top_of_full_lieAlgebra {H : Subgroup SU3}
    (hFull : ∀ X ∈ su3LieSubalgebra, X ∈ lieAlgebraOfSubgroup H) :
    H.topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro g _
  -- By log_mem_su3, every g ∈ SU3 is exp X for some X ∈ su3LieSubalgebra.
  obtain ⟨X, hX_su3, hExp⟩ := SU3Connected.log_mem_su3 g
  -- hFull X gives the one-parameter subgroup of X stays in H̄.
  have hX_L : X ∈ lieAlgebraOfSubgroup H := hFull X hX_su3
  obtain ⟨hX_su3', hOne⟩ := hX_L
  -- Specialize at t = 1: oneParamSubgroup X hX 1 ∈ H̄.
  have h1 : oneParamSubgroup X hX_su3' 1 ∈ H.topologicalClosure := hOne 1
  -- Now show oneParamSubgroup X hX 1 = g as elements of SU3.
  have h_eq : oneParamSubgroup X hX_su3' 1 = g := by
    apply Subtype.ext
    show NormedSpace.exp (((1 : ℝ) : ℝ) • X) = (g : Matrix _ _ ℂ)
    rw [one_smul]
    exact hExp
  rw [← h_eq]
  exact h1

end SU3NormalSubgroupLieIdeal
