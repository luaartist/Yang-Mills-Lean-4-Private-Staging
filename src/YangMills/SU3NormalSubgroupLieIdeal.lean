/-
# Lie algebra of a subgroup of SU(3) — definition layer

This file introduces the **Lie algebra (carrier set) of a subgroup `H ≤ SU(3)`**,
defined as
```
  L(H) := { X ∈ su3LieSubalgebra | ∀ t : ℝ, (exp (t • X) : SU(3)) ∈ H.topologicalClosure }
```
the set of skew-Hermitian traceless matrices whose entire one-parameter
subgroup stays inside the topological closure of `H`.  This is the standard
carrier of the Lie-ideal correspondence; working with `H.topologicalClosure`
makes the construction work for arbitrary (not-necessarily-closed) subgroups.

## Scope of this file

* `IsTopologicalGroup SU3` is registered.
* `oneParamSubgroup X hX t : SU3` (curve `t ↦ exp (tX)`).
* `lieAlgebraOfSubgroup H : Set (Matrix (Fin 3) (Fin 3) ℂ)` — the carrier.
* Containment in `su3LieSubalgebra` (Lemma `lieAlgebraOfSubgroup_subset_su3`).
* `0 ∈ L(H)` and closure under real-scalar multiplication.
* `Ad`-invariance:  `g · L(H) · g⁻¹ ⊆ L(H)` when `H ⊴ SU(3)`,
  via `Matrix.exp_units_conj` and `Subgroup.is_normal_topologicalClosure`.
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

/-- Inversion on `SU3` is the restriction of `star = conjTranspose` on matrices,
which is continuous; hence `ContinuousInv SU3`. -/
instance : ContinuousInv SU3 where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

/-- Topological group structure on `SU3`: `ContinuousMul` is inherited from the
ambient matrix monoid via `Submonoid.continuousMul`, combined with `ContinuousInv`. -/
instance : IsTopologicalGroup SU3 := ⟨⟩

/-! ### §1 — Matrix-side helpers for `SU3` -/

/-- For `g : SU3`, the underlying matrix is unitary. -/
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

/-- Promotion of `g : SU3` to a `Units (Matrix _ _ ℂ)` with inverse `star (↑g)`. -/
def coeUnits (g : SU3) : (Matrix (Fin 3) (Fin 3) ℂ)ˣ where
  val := (g : Matrix (Fin 3) (Fin 3) ℂ)
  inv := star (g : Matrix (Fin 3) (Fin 3) ℂ)
  val_inv := coe_mul_star g
  inv_val := star_mul_coe g

@[simp] lemma coeUnits_val (g : SU3) :
    (coeUnits g : Matrix (Fin 3) (Fin 3) ℂ) = (g : Matrix (Fin 3) (Fin 3) ℂ) := rfl

@[simp] lemma coeUnits_inv_val (g : SU3) :
    ((coeUnits g)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) = star (g : Matrix (Fin 3) (Fin 3) ℂ) := rfl

lemma isUnit_coe (g : SU3) : IsUnit (g : Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨coeUnits g, rfl⟩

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

/-! ### §3 — The carrier set `L(H)` -/

/-- **Lie algebra of a subgroup `H ≤ SU(3)`**, defined as the set of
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

/-- The zero matrix is in `L(H)` for any `H`, because `exp 0 = 1 ∈ H.topologicalClosure`. -/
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

/-! ### §5 — `Ad`-invariance under normality -/

/-- For `g : SU(3)` and `X ∈ su3LieSubalgebra`, the conjugate
`g · X · star g` lies in `su3LieSubalgebra`. -/
lemma conj_mem_su3LieSubalgebra (g : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) :
    ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ)) ∈ su3LieSubalgebra := by
  rcases (mem_su3LieSubalgebra_iff X).mp hX with ⟨hSkew, hTr⟩
  refine (mem_su3LieSubalgebra_iff _).mpr ⟨?_, ?_⟩
  · -- conjTranspose(g X g*) = g X^H g* = g (-X) g* = -(g X g*) using hSkew.
    show ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ)).conjTranspose
          = -((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    -- star (star g) = g; conjTranspose X = -X.
    have h_doublestar :
        (star (g : Matrix (Fin 3) (Fin 3) ℂ)).conjTranspose
          = (g : Matrix (Fin 3) (Fin 3) ℂ) := by
      change ((g : Matrix _ _ ℂ).conjTranspose).conjTranspose = _
      exact Matrix.conjTranspose_conjTranspose _
    rw [h_doublestar, hSkew]
    ring
  · -- trace(g X g*) = trace(g* g X) = trace(X) = 0.
    show ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ)).trace = 0
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, star_mul_coe, Matrix.one_mul, hTr]

/-- The exp-conjugation identity:
`exp (g X (star g)) = g (exp X) (star g)` for `g : SU(3)`. -/
lemma exp_conj_SU3 (g : SU3) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    NormedSpace.exp ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
      = (g : Matrix _ _ ℂ) * NormedSpace.exp X * star (g : Matrix _ _ ℂ) := by
  -- Build a Units (Matrix _ _ ℂ) from g with inverse `star (↑g)`, then apply exp_units_conj.
  have h := Matrix.exp_units_conj (coeUnits g) X
  -- `coeUnits g : Units`, `(coeUnits g : Matrix) = ↑g`, `(coeUnits g)⁻¹ = star ↑g`.
  -- `h : exp (coeUnits g * X * (coeUnits g)⁻¹) = coeUnits g * exp X * (coeUnits g)⁻¹`.
  -- Rewrite both sides using the coe_simp lemmas.
  -- Note: when (Matrix _ _ ℂ)ˣ multiplies with `X : Matrix _ _ ℂ`, Lean coerces the Units to its `val`.
  simpa [coeUnits_val, coeUnits_inv_val] using h

/-- The one-parameter subgroup of a conjugate is the conjugate of the one-parameter subgroup,
in terms of the matrix coercions. -/
lemma oneParamSubgroup_conj_matrix (g : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    ((oneParamSubgroup ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
        (conj_mem_su3LieSubalgebra g hX) t : SU3) : Matrix _ _ ℂ)
      = (g : Matrix _ _ ℂ) *
          ((oneParamSubgroup X hX t : SU3) : Matrix _ _ ℂ) *
          star (g : Matrix _ _ ℂ) := by
  show NormedSpace.exp ((t : ℝ) • ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ)))
      = (g : Matrix _ _ ℂ) * NormedSpace.exp ((t : ℝ) • X) * star (g : Matrix _ _ ℂ)
  have h_smul : (t : ℝ) • ((g : Matrix _ _ ℂ) * X * star (g : Matrix _ _ ℂ))
              = (g : Matrix _ _ ℂ) * ((t : ℝ) • X) * star (g : Matrix _ _ ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul]
  rw [h_smul, exp_conj_SU3]

/-- `((g * h * (star g view)) : SU3)` as a matrix, using `g⁻¹.val = star (g.val)`. -/
lemma SU3_coe_inv (g : SU3) :
    ((g⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ) = star (g : Matrix (Fin 3) (Fin 3) ℂ) := by
  -- `(g⁻¹ : SU3) = star g` by `specialUnitaryGroup`'s `Inv` instance.
  -- Hence as a matrix: `((g⁻¹).1 = (star g).1 = star (g.1)`.
  have : ((g⁻¹ : SU3) : Matrix _ _ ℂ) = ((star g : SU3) : Matrix _ _ ℂ) := by
    rw [show (g⁻¹ : SU3) = (star g : SU3) from
      (Matrix.specialUnitaryGroup.star_eq_inv g).symm]
  rw [this]
  exact Matrix.specialUnitaryGroup.coe_star g

/-- **`Ad`-invariance under normality.**  For `H ⊴ SU(3)`, `g : SU(3)`, and `X ∈ L(H)`,
the conjugate `g · X · star g` is again in `L(H)`. -/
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
    -- RHS as a matrix: ↑(g * (exp tX) * g⁻¹) = ↑g * ↑(exp tX) * ↑(g⁻¹) = ↑g * exp(tX) * star (↑g)
    have h1 : ((g * oneParamSubgroup X hX_su3 t * g⁻¹ : SU3) : Matrix _ _ ℂ)
              = (g : Matrix _ _ ℂ) *
                  ((oneParamSubgroup X hX_su3 t : SU3) : Matrix _ _ ℂ) *
                  ((g⁻¹ : SU3) : Matrix _ _ ℂ) := by
      simp [Submonoid.coe_mul]
    rw [h1, SU3_coe_inv g]
  rw [h_eq]
  exact hN_closure.conj_mem (oneParamSubgroup X hX_su3 t) (hX_oneParam t) g

/-! ### §6 — Top reflection via `log_mem_su3` -/

/-- **Top reflection.**  If every element of `su3LieSubalgebra` lies in `L(H)`,
then `H.topologicalClosure = ⊤`.

Proof: surjectivity of the exponential map `su3LieSubalgebra → SU(3)`
(proved as `log_mem_su3` in `SU3Connected.lean`) lifts every `g ∈ SU(3)` to a
preimage `X`; then `exp (1 • X) = g` and `g ∈ H.topologicalClosure`. -/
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
