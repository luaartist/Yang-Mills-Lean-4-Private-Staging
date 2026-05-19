/-
# `ConnectedSpace SU3`  (Phase 2, Section 1: argSelfAdjoint extraction)

Goal of the file: `instance : ConnectedSpace SU3` via path-connectedness.

This section sets up the bridge between Mathlib's `Unitary.argSelfAdjoint`
machinery (in `Mathlib/Analysis/CStarAlgebra/Unitary/Connected.lean`) and our
own `su3LieSubalgebra` from `SU3.lean`.

Probe results (recorded 2026-05-19):
* `CStarMatrix (Fin 3) (Fin 3) ℂ = Matrix (Fin 3) (Fin 3) ℂ` is `rfl`
* `unitary (CStarMatrix ...) = unitary (Matrix ...)` is `rfl`
* `Matrix.unitaryGroup (Fin 3) ℂ = unitary (Matrix (Fin 3) (Fin 3) ℂ)` is `rfl`
* `CStarAlgebra (CStarMatrix _ _ ℂ)` synthesises **with** `open scoped ComplexOrder`
* `CStarAlgebra (Matrix _ _ ℂ)` does **not** synthesise (TC search does not unfold
  the def alias).  Use `show g ∈ unitary (CStarMatrix ...)` at call sites.
-/
import SU3
import SU3ExponentialMap
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Exponential

open Matrix Complex
open NormedSpace
open scoped ComplexOrder  -- enables CStarAlgebra (CStarMatrix _ _ ℂ) synth

namespace SU3Connected

set_option maxHeartbeats 800000

/-! ### Section 1 — `argSelfAdjoint` extraction -/

/-- Reinterpret `g : SU3` as a unitary element of the `CStarMatrix` C⋆-algebra.
This is the cast that activates the `Unitary.argSelfAdjoint` machinery; it is
`rfl` because `CStarMatrix (Fin 3) (Fin 3) ℂ` is definitionally `Matrix (Fin 3)
(Fin 3) ℂ` and `Matrix.unitaryGroup = unitary`. -/
noncomputable def asCStarUnitary (g : SU3) :
    unitary (CStarMatrix (Fin 3) (Fin 3) ℂ) :=
  ⟨(g : Matrix (Fin 3) (Fin 3) ℂ),
    show (g : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ from
      (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩

/-- The selfadjoint logarithm of `g : SU3`, obtained from Mathlib's continuous
functional calculus via `Unitary.argSelfAdjoint`.  Its eigenvalues lie in
`(-π, π]`. -/
noncomputable def su3_argSA (g : SU3) :
    selfAdjoint (CStarMatrix (Fin 3) (Fin 3) ℂ) :=
  Unitary.argSelfAdjoint (asCStarUnitary g)

/-- Pulling the underlying matrix back into the plain matrix algebra (rfl). -/
noncomputable abbrev su3_argSA_mat (g : SU3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (su3_argSA g : CStarMatrix (Fin 3) (Fin 3) ℂ)

/-- `su3_argSA g` is self-adjoint as a plain matrix.  This is the property
inherited from `selfAdjoint` (i.e. `star Y = Y`).  Matrix-side, `star = ᴴ`. -/
lemma su3_argSA_mat_isHermitian (g : SU3) :
    (su3_argSA_mat g).IsHermitian := by
  -- `(su3_argSA g).2 : star (su3_argSA g : _) = (su3_argSA g : _)`
  have h := (su3_argSA g).2
  -- Unfold to plain matrix conjugate-transpose.
  show (su3_argSA_mat g)ᴴ = su3_argSA_mat g
  exact h

/-- The skew-Hermitian matrix `i • Y` where `Y = su3_argSA g`.
This is the would-be `log g`; the trace-shift section below adjusts the
trace to land in `su3LieSubalgebra`. -/
noncomputable def su3_logCandidate (g : SU3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • su3_argSA_mat g

/-- `i • Y` is skew-Hermitian. -/
lemma su3_logCandidate_skew (g : SU3) :
    (su3_logCandidate g)ᴴ = -(su3_logCandidate g) := by
  unfold su3_logCandidate
  have hY : (su3_argSA_mat g)ᴴ = su3_argSA_mat g := su3_argSA_mat_isHermitian g
  rw [Matrix.conjTranspose_smul, hY, star_def, Complex.conj_I, neg_smul]

/-! ### Section 2 — Unconditional spec lemma via finite-spectrum CFC

The Mathlib lemma `Unitary.expUnitary_argSelfAdjoint` requires `‖u - 1‖ < 2`
because it routes through `slitPlane` continuity of `Complex.arg`.  In the
matrix setting the spectrum is finite (`Matrix.finite_spectrum`), so every
function is continuous on the spectrum and the norm restriction vanishes. -/

/-- **Load-bearing lemma for Phase 2 Section 2.** For every `g : SU3`,
`exp (i · argSelfAdjoint g) = g` *unconditionally* (no `‖u - 1‖ < 2`).
Proven by cloning the Mathlib argument and letting the CFC tactic discharge
continuity automatically via finiteness of the matrix spectrum. -/
lemma su3_argSA_spec (g : SU3) :
    NormedSpace.exp (Complex.I • (su3_argSA g : CStarMatrix (Fin 3) (Fin 3) ℂ))
    = ((g : Matrix (Fin 3) (Fin 3) ℂ) : CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  -- Bring `g` into the CStarMatrix unitary group.
  set u : unitary (CStarMatrix (Fin 3) (Fin 3) ℂ) := asCStarUnitary g with hu
  set uM : CStarMatrix (Fin 3) (Fin 3) ℂ := (u : CStarMatrix (Fin 3) (Fin 3) ℂ) with huM
  -- `(su3_argSA g : _) = cfc arg uM` by definition of `Unitary.argSelfAdjoint`.
  show NormedSpace.exp (Complex.I • cfc (Complex.arg · : ℂ → ℂ) uM) = uM
  -- Rewrite chain:
  --   exp (I • cfc arg uM)
  --     = cfc exp (I • cfc arg uM)                         [CFC.exp_eq_normedSpace_exp]
  --     = cfc (fun z => exp (I • z)) (cfc arg uM)          [← cfc_comp_smul]
  --     = cfc ((fun z => exp (I • z)) ∘ arg) uM            [← cfc_comp']
  --     = cfc id uM                                         [cfc_congr]
  --     = uM                                                [cfc_id]
  -- Matrix spectrum is finite, so every function is continuous on it.
  have hSpecFin : (spectrum ℂ uM).Finite := by
    change (spectrum ℂ ((uM : Matrix (Fin 3) (Fin 3) ℂ))).Finite
    exact Matrix.finite_spectrum _
  have hArgCont : ContinuousOn (Complex.arg · : ℂ → ℂ) (spectrum ℂ uM) :=
    hSpecFin.continuousOn _
  have hOuterCont : ContinuousOn (fun z : ℂ => NormedSpace.exp (Complex.I • z))
      ((Complex.arg · : ℂ → ℂ) '' spectrum ℂ uM) :=
    (hSpecFin.image _).continuousOn _
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul Complex.I (NormedSpace.exp : ℂ → ℂ) (cfc (Complex.arg · : ℂ → ℂ) uM),
      ← cfc_comp' (fun z => NormedSpace.exp (Complex.I • z)) (Complex.arg · : ℂ → ℂ) uM
        hOuterCont hArgCont]
  conv_rhs => rw [← cfc_id ℂ uM]
  refine cfc_congr fun y hy ↦ ?_
  -- On the spectrum of a unitary, `‖y‖ = 1`, so `exp(I·arg y) = y`.
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  -- I • y = I * y for scalar multiplication of ℂ on ℂ; NormedSpace.exp = Complex.exp on ℂ
  show NormedSpace.exp (Complex.I • (Complex.arg y : ℂ)) = id y
  rw [show id y = y from rfl,
      show (Complex.I • (Complex.arg y : ℂ)) = Complex.I * (Complex.arg y : ℂ) from rfl,
      show (NormedSpace.exp (Complex.I * (Complex.arg y : ℂ)) : ℂ)
            = Complex.exp (Complex.I * (Complex.arg y : ℂ)) from
        (congrFun Complex.exp_eq_exp_ℂ _).symm]
  -- Use `I * arg y = log y` (on the unit circle, log has zero real part).
  have hlog : Complex.I * (Complex.arg y : ℂ) = Complex.log y :=
    Complex.ext (by simp [Complex.log_re, hy₁]) (by simp [Complex.log_im])
  rw [hlog]
  apply Complex.exp_log
  -- y ∈ spectrum of unitary ⇒ ‖y‖ = 1 ⇒ y ≠ 0
  intro h
  rw [h, norm_zero] at hy₁
  exact one_ne_zero hy₁.symm

end SU3Connected
