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

end SU3Connected
