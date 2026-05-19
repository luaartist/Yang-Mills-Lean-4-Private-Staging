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

/-! ### Section 2 step 2 — Principal angles and spectral decomposition

`su3_argSA_mat g` is Hermitian, so it has a spectral decomposition with real
eigenvalues.  We call those eigenvalues the **principal angles** of `g`. -/

/-- `(-I) • (I • H) = H`. -/
private lemma negI_I_smul (H : Matrix (Fin 3) (Fin 3) ℂ) :
    (-Complex.I) • (Complex.I • H) = H := by
  rw [smul_smul]
  have : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I]; ring
  rw [this, one_smul]

/-- Hermitian witness for `-I • (I • su3_argSA_mat g)`, obtained by rewriting
`-I • I • H = H`.  This lets us reuse Phase 1's `specU`/`specEigs` on `I • H`. -/
noncomputable def hermitian_I_smul (g : SU3) :
    (-Complex.I • (Complex.I • su3_argSA_mat g)).IsHermitian := by
  rw [negI_I_smul]
  exact su3_argSA_mat_isHermitian g

/-- The unitary diagonaliser of `su3_argSA_mat g`, taken via Phase 1's
spectral machinery applied to `X := I • su3_argSA_mat g`.  By construction
this is exactly `(su3_argSA_mat_isHermitian g)`'s eigenvector unitary (up to
the matrix-rewrite `-I • I • H = H`). -/
noncomputable abbrev su3_specU (g : SU3) : Matrix (Fin 3) (Fin 3) ℂ :=
  SU3ExponentialMap.specU (Complex.I • su3_argSA_mat g) (hermitian_I_smul g)

/-- The principal angles of `g : SU3`: the real eigenvalues of the Hermitian
matrix `su3_argSA_mat g = cfc arg g`.  Each angle lies in `(-π, π]`. -/
noncomputable def principalAngles (g : SU3) : Fin 3 → ℝ :=
  SU3ExponentialMap.specEigs (Complex.I • su3_argSA_mat g) (hermitian_I_smul g)

/-! ### Section 2 step 3 — det = ∏ exp(iθⱼ) and integer angle sum -/

/-- Matrix-side restatement of `su3_argSA_spec`: `exp (i · H) = g` as plain
matrices, where `H = su3_argSA_mat g`. -/
lemma su3_argSA_spec_mat (g : SU3) :
    NormedSpace.exp (Complex.I • su3_argSA_mat g) = (g : Matrix (Fin 3) (Fin 3) ℂ) :=
  su3_argSA_spec g

/-- `det g = ∏ exp(I · θⱼ)` where `θⱼ` are the principal angles of `g`. -/
lemma det_eq_prod_exp_I_principalAngles (g : SU3) :
    (g : Matrix (Fin 3) (Fin 3) ℂ).det
      = ∏ j : Fin 3, NormedSpace.exp (Complex.I * (principalAngles g j : ℂ)) := by
  set X : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • su3_argSA_mat g with hXdef
  have hH : (-Complex.I • X).IsHermitian := hermitian_I_smul g
  -- `exp X = g`
  have hExp : NormedSpace.exp X = (g : Matrix (Fin 3) (Fin 3) ℂ) := su3_argSA_spec_mat g
  -- Phase 1: `exp X = specU * exp(diag(i·λ)) * star specU`
  rw [← hExp,
      SU3ExponentialMap.exp_X_conj X hH,
      SU3ExponentialMap.exp_diag_X X hH,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  -- `det(specU) * det(star specU) = 1`
  have hUU :
      (SU3ExponentialMap.specU X hH).det *
        (star (hH.eigenvectorUnitary) : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
    rw [← Matrix.det_mul, SU3ExponentialMap.specU_mul_star X hH, Matrix.det_one]
  -- Rearrange and discharge.
  rw [show
        (SU3ExponentialMap.specU X hH).det *
          (∏ j : Fin 3, NormedSpace.exp (Complex.I *
            (SU3ExponentialMap.specEigs X hH j : ℂ))) *
          (star (hH.eigenvectorUnitary) : Matrix (Fin 3) (Fin 3) ℂ).det
        = ((SU3ExponentialMap.specU X hH).det *
            (star (hH.eigenvectorUnitary) : Matrix (Fin 3) (Fin 3) ℂ).det) *
          (∏ j : Fin 3, NormedSpace.exp (Complex.I *
            (SU3ExponentialMap.specEigs X hH j : ℂ))) from by ring]
  rw [hUU, one_mul]
  rfl

/-- `g ∈ SU3` ⇒ `det g = 1` (specialised form). -/
lemma SU3.det_eq_one (g : SU3) : (g : Matrix (Fin 3) (Fin 3) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2

/-- The product of `exp(I·θⱼ)` over the principal angles equals `1`. -/
lemma prod_exp_I_principalAngles_eq_one (g : SU3) :
    (∏ j : Fin 3, NormedSpace.exp (Complex.I * (principalAngles g j : ℂ))) = 1 := by
  have h := det_eq_prod_exp_I_principalAngles g
  rw [SU3.det_eq_one] at h
  exact h.symm

/-- `exp(I · ∑ θⱼ) = 1`. -/
lemma exp_I_sum_principalAngles_eq_one (g : SU3) :
    NormedSpace.exp (Complex.I * (∑ j : Fin 3, (principalAngles g j : ℂ))) = 1 := by
  have hProd := prod_exp_I_principalAngles_eq_one g
  rw [Finset.mul_sum, NormedSpace.exp_sum]
  exact hProd

/-- **The angle sum is `2π · k` for some integer `k`.** This is the heart of
the trace-shift argument. -/
lemma sum_principalAngles_eq_two_pi_mul_int (g : SU3) :
    ∃ k : ℤ, (∑ j : Fin 3, principalAngles g j) = 2 * Real.pi * k := by
  have h1 : NormedSpace.exp (Complex.I * (∑ j : Fin 3, (principalAngles g j : ℂ))) = 1 :=
    exp_I_sum_principalAngles_eq_one g
  -- Convert to `Complex.exp`.
  have h2 : Complex.exp (Complex.I * (∑ j : Fin 3, (principalAngles g j : ℂ))) = 1 :=
    (congrFun Complex.exp_eq_exp_ℂ _).trans h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
  refine ⟨k, ?_⟩
  -- `I * s = k * (2π * I)`  ⇒  `s = k * 2π`   (divide by I)
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hk2 : (∑ j : Fin 3, (principalAngles g j : ℂ))
              = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    have := hk
    field_simp at this
    linear_combination this
  -- Push the real-cast sum out.
  have hk3 : ((∑ j : Fin 3, principalAngles g j : ℝ) : ℂ)
              = ((2 * Real.pi * k : ℝ) : ℂ) := by
    push_cast
    rw [hk2]; ring
  exact_mod_cast hk3

/-! ### Section 2 step 4 — Branch bound `|θⱼ| ≤ π` and `|k| ≤ 1`. -/

/-- `principalAngles g j` lies in the ℝ-spectrum of `su3_argSA_mat g`. -/
lemma principalAngles_mem_spectrum (g : SU3) (j : Fin 3) :
    principalAngles g j ∈ spectrum ℝ (su3_argSA_mat g) := by
  -- `principalAngles g j = (hermitian_I_smul g).eigenvalues j`, and the
  -- underlying matrix of `hermitian_I_smul g` is `-I • (I • H) = H`.
  have h1 : principalAngles g j ∈
      spectrum ℝ (-Complex.I • (Complex.I • su3_argSA_mat g)) :=
    (hermitian_I_smul g).eigenvalues_mem_spectrum_real j
  have hEq : (-Complex.I • (Complex.I • su3_argSA_mat g)) = su3_argSA_mat g :=
    negI_I_smul _
  rwa [hEq] at h1

/-- The Matrix-level spectrum agrees with the CStarMatrix-level spectrum
(types and algebra instances are definitionally equal). -/
lemma principalAngles_mem_spectrum_cstar (g : SU3) (j : Fin 3) :
    principalAngles g j ∈
      spectrum ℝ ((su3_argSA g : CStarMatrix (Fin 3) (Fin 3) ℂ) :
                  CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  -- CStarMatrix = Matrix, and `(su3_argSA g : CStarMatrix _) = su3_argSA_mat g`.
  exact principalAngles_mem_spectrum g j

/-- Norm bound from Mathlib's `Unitary.norm_argSelfAdjoint_le_pi`. -/
lemma su3_argSA_norm_le_pi (g : SU3) :
    ‖su3_argSA g‖ ≤ Real.pi :=
  Unitary.norm_argSelfAdjoint_le_pi (asCStarUnitary g)

/-- Each principal angle has absolute value at most `π`. -/
lemma abs_principalAngles_le_pi (g : SU3) (j : Fin 3) :
    |principalAngles g j| ≤ Real.pi := by
  -- `|θⱼ| ≤ ‖su3_argSA_mat g‖` via spectrum norm bound on CStarMatrix,
  -- and `‖su3_argSA g‖ ≤ π` via Mathlib's argSelfAdjoint bound.
  have h1 : |principalAngles g j|
              ≤ ‖(su3_argSA g : CStarMatrix (Fin 3) (Fin 3) ℂ)‖ := by
    have h := spectrum.norm_le_norm_of_mem (principalAngles_mem_spectrum_cstar g j)
    simpa [Real.norm_eq_abs] using h
  have h2 : ‖(su3_argSA g : CStarMatrix (Fin 3) (Fin 3) ℂ)‖ = ‖su3_argSA g‖ := rfl
  calc |principalAngles g j|
      ≤ ‖(su3_argSA g : CStarMatrix (Fin 3) (Fin 3) ℂ)‖ := h1
    _ = ‖su3_argSA g‖ := h2
    _ ≤ Real.pi := su3_argSA_norm_le_pi g

/-- The sum of three principal angles is at most `3π` in absolute value. -/
lemma abs_sum_principalAngles_le (g : SU3) :
    |∑ j : Fin 3, principalAngles g j| ≤ 3 * Real.pi := by
  calc |∑ j : Fin 3, principalAngles g j|
      ≤ ∑ j : Fin 3, |principalAngles g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, Real.pi :=
        Finset.sum_le_sum (fun j _ => abs_principalAngles_le_pi g j)
    _ = 3 * Real.pi := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- **The integer `k` satisfies `|k| ≤ 1`.** -/
lemma exists_k_abs_le_one (g : SU3) :
    ∃ k : ℤ, (∑ j : Fin 3, principalAngles g j) = 2 * Real.pi * k ∧ |k| ≤ 1 := by
  obtain ⟨k, hk⟩ := sum_principalAngles_eq_two_pi_mul_int g
  refine ⟨k, hk, ?_⟩
  -- |k| ≤ 1
  have hsum : |∑ j : Fin 3, principalAngles g j| ≤ 3 * Real.pi :=
    abs_sum_principalAngles_le g
  rw [hk] at hsum
  -- hsum : |2 * π * k| ≤ 3 * π
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith
  -- |2π·k| = 2π·|k|
  have habs : |(2 : ℝ) * Real.pi * k| = 2 * Real.pi * |(k : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hpi_pos]
  rw [habs] at hsum
  -- 2π·|k| ≤ 3π   ⇒   |k| ≤ 3/2
  have h32 : |(k : ℝ)| ≤ (3 : ℝ) / 2 := by
    have hmul : 2 * Real.pi * |(k : ℝ)| ≤ 2 * Real.pi * (3 / 2) := by linarith
    exact le_of_mul_le_mul_left hmul h2pi_pos
  -- Convert to integer bound.
  have hkInt : |k| ≤ 1 := by
    -- |k| as an integer with |↑k| ≤ 3/2 forces |k| ≤ 1.
    by_contra hcontra
    push Not at hcontra
    -- |k| ≥ 2
    have h2le : (2 : ℤ) ≤ |k| := hcontra
    have h2le' : ((2 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h2le
    have : (2 : ℝ) ≤ |(k : ℝ)| := by
      rw [show ((|k| : ℤ) : ℝ) = |(k : ℝ)| from by push_cast; rfl] at h2le'
      simpa using h2le'
    linarith
  exact hkInt

/-! ### Section 2 step 5 — Shift trace to zero and conclude `log_mem_su3`.

Given the angle sum `∑ θⱼ = 2π·k`, redefine `θ' 0 := θ 0 - 2π·k` and keep
`θ' 1, θ' 2 = θ 1, θ 2`.  Then `∑ θ'ⱼ = 0`, and by periodicity of `Complex.exp`
the matrix `X' := U · diag(I·θ') · Uᴴ` still satisfies `exp X' = g`.  It is
skew-Hermitian (since `θ'` is real and conjugation by a unitary preserves
skew-Hermitian) and traceless (since `tr(U · A · U⁻¹) = tr A`), so it lives in
`su3LieSubalgebra`. -/

theorem log_mem_su3 (g : SU3) :
    ∃ X ∈ su3LieSubalgebra,
      NormedSpace.exp X = (g : Matrix (Fin 3) (Fin 3) ℂ) := by
  -- Phase 1 spectral setup.
  set H : Matrix (Fin 3) (Fin 3) ℂ := su3_argSA_mat g with hHdef
  set Xorig : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • H with hXdef
  have hH : (-Complex.I • Xorig).IsHermitian := hermitian_I_smul g
  set U : Matrix (Fin 3) (Fin 3) ℂ :=
      SU3ExponentialMap.specU Xorig hH with hUdef
  set Us : Matrix (Fin 3) (Fin 3) ℂ :=
      star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) with hUsdef
  have hUUs : U * Us = 1 := by
    have h := SU3ExponentialMap.specU_mul_star Xorig hH
    -- specU_mul_star has Us with the outer coercion; rfl-equal to ours.
    exact h
  have hUsU : Us * U = 1 := by
    have h := SU3ExponentialMap.star_mul_specU Xorig hH
    exact h
  have hUisUnit : IsUnit U := SU3ExponentialMap.specU_isUnit Xorig hH
  have hUinv : U⁻¹ = Us := Matrix.inv_eq_right_inv hUUs
  -- star identities (matrix star = conjTranspose).
  have hStarU : (star U : Matrix _ _ ℂ) = Us := rfl
  have hStarUs : (star Us : Matrix _ _ ℂ) = U := by
    show star (star ((hH.eigenvectorUnitary : unitaryGroup (Fin 3) ℂ) :
            Matrix (Fin 3) (Fin 3) ℂ)) = _
    rw [star_star]
  -- Principal angles abbreviation.
  set θ : Fin 3 → ℝ := principalAngles g with hθdef
  -- Step 4: pick the integer k.
  obtain ⟨k, hk_sum, _hk_bound⟩ := exists_k_abs_le_one g
  -- Shifted angles: subtract `2π·k` from the j = 0 entry.
  let θ' : Fin 3 → ℝ :=
    fun j => if j = (0 : Fin 3) then θ j - 2 * Real.pi * k else θ j
  -- A) ∑ θ' j = 0.
  have hθ'0 : θ' 0 = θ 0 - 2 * Real.pi * k := by
    have e : θ' 0 = if (0 : Fin 3) = 0 then θ 0 - 2 * Real.pi * k else θ 0 := rfl
    rw [e, if_pos rfl]
  have hθ'1 : θ' 1 = θ 1 := by
    have e : θ' 1 = if (1 : Fin 3) = 0 then θ 1 - 2 * Real.pi * k else θ 1 := rfl
    rw [e, if_neg (by decide)]
  have hθ'2 : θ' 2 = θ 2 := by
    have e : θ' 2 = if (2 : Fin 3) = 0 then θ 2 - 2 * Real.pi * k else θ 2 := rfl
    rw [e, if_neg (by decide)]
  have h_sum_θ' : ∑ j : Fin 3, θ' j = 0 := by
    rw [Fin.sum_univ_three, hθ'0, hθ'1, hθ'2]
    have h_sum_θ : θ 0 + θ 1 + θ 2 = 2 * Real.pi * k := by
      have := hk_sum
      rwa [Fin.sum_univ_three] at this
    linarith
  -- The shifted candidate matrix X' = U · diag(I·θ') · Us.
  let X' : Matrix (Fin 3) (Fin 3) ℂ :=
    U * Matrix.diagonal (fun j => Complex.I * (θ' j : ℂ)) * Us
  refine ⟨X', ?_, ?_⟩
  · -- (1) X' ∈ su3LieSubalgebra: skew-Hermitian and traceless.
    rw [mem_su3LieSubalgebra_iff]
    refine ⟨?_, ?_⟩
    · -- Skew-Hermitian: X'ᴴ = -X'.
      show (U * Matrix.diagonal (fun j => Complex.I * (θ' j : ℂ)) * Us)ᴴ
            = -(U * Matrix.diagonal (fun j => Complex.I * (θ' j : ℂ)) * Us)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.diagonal_conjTranspose]
      -- (Us)ᴴ = star Us = U; Uᴴ = star U = Us; star(I·r) = -I·r.
      have hU_ct : (U : Matrix _ _ ℂ)ᴴ = Us := hStarU
      have hUs_ct : (Us : Matrix _ _ ℂ)ᴴ = U := hStarUs
      rw [hU_ct, hUs_ct]
      have h_star_diag :
          (star fun j : Fin 3 => Complex.I * (θ' j : ℂ))
            = fun j : Fin 3 => -(Complex.I * (θ' j : ℂ)) := by
        funext j
        show star (Complex.I * (θ' j : ℂ)) = -(Complex.I * (θ' j : ℂ))
        rw [star_mul', Complex.star_def, Complex.conj_I,
            Complex.conj_ofReal]
        ring
      rw [h_star_diag]
      rw [show (Matrix.diagonal (fun j : Fin 3 => -(Complex.I * (θ' j : ℂ))))
              = -(Matrix.diagonal (fun j : Fin 3 => Complex.I * (θ' j : ℂ))) from
            (Matrix.diagonal_neg _).symm]
      rw [neg_mul, mul_neg, ← Matrix.mul_assoc]
    · -- Traceless: trace X' = 0.
      show (U * Matrix.diagonal (fun j => Complex.I * (θ' j : ℂ)) * Us).trace = 0
      rw [Matrix.trace_mul_cycle, hUsU, Matrix.one_mul, Matrix.trace_diagonal]
      -- ∑ I·θ' j = I · ∑ θ' j = I · 0 = 0.
      rw [show (∑ j : Fin 3, Complex.I * (θ' j : ℂ))
                = Complex.I * (∑ j : Fin 3, (θ' j : ℂ)) from (Finset.mul_sum _ _ _).symm]
      have h_cast : (∑ j : Fin 3, (θ' j : ℂ)) = ((∑ j : Fin 3, θ' j : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h_cast, h_sum_θ']
      simp
  · -- (2) exp X' = g.
    show NormedSpace.exp (U * Matrix.diagonal (fun j => Complex.I * (θ' j : ℂ)) * Us)
          = (g : Matrix (Fin 3) (Fin 3) ℂ)
    -- Step (i): rewrite Us = U⁻¹ and apply `Matrix.exp_conj`.
    rw [show Us = U⁻¹ from hUinv.symm, Matrix.exp_conj _ _ hUisUnit, hUinv]
    -- Step (ii): exp(diag v) = diag(exp ∘ v).
    rw [show NormedSpace.exp
              (Matrix.diagonal (fun j : Fin 3 => Complex.I * (θ' j : ℂ)))
            = Matrix.diagonal
              (fun j : Fin 3 => NormedSpace.exp (Complex.I * (θ' j : ℂ))) from by
        rw [Matrix.exp_diagonal, Pi.exp_def]]
    -- Step (iii): pointwise periodicity — exp(I·θ' j) = exp(I·θ j).
    have h_pointwise :
        (fun j : Fin 3 => NormedSpace.exp (Complex.I * (θ' j : ℂ)))
          = (fun j : Fin 3 => NormedSpace.exp (Complex.I * (θ j : ℂ))) := by
      funext j
      by_cases hj : j = (0 : Fin 3)
      · -- j = 0:  θ' 0 = θ 0 - 2π·k
        subst hj
        have hθ'0 : θ' 0 = θ 0 - 2 * Real.pi * k := by
          show (if (0 : Fin 3) = 0 then θ 0 - 2 * Real.pi * k else θ 0)
                = θ 0 - 2 * Real.pi * k
          rw [if_pos rfl]
        rw [hθ'0]
        -- Bridge `NormedSpace.exp` to `Complex.exp` and use periodicity.
        rw [show (NormedSpace.exp
                    (Complex.I * (((θ 0 - 2 * Real.pi * k : ℝ)) : ℂ)) : ℂ)
              = Complex.exp
                  (Complex.I * (((θ 0 - 2 * Real.pi * k : ℝ)) : ℂ)) from
            (congrFun Complex.exp_eq_exp_ℂ _).symm,
            show (NormedSpace.exp (Complex.I * ((θ 0 : ℝ) : ℂ)) : ℂ)
              = Complex.exp (Complex.I * ((θ 0 : ℝ) : ℂ)) from
            (congrFun Complex.exp_eq_exp_ℂ _).symm]
        -- Algebra: I·(θ - 2π·k) = I·θ - k·(2π·I).
        have hsplit :
            Complex.I * (((θ 0 - 2 * Real.pi * k : ℝ)) : ℂ)
              = Complex.I * ((θ 0 : ℝ) : ℂ)
                - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hsplit, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      · -- j ≠ 0:  θ' j = θ j.
        have hθ'j : θ' j = θ j := by
          show (if j = 0 then θ j - 2 * Real.pi * k else θ j) = θ j
          rw [if_neg hj]
        rw [hθ'j]
    rw [h_pointwise]
    -- Step (iv): re-pack diag(exp(I·θ)) = exp(diag(I·θ)), then use Phase 1.
    rw [show Matrix.diagonal
              (fun j : Fin 3 => NormedSpace.exp (Complex.I * (θ j : ℂ)))
            = NormedSpace.exp
              (Matrix.diagonal (fun j : Fin 3 => Complex.I * (θ j : ℂ))) from by
        rw [Matrix.exp_diagonal, Pi.exp_def]]
    -- Now: U · exp(diag(I·θ)) · Us.  By Phase 1's `exp_X_conj`, this is exp Xorig.
    have h_eq : U * NormedSpace.exp
                  (Matrix.diagonal (fun j : Fin 3 => Complex.I * (θ j : ℂ))) * Us
                = NormedSpace.exp Xorig := by
      -- `specEigs Xorig hH = principalAngles g = θ` definitionally,
      -- so `exp_X_conj Xorig hH` gives the equation directly (modulo `.symm`).
      have h := SU3ExponentialMap.exp_X_conj Xorig hH
      exact h.symm
    rw [h_eq, su3_argSA_spec_mat g]

/-! ### Section 3 — Path-connectedness of `SU3` -/

-- Activate a canonical operator-norm `NormedRing`/`NormedAlgebra` on
-- `Matrix (Fin 3) (Fin 3) ℂ` for Section 3 only.  Needed so that
-- `NormedSpace.exp_continuous` applies.  No earlier section depends on this.
section PathConstruction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The continuous map `t ↦ exp(t • X)` from the unit interval to the matrix
algebra.  Continuity follows from `NormedSpace.exp_continuous` precomposed with
the continuous scalar multiplication `t ↦ t • X`. -/
noncomputable def expPathMatCM (X : Matrix (Fin 3) (Fin 3) ℂ) :
    C(unitInterval, Matrix (Fin 3) (Fin 3) ℂ) where
  toFun := fun t => NormedSpace.exp (((t : ℝ) : ℂ) • X)
  continuous_toFun := by
    have h₀ : Continuous (fun t : unitInterval => ((t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val (X := ℝ))
    have h₁ : Continuous (fun t : unitInterval => ((t : ℝ) : ℂ) • X) :=
      h₀.smul continuous_const
    have h₂ : Continuous
        (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) :=
      NormedSpace.exp_continuous
    exact h₂.comp h₁

/-- The matrix-valued path `t ↦ exp(t • X)` from `1` to `exp X`. -/
noncomputable def expPathMat (X : Matrix (Fin 3) (Fin 3) ℂ) :
    Path (1 : Matrix (Fin 3) (Fin 3) ℂ) (NormedSpace.exp X) where
  toContinuousMap := expPathMatCM X
  source' := by
    show NormedSpace.exp ((((0 : unitInterval) : ℝ) : ℂ) • X) = 1
    simp [zero_smul, NormedSpace.exp_zero]
  target' := by
    show NormedSpace.exp ((((1 : unitInterval) : ℝ) : ℂ) • X) = NormedSpace.exp X
    simp [one_smul]

/-- `(c : ℂ) • X` lies in `su3LieSubalgebra` when `c` is real and `X ∈ su3LieSubalgebra`.
We phrase this on the real scalar `r : ℝ` cast to ℂ. -/
lemma realSmul_mem_su3LieSubalgebra (r : ℝ) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ su3LieSubalgebra) : ((r : ℂ) • X) ∈ su3LieSubalgebra := by
  -- `r • X` (with `r : ℝ`) is closed under the LieSubalgebra structure.
  -- We rewrite the ℂ-smul as the canonical ℝ-smul on `Matrix _ _ ℂ`.
  have h : (r : ℂ) • X = (r : ℝ) • X := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [h]
  exact SMulMemClass.smul_mem r hX

/-- A path in `SU3` from `1` to an arbitrary `g`.  Built from `log_mem_su3`. -/
noncomputable def su3PathOneTo (g : SU3) : Path (1 : SU3) g :=
  let X : Matrix (Fin 3) (Fin 3) ℂ := (log_mem_su3 g).choose
  let hX_full : X ∈ su3LieSubalgebra ∧
      NormedSpace.exp X = (g : Matrix (Fin 3) (Fin 3) ℂ) :=
    (log_mem_su3 g).choose_spec
  let hX_su3 : X ∈ su3LieSubalgebra := hX_full.1
  let hExp : NormedSpace.exp X = (g : Matrix (Fin 3) (Fin 3) ℂ) := hX_full.2
  { toFun := fun t => ⟨NormedSpace.exp (((t : ℝ) : ℂ) • X),
        SU3ExponentialMap.exp_mem_SU3_of_mem_su3LieSubalgebra
          (((t : ℝ) : ℂ) • X) (realSmul_mem_su3LieSubalgebra (t : ℝ) hX_su3)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h₀ : Continuous (fun t : unitInterval => ((t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val (X := ℝ))
      have h₁ : Continuous (fun t : unitInterval => ((t : ℝ) : ℂ) • X) :=
        h₀.smul continuous_const
      have h₂ : Continuous
          (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) :=
        NormedSpace.exp_continuous
      exact h₂.comp h₁
    source' := by
      apply Subtype.ext
      show NormedSpace.exp ((((0 : unitInterval) : ℝ) : ℂ) • X)
          = ((1 : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
      simp [zero_smul, NormedSpace.exp_zero]
    target' := by
      apply Subtype.ext
      show NormedSpace.exp ((((1 : unitInterval) : ℝ) : ℂ) • X)
          = (g : Matrix (Fin 3) (Fin 3) ℂ)
      rw [show ((((1 : unitInterval) : ℝ) : ℂ) • X) = X from by
        simp [one_smul]]
      exact hExp }

/-! ### Section 4 — Instances -/

instance : PathConnectedSpace SU3 where
  nonempty := ⟨(1 : SU3)⟩
  joined := by
    intro x y
    -- Use 1 as a hub: x ↝ 1 (via symm of `1 ↝ x`), then 1 ↝ y.
    have h1x : Joined (1 : SU3) x := ⟨su3PathOneTo x⟩
    have h1y : Joined (1 : SU3) y := ⟨su3PathOneTo y⟩
    exact h1x.symm.trans h1y

instance : ConnectedSpace SU3 := PathConnectedSpace.connectedSpace

end PathConstruction

end SU3Connected
