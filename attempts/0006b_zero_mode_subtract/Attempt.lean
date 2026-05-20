-- 0006b: Zero-mode subtraction and lowest-nonzero-mode estimate
-- Prove the spectral gap for the covariant Laplacian on the Cartan torus after removing the zero mode.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import TorusPrimitives

open Finset
open Real
open BigOperators

/-- 
  Fourier modes on the 2-torus are Z^2.
  These characterize the spectrum of the Laplacian on functions periodic under (2πℤ)^2.
--/
abbrev FourierMode := Fin 2 → ℤ

/-- The Laplacian eigenvalue associated with a Fourier mode k --/
noncomputable def laplacianEigenvalue (L : ℝ) (k : FourierMode) : ℝ :=
  (2 * Real.pi / L) ^ 2 * (∑ i, (k i : ℝ) ^ 2)

/-- 
  Theorem: For any nonzero Fourier mode, the eigenvalue is at least (2π/L)^2.
  This establishes the spectral gap for functions with zero mean (no k=0 mode).
--/
theorem spectral_gap_cartan (L : ℝ) (hL : 0 < L) (k : FourierMode) (hk : k ≠ 0) :
    (2 * Real.pi / L) ^ 2 ≤ laplacianEigenvalue L k := by
  -- Since k ≠ 0, there exists some index i where k i ≠ 0
  have h_exists : ∃ i, k i ≠ 0 := by
    contrapose! hk
    ext i
    exact hk i
  obtain ⟨i, hi⟩ := h_exists
  -- For that i, (k i)^2 ≥ 1 because k i is a nonzero integer
  have hki_sq : 1 ≤ (k i : ℝ) ^ 2 := by
    have h_abs_int : 1 ≤ (k i).natAbs := Int.natAbs_pos.mpr hi
    have h_abs_real : (1 : ℝ) ≤ abs (k i : ℝ) := by
      -- Relating integer absolute value and real absolute value
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.one_le_cast.mpr h_abs_int
    -- 1^2 ≤ |k i|^2
    have h1sq : (1 : ℝ) ^ 2 ≤ (abs (k i : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h_abs_real 2
    rw [one_pow] at h1sq
    -- |k i|^2 = |(k i)^2| = (k i)^2
    rw [← abs_pow, abs_of_nonneg (sq_nonneg (k i : ℝ))] at h1sq
    exact h1sq
  -- The sum of squares is ≥ (k i)^2 ≥ 1
  have hsum : 1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
    calc
      1 ≤ (k i : ℝ) ^ 2 := hki_sq
      _ ≤ ∑ j, (k j : ℝ) ^ 2 := single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (mem_univ i)
  -- Multiply by (2π/L)^2, which is positive
  have hcoeff_pos : 0 < (2 * Real.pi / L) ^ 2 := by
    apply pow_pos
    apply div_pos
    · apply mul_pos (by norm_num) Real.pi_pos
    · exact hL
  unfold laplacianEigenvalue
  -- (2π/L)^2 * 1 ≤ (2π/L)^2 * (∑ k_j^2)
  nth_rw 1 [← mul_one ((2 * Real.pi / L) ^ 2)]
  exact mul_le_mul_of_nonneg_left hsum (le_of_lt hcoeff_pos)

/-- 
  The minimal nonzero Laplacian eigenvalue on the Cartan torus.
  This represents the spectral gap for zero-mean functions.
-/
noncomputable def minimalNonzeroLaplacianEigenvalue (L : ℝ) : ℝ :=
  (2 * Real.pi / L) ^ 2

/--
  Repo compatibility check:
  The Cartan dimension (2) and TorusAngle type are consistent with TorusPrimitives.
-/
example (theta : MassGapB4DVortex.TorusAngle) : Fin 2 → ℝ := theta
