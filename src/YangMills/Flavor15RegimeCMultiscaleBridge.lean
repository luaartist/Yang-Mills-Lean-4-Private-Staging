import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Flavor 15 Multi-Scale RG Operator: ∀ N Regime C Contraction & N = 9 Regime A Blowup

Machine-checked analytical counterparts to `Flavor15_Multiscale_RG_Bridge.wl`:

1. **Regime C (`mrgRegimeC`) — Universal ∀ N ∈ ℕ Contraction & Spectral Gap:**
   Defines the N-shell tridiagonal RG transfer matrix with pinned IR reference
   core (`{0.496, 0.349, 0.203, 0.056}` at OpenAI's `a(0) = 1` common scale),
   irrelevant UV operator damping `0.056 / 2^(s - 3)`, and `SU(3)` 1-loop
   asymptotic-freedom running coupling
   `g_s = g_ref / sqrt(1 + g_ref^2 * b_* * s * log 2)` (`b_* = 33 / (24 * π^2)`).
   Proves analytically for **all `N : ℕ`** via an explicit positive Lyapunov /
   Gershgorin scale-weight vector `regimeCWeight` that every weighted row sum is
   at most `23 / 25 < 1`, hence:
   - Weighted `ℓ^∞` norm contracts by `23 / 25` per RG step (`(23 / 25)^k` after `k` steps),
   - Every real or complex eigenvalue `λ` of `mrgRegimeC N u` satisfies `‖λ‖ ≤ 23 / 25`,
   - Uniform spectral gap `1 - ‖λ‖ ≥ 2 / 25 > 0` holds for **every `N ∈ ℕ`**,
   - `I - mrgRegimeC N u` has trivial kernel (`mulVec (1 - M) v = 0 → v = 0`) for all `N`.

2. **Regime A (`mrgRegimeA9`) — Exact Counterexample at `N = 9`:**
   Proves that linearly stretching `[0.496 .. 0.056]` across `N = 9` shells with a
   non-running constant gate `bridgeGateRef = 0.3592` violates contraction: an
   explicit strictly positive rational witness vector `regimeAWitness9` satisfies
   `(1005 / 1000) * v_i < (M_A9 v)_i` componentwise for every `i : Fin 9`, forcing
   exponential blowup `(1005 / 1000)^k * v_i ≤ (M_A9^k v)_i` and ruling out any
   positive weighted `ℓ^∞` contraction norm `ρ ≤ 1` at `N = 9`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace Flavor15RegimeCMultiscaleBridge

/-! ## §1. SU(3) 1-Loop Asymptotic-Freedom Running Gate -/

/-- OpenAI-YM-20261028 `WilsonRegularity.running` slope `b_* = 11 C_g / (24 π^2)` for `SU(3)` (`C_g = 3`). -/
def su3RunningSlope : ℝ := 33 / (24 * Real.pi ^ 2)

theorem su3RunningSlope_pos : 0 < su3RunningSlope := by
  unfold su3RunningSlope
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Reference IR bridge gate `tanh(bridge_gate) = 0.3592` at `a(0) = 1`. -/
def bridgeGateRef : ℝ := 3592 / 10000

theorem bridgeGateRef_pos : 0 < bridgeGateRef := by
  unfold bridgeGateRef
  norm_num

theorem bridgeGateRef_nonneg : 0 ≤ bridgeGateRef :=
  le_of_lt bridgeGateRef_pos

/-- 1-loop asymptotic-freedom running coupling across UV shells `s : ℕ`. -/
def su3RunningGate (s : ℕ) : ℝ :=
  bridgeGateRef /
    Real.sqrt (1 + bridgeGateRef ^ 2 * su3RunningSlope * (s : ℝ) * Real.log 2)

theorem su3RunningGate_denom_ge_one (s : ℕ) :
    1 ≤ 1 + bridgeGateRef ^ 2 * su3RunningSlope * (s : ℝ) * Real.log 2 := by
  have hslope : 0 ≤ su3RunningSlope := le_of_lt su3RunningSlope_pos
  have hlog : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hprod : 0 ≤ bridgeGateRef ^ 2 * su3RunningSlope * (s : ℝ) * Real.log 2 := by
    positivity
  linarith

theorem su3RunningGate_pos (s : ℕ) : 0 < su3RunningGate s := by
  unfold su3RunningGate
  have h1 : 0 < 1 + bridgeGateRef ^ 2 * su3RunningSlope * (s : ℝ) * Real.log 2 :=
    lt_of_lt_of_le zero_lt_one (su3RunningGate_denom_ge_one s)
  exact div_pos bridgeGateRef_pos (Real.sqrt_pos.mpr h1)

theorem su3RunningGate_nonneg (s : ℕ) : 0 ≤ su3RunningGate s :=
  le_of_lt (su3RunningGate_pos s)

/-- Asymptotic freedom monotonicity bound: UV running never exceeds the IR reference gate. -/
theorem su3RunningGate_le_ref (s : ℕ) : su3RunningGate s ≤ bridgeGateRef := by
  unfold su3RunningGate
  have hsqrt : 1 ≤ Real.sqrt (1 + bridgeGateRef ^ 2 * su3RunningSlope * (s : ℝ) * Real.log 2) :=
    Real.one_le_sqrt.mpr (su3RunningGate_denom_ge_one s)
  exact div_le_self bridgeGateRef_nonneg hsqrt

theorem su3RunningGate_le_36_percent (s : ℕ) : su3RunningGate s ≤ 36 / 100 := by
  refine (su3RunningGate_le_ref s).trans ?_
  unfold bridgeGateRef
  norm_num

/-! ## §2. Regime C N-Shell Tridiagonal Operator & Analytic ∀ N Contraction -/

/-- Local contraction diagonal: pinned 4-shell IR core `{0.496, 0.349, 0.203, 0.056}`
    followed by irrelevant UV contraction `0.056 / 2^(s - 3)`. -/
def regimeCDiag : ℕ → ℝ
  | 0 => 496 / 1000
  | 1 => 349 / 1000
  | 2 => 203 / 1000
  | s + 3 => (56 / 1000) / ((2 : ℝ) ^ s)

theorem regimeCDiag_nonneg (s : ℕ) : 0 ≤ regimeCDiag s := by
  match s with
  | 0 => unfold regimeCDiag; norm_num
  | 1 => unfold regimeCDiag; norm_num
  | 2 => unfold regimeCDiag; norm_num
  | m + 3 =>
    change 0 ≤ (56 / 1000 : ℝ) / ((2 : ℝ) ^ m)
    positivity

/-- Upper bound `u s ≤ 345 / 1000` satisfied by all Flavor-15 Bessel Kadanoff transfers
    (`0.5 * E_{s+1}/E_s < 0.5 * exp(-2*0.32*π/k) = 0.344832 < 0.345`). -/
def ValidShellTransfer (u : ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ u s) ∧ (∀ s, u s ≤ 345 / 1000)

/-- The N-shell Regime C tridiagonal RG operator on `Fin N`. -/
def mrgRegimeC (N : ℕ) (u : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    if i.val = j.val then regimeCDiag i.val
    else if i.val = j.val + 1 then su3RunningGate j.val
    else if j.val = i.val + 1 then u i.val
    else 0

theorem mrgRegimeC_entry_nonneg {N : ℕ} {u : ℕ → ℝ} (hu : ∀ s, 0 ≤ u s)
    (i j : Fin N) : 0 ≤ mrgRegimeC N u i j := by
  unfold mrgRegimeC
  split_ifs
  · exact regimeCDiag_nonneg i.val
  · exact su3RunningGate_nonneg j.val
  · exact hu i.val
  · exact le_rfl

/-- Explicit positive Lyapunov / Gershgorin scale weights across all shells `s : ℕ`. -/
def regimeCWeight : ℕ → ℝ
  | 0 => 1
  | 1 => 6 / 5
  | 2 => 9 / 10
  | s + 3 => (11 / 20) * ((7 / 10 : ℝ) ^ s)

theorem regimeCWeight_pos (s : ℕ) : 0 < regimeCWeight s := by
  match s with
  | 0 => unfold regimeCWeight; norm_num
  | 1 => unfold regimeCWeight; norm_num
  | 2 => unfold regimeCWeight; norm_num
  | m + 3 =>
    change 0 < (11 / 20 : ℝ) * ((7 / 10 : ℝ) ^ m)
    positivity

theorem regimeCWeight_nonneg (s : ℕ) : 0 ≤ regimeCWeight s :=
  le_of_lt (regimeCWeight_pos s)

/-- Uniform contraction factor `ρ_* = 23 / 25 = 0.92 < 1` and RG gap `Δ_* = 2 / 25 = 0.08 > 0`. -/
def regimeCContractionFactor : ℝ := 23 / 25
def regimeCUniformGap : ℝ := 2 / 25

theorem regimeCContractionFactor_lt_one : regimeCContractionFactor < 1 := by
  unfold regimeCContractionFactor; norm_num

theorem regimeCUniformGap_pos : 0 < regimeCUniformGap := by
  unfold regimeCUniformGap; norm_num

/-- Decompose each tridiagonal entry into diagonal + subdiagonal + superdiagonal pieces. -/
private theorem mrgRegimeC_decomp {N : ℕ} (u : ℕ → ℝ) (i j : Fin N) :
    mrgRegimeC N u i j =
      (if j = i then regimeCDiag i.val else 0) +
      (if i.val = j.val + 1 then su3RunningGate j.val else 0) +
      (if j.val = i.val + 1 then u i.val else 0) := by
  unfold mrgRegimeC
  by_cases h1 : i.val = j.val
  · have hji : j = i := Fin.ext h1.symm
    have h2 : ¬ (i.val = j.val + 1) := by omega
    have h3 : ¬ (j.val = i.val + 1) := by omega
    rw [if_pos h1, if_pos hji, if_neg h2, if_neg h3]
    ring
  · have hji : j ≠ i := fun h => h1 (congrArg Fin.val h).symm
    by_cases h2 : i.val = j.val + 1
    · have h3 : ¬ (j.val = i.val + 1) := by omega
      rw [if_neg h1, if_neg hji, if_pos h2, if_pos h2, if_neg h3]
      ring
    · by_cases h3 : j.val = i.val + 1
      · rw [if_neg h1, if_neg hji, if_neg h2, if_neg h2, if_pos h3]
        ring
      · rw [if_neg h1, if_neg hji, if_neg h2, if_neg h2, if_neg h3]
        ring

private lemma subdiag_weighted_sum_le {N : ℕ} (i : Fin N) :
    (∑ j : Fin N,
      (if i.val = j.val + 1 then su3RunningGate j.val else 0) * regimeCWeight j.val) ≤
      (match i.val with
       | 0 => 0
       | k + 1 => (36 / 100 : ℝ) * regimeCWeight k) := by
  cases hi : i.val with
  | zero =>
    have hzero : ∀ j : Fin N,
        (if (0 : ℕ) = j.val + 1 then su3RunningGate j.val else 0) * regimeCWeight j.val = 0 := by
      intro j
      have hne : ¬ ((0 : ℕ) = j.val + 1) := by omega
      rw [if_neg hne, zero_mul]
    simp only [hzero, Finset.sum_const_zero, le_rfl]
  | succ k =>
    have hklt : k < N := by have := i.isLt; omega
    let jPrev : Fin N := ⟨k, hklt⟩
    have hiff : ∀ j : Fin N, (k + 1 = j.val + 1) ↔ j = jPrev := by
      intro j
      constructor
      · intro h; apply Fin.ext; dsimp [jPrev]; omega
      · intro h; subst h; rfl
    have hsum :
        (∑ j : Fin N,
          (if k + 1 = j.val + 1 then su3RunningGate j.val else 0) * regimeCWeight j.val) =
        su3RunningGate k * regimeCWeight k := by
      have hrew : ∀ j : Fin N,
          (if k + 1 = j.val + 1 then su3RunningGate j.val else 0) * regimeCWeight j.val =
          if j = jPrev then su3RunningGate k * regimeCWeight k else 0 := by
        intro j
        by_cases hj : j = jPrev
        · subst hj
          have heq : k + 1 = jPrev.val + 1 := rfl
          rw [if_pos heq, if_pos rfl]
        · have hne : ¬ (k + 1 = j.val + 1) := fun h => hj ((hiff j).mp h)
          rw [if_neg hne, if_neg hj, zero_mul]
      simp_rw [hrew]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (su3RunningGate_le_36_percent k) (regimeCWeight_nonneg k)

private lemma supdiag_weighted_sum_le {N : ℕ} {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (i : Fin N) :
    (∑ j : Fin N,
      (if j.val = i.val + 1 then u i.val else 0) * regimeCWeight j.val) ≤
      (345 / 1000 : ℝ) * regimeCWeight (i.val + 1) := by
  by_cases hlt : i.val + 1 < N
  · let jNext : Fin N := ⟨i.val + 1, hlt⟩
    have hrew : ∀ j : Fin N,
        (if j.val = i.val + 1 then u i.val else 0) * regimeCWeight j.val =
        if j = jNext then u i.val * regimeCWeight (i.val + 1) else 0 := by
      intro j
      by_cases hj : j = jNext
      · subst hj; simp [jNext]
      · have hne : j.val ≠ i.val + 1 := by
          intro h; apply hj; apply Fin.ext; exact h
        simp [hj, hne]
    simp_rw [hrew]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (hu.2 i.val) (regimeCWeight_nonneg (i.val + 1))
  · have hzero : ∀ j : Fin N,
        (if j.val = i.val + 1 then u i.val else 0) * regimeCWeight j.val = 0 := by
      intro j
      have hne : j.val ≠ i.val + 1 := by have := j.isLt; omega
      simp [hne]
    simp only [hzero, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (regimeCWeight_nonneg (i.val + 1))

/-- Infinite-lattice 3-term upper envelope obeys the `23/25` Lyapunov inequality at every index `s : ℕ`. -/
theorem infinite_shell_envelope_le (s : ℕ) :
    (match s with | 0 => 0 | k + 1 => (36 / 100 : ℝ) * regimeCWeight k) +
      regimeCDiag s * regimeCWeight s +
      (345 / 1000 : ℝ) * regimeCWeight (s + 1) ≤
      regimeCContractionFactor * regimeCWeight s := by
  match s with
  | 0 =>
    simp [regimeCDiag, regimeCWeight, regimeCContractionFactor]
    norm_num
  | 1 =>
    simp [regimeCDiag, regimeCWeight, regimeCContractionFactor]
    norm_num
  | 2 =>
    simp [regimeCDiag, regimeCWeight, regimeCContractionFactor]
    norm_num
  | 3 =>
    change (36 / 100 : ℝ) * (9 / 10) + ((56 / 1000 : ℝ) / (2 : ℝ) ^ 0) * ((11 / 20) * (7 / 10 : ℝ) ^ 0) +
      (345 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ 1) ≤ (23 / 25 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ 0)
    norm_num
  | m + 4 =>
    change (36 / 100 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ m) +
      ((56 / 1000 : ℝ) / (2 : ℝ) ^ (m + 1)) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) +
      (345 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 2)) ≤
      (23 / 25 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1))
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hdiv : (56 / 1000 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 28 / 1000 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      rw [div_le_iff₀ hpos]
      linarith
    have hpow7 : 0 ≤ (7 / 10 : ℝ) ^ m := by positivity
    have hmid :
        ((56 / 1000 : ℝ) / (2 : ℝ) ^ (m + 1)) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) ≤
        (28 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) := by
      apply mul_le_mul_of_nonneg_right hdiv
      positivity
    have hstep :
        (36 / 100 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ m) +
          (28 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) +
          (345 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 2)) ≤
          (23 / 25 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) := by
      have hring :
          (23 / 25 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) -
            ((36 / 100 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ m) +
             (28 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 1)) +
             (345 / 1000 : ℝ) * ((11 / 20) * (7 / 10 : ℝ) ^ (m + 2))) =
          (20977 / 400000 : ℝ) * (7 / 10 : ℝ) ^ m := by
        ring
      have hnonneg : 0 ≤ (20977 / 400000 : ℝ) * (7 / 10 : ℝ) ^ m :=
        mul_nonneg (by norm_num) hpow7
      linarith
    linarith

/-- **Main Analytical Row-Sum Theorem (∀ N ∈ ℕ):**
    Every row of `mrgRegimeC N u` contracts the positive weight vector `regimeCWeight`
    by at least `regimeCContractionFactor = 23 / 25 < 1`, uniformly for all `N : ℕ`. -/
theorem regimeC_weighted_row_sum_le (N : ℕ) {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (i : Fin N) :
    (∑ j : Fin N, mrgRegimeC N u i j * regimeCWeight j.val) ≤
      regimeCContractionFactor * regimeCWeight i.val := by
  have hsplit :
      (∑ j : Fin N, mrgRegimeC N u i j * regimeCWeight j.val) =
        (∑ j : Fin N, (if j = i then regimeCDiag i.val else 0) * regimeCWeight j.val) +
        (∑ j : Fin N, (if i.val = j.val + 1 then su3RunningGate j.val else 0) * regimeCWeight j.val) +
        (∑ j : Fin N, (if j.val = i.val + 1 then u i.val else 0) * regimeCWeight j.val) := by
    simp_rw [mrgRegimeC_decomp u i, add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag :
      (∑ j : Fin N, (if j = i then regimeCDiag i.val else 0) * regimeCWeight j.val) =
        regimeCDiag i.val * regimeCWeight i.val := by
    have hrew : ∀ j : Fin N,
        (if j = i then regimeCDiag i.val else 0) * regimeCWeight j.val =
        if j = i then regimeCDiag i.val * regimeCWeight i.val else 0 := by
      intro j; by_cases hj : j = i <;> simp [hj]
    simp_rw [hrew]
    simp
  have hsub := subdiag_weighted_sum_le i
  have hsup := supdiag_weighted_sum_le hu i
  have henv := infinite_shell_envelope_le i.val
  rw [hsplit, hdiag]
  linarith

/-- **Weighted `ℓ^∞` Contraction for All `N : ℕ` (Real Vectors):** -/
theorem regimeC_weighted_contraction_all_N (N : ℕ) {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (v : Fin N → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ j : Fin N, |v j| ≤ B * regimeCWeight j.val) :
    ∀ i : Fin N, |(mrgRegimeC N u).mulVec v i| ≤
      (regimeCContractionFactor * B) * regimeCWeight i.val := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin N, mrgRegimeC N u i j * v j|
      ≤ ∑ j : Fin N, |mrgRegimeC N u i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, mrgRegimeC N u i j * |v j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (mrgRegimeC_entry_nonneg hu.1 i j)]
    _ ≤ ∑ j : Fin N, mrgRegimeC N u i j * (B * regimeCWeight j.val) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hv j) (mrgRegimeC_entry_nonneg hu.1 i j)
    _ = B * ∑ j : Fin N, mrgRegimeC N u i j * regimeCWeight j.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; ring
    _ ≤ B * (regimeCContractionFactor * regimeCWeight i.val) :=
        mul_le_mul_of_nonneg_left (regimeC_weighted_row_sum_le N hu i) hB
    _ = (regimeCContractionFactor * B) * regimeCWeight i.val := by ring

/-- **Iterated `k`-Step RG Contraction for All `N : ℕ`:** -/
theorem regimeC_iterated_contraction_all_N (N : ℕ) {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (k : ℕ) (v : Fin N → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ j : Fin N, |v j| ≤ B * regimeCWeight j.val) :
    ∀ i : Fin N, |((mrgRegimeC N u ^ k).mulVec v) i| ≤
      (regimeCContractionFactor ^ k * B) * regimeCWeight i.val := by
  induction k with
  | zero =>
    intro i
    simpa [one_mul] using hv i
  | succ m ihm =>
    intro i
    have hpow : (mrgRegimeC N u ^ (m + 1)).mulVec v =
        (mrgRegimeC N u).mulVec ((mrgRegimeC N u ^ m).mulVec v) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]
    have hBm : 0 ≤ regimeCContractionFactor ^ m * B := by
      unfold regimeCContractionFactor; positivity
    have hstep := regimeC_weighted_contraction_all_N N hu
      ((mrgRegimeC N u ^ m).mulVec v) (regimeCContractionFactor ^ m * B) hBm ihm i
    calc |(mrgRegimeC N u).mulVec ((mrgRegimeC N u ^ m).mulVec v) i|
        ≤ (regimeCContractionFactor * (regimeCContractionFactor ^ m * B)) * regimeCWeight i.val := hstep
      _ = (regimeCContractionFactor ^ (m + 1) * B) * regimeCWeight i.val := by rw [pow_succ']; ring

/-- **Universal Complex Eigenvalue & Spectral-Gap Theorem for ALL `N ∈ ℕ`:**
    Every real or complex eigenvalue `λ ∈ ℂ` of `mrgRegimeC N u` satisfies
    `‖λ‖ ≤ 23 / 25` and `1 - ‖λ‖ ≥ 2 / 25 > 0` for every shell depth `N : ℕ`. -/
theorem regimeC_eigenvalue_spectral_gap_all_N (N : ℕ) {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (lam : ℂ) (v : Fin N → ℂ) (hv_ne : ∃ i₀ : Fin N, v i₀ ≠ 0)
    (heig : ∀ i : Fin N, (∑ j : Fin N, (mrgRegimeC N u i j : ℂ) * v j) = lam * v i) :
    ‖lam‖ ≤ regimeCContractionFactor ∧ regimeCUniformGap ≤ 1 - ‖lam‖ := by
  rcases hv_ne with ⟨i₀, hi₀⟩
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin N => ‖v i‖ / regimeCWeight i.val) huniv
  set B : ℝ := ‖v iMax‖ / regimeCWeight iMax.val
  have hw₀ : 0 < regimeCWeight i₀.val := regimeCWeight_pos i₀.val
  have hwMax : 0 < regimeCWeight iMax.val := regimeCWeight_pos iMax.val
  have hB_pos : 0 < B := by
    have h0pos : 0 < ‖v i₀‖ / regimeCWeight i₀.val := div_pos (norm_pos_iff.mpr hi₀) hw₀
    exact lt_of_lt_of_le h0pos (hiMax i₀ (Finset.mem_univ i₀))
  have hv_bound : ∀ j : Fin N, ‖v j‖ ≤ B * regimeCWeight j.val := by
    intro j
    have hj := hiMax j (Finset.mem_univ j)
    exact (div_le_iff₀ (regimeCWeight_pos j.val)).mp hj
  have hnorm_eq : ‖v iMax‖ = B * regimeCWeight iMax.val := by
    dsimp [B]
    exact (div_mul_cancel₀ ‖v iMax‖ (ne_of_gt hwMax)).symm
  have hlhs : ‖lam‖ * (B * regimeCWeight iMax.val) =
      ‖∑ j : Fin N, (mrgRegimeC N u iMax j : ℂ) * v j‖ := by
    rw [heig iMax, norm_mul, hnorm_eq]
  have hrhs :
      ‖∑ j : Fin N, (mrgRegimeC N u iMax j : ℂ) * v j‖ ≤
        regimeCContractionFactor * (B * regimeCWeight iMax.val) := by
    calc ‖∑ j : Fin N, (mrgRegimeC N u iMax j : ℂ) * v j‖
        ≤ ∑ j : Fin N, ‖(mrgRegimeC N u iMax j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, mrgRegimeC N u iMax j * ‖v j‖ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mrgRegimeC_entry_nonneg hu.1 iMax j)]
      _ ≤ ∑ j : Fin N, mrgRegimeC N u iMax j * (B * regimeCWeight j.val) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hv_bound j) (mrgRegimeC_entry_nonneg hu.1 iMax j)
      _ = B * ∑ j : Fin N, mrgRegimeC N u iMax j * regimeCWeight j.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _; ring
      _ ≤ B * (regimeCContractionFactor * regimeCWeight iMax.val) :=
          mul_le_mul_of_nonneg_left (regimeC_weighted_row_sum_le N hu iMax) (le_of_lt hB_pos)
      _ = regimeCContractionFactor * (B * regimeCWeight iMax.val) := by ring
  have hprod_pos : 0 < B * regimeCWeight iMax.val := mul_pos hB_pos hwMax
  have hlam : ‖lam‖ ≤ regimeCContractionFactor :=
    le_of_mul_le_mul_right (hlhs.trans_le hrhs) hprod_pos
  refine ⟨hlam, ?_⟩
  unfold regimeCContractionFactor regimeCUniformGap at *
  linarith

/-- Specialization to real eigenpairs `M v = λ v` for all `N ∈ ℕ`. -/
theorem regimeC_real_eigenvalue_gap_all_N (N : ℕ) {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (lam : ℝ) (v : Fin N → ℝ) (hv_ne : ∃ i₀ : Fin N, v i₀ ≠ 0)
    (heig : (mrgRegimeC N u).mulVec v = lam • v) :
    |lam| ≤ regimeCContractionFactor ∧ regimeCUniformGap ≤ 1 - |lam| := by
  let vc : Fin N → ℂ := fun i => (v i : ℂ)
  have hvc_ne : ∃ i₀ : Fin N, vc i₀ ≠ 0 := by
    rcases hv_ne with ⟨i₀, hi₀⟩
    exact ⟨i₀, by simpa [vc] using hi₀⟩
  have hceig : ∀ i : Fin N, (∑ j : Fin N, (mrgRegimeC N u i j : ℂ) * vc j) = (lam : ℂ) * vc i := by
    intro i
    have hi := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    dsimp only [vc]
    exact_mod_cast hi
  have h := regimeC_eigenvalue_spectral_gap_all_N N hu (lam : ℂ) vc hvc_ne hceig
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

/-- Resolvent `I - mrgRegimeC N u` has trivial kernel (`(I - M) v = 0 → v = 0`) for all `N : ℕ`. -/
theorem regimeC_one_sub_injective_all_N (N : ℕ) {u : ℕ → ℝ} (hu : ValidShellTransfer u)
    (v : Fin N → ℝ) (hker : ((1 : Matrix (Fin N) (Fin N) ℝ) - mrgRegimeC N u).mulVec v = 0) :
    v = 0 := by
  by_contra hv
  have hv_ex : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra hall
    have hall' : ∀ i₀ : Fin N, v i₀ = 0 := fun i₀ => not_not.mp ((not_exists.mp hall) i₀)
    apply hv; funext i; exact hall' i
  have heig : (mrgRegimeC N u).mulVec v = (1 : ℝ) • v := by
    funext i
    have hi := congrFun hker i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, one_smul] at hi ⊢
    linarith
  have hgap := (regimeC_real_eigenvalue_gap_all_N N hu 1 v hv_ex heig).1
  unfold regimeCContractionFactor at hgap
  norm_num at hgap

/-! ## §3. Counterexample Theorem: Constant-Gate Stretched Regime A Fails at N = 9 -/

/-- Linearly stretched contraction diagonal `[0.496 .. 0.056]` at `N = 9`. -/
def regimeADiag9 (i : Fin 9) : ℝ :=
  (496 / 1000 : ℝ) - (440 / 1000 : ℝ) * (i.val : ℝ) / 8

/-- Verified conservative rational lower bounds on `0.5 * E_{s+1}/E_s` for shells `0..7`. -/
def regimeABesselLower8 (k : ℕ) : ℝ :=
  if k = 0 then 29103 / 100000
  else if k = 1 then 33849 / 100000
  else if k = 2 then 34271 / 100000
  else if k = 3 then 2149 / 6250
  else if k = 4 then 34427 / 100000
  else if k = 5 then 2153 / 6250
  else if k = 6 then 34459 / 100000
  else 17233 / 50000

theorem regimeABesselLower8_nonneg (k : ℕ) : 0 ≤ regimeABesselLower8 k := by
  unfold regimeABesselLower8
  split_ifs <;> norm_num

/-- The `9 × 9` constant-gate stretched Regime A operator (`N* = 9` first blowup shell). -/
def mrgRegimeA9 (u : ℕ → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
    if i.val = j.val then regimeADiag9 i
    else if i.val = j.val + 1 then bridgeGateRef
    else if j.val = i.val + 1 then u i.val
    else 0

/-- Explicit strictly positive rational Collatz–Wielandt witness vector in `ℝ^9`. -/
def regimeAWitness9 (i : Fin 9) : ℝ :=
  match i.val with
  | 0 => 800 / 47
  | 1 => 1549 / 52
  | 2 => 15579 / 493
  | 3 => 2459 / 95
  | 4 => 3923 / 221
  | 5 => 1134 / 107
  | 6 => 163 / 29
  | 7 => 37 / 14
  | _ => 1

theorem regimeAWitness9_pos (i : Fin 9) : 0 < regimeAWitness9 i := by
  fin_cases i <;> (dsimp [regimeAWitness9]; norm_num)

/-- **Regime A `N = 9` Blowup Theorem (Collatz–Wielandt Strict Super-Expansion):**
    Every single component of `mrgRegimeA9 u * regimeAWitness9` strictly exceeds
    `(1005 / 1000) * regimeAWitness9 i > regimeAWitness9 i`. -/
theorem regimeA9_collatz_wielandt_blowup {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, k < 8 → regimeABesselLower8 k ≤ u k) :
    ∀ i : Fin 9,
      (1005 / 1000 : ℝ) * regimeAWitness9 i < (mrgRegimeA9 u).mulVec regimeAWitness9 i := by
  have h0 : (29103 / 100000 : ℝ) ≤ u 0 := hu 0 (by omega)
  have h1 : (33849 / 100000 : ℝ) ≤ u 1 := hu 1 (by omega)
  have h2 : (34271 / 100000 : ℝ) ≤ u 2 := hu 2 (by omega)
  have h3 : (2149 / 6250 : ℝ) ≤ u 3 := hu 3 (by omega)
  have h4 : (34427 / 100000 : ℝ) ≤ u 4 := hu 4 (by omega)
  have h5 : (2153 / 6250 : ℝ) ≤ u 5 := hu 5 (by omega)
  have h6 : (34459 / 100000 : ℝ) ≤ u 6 := hu 6 (by omega)
  have h7 : (17233 / 50000 : ℝ) ≤ u 7 := hu 7 (by omega)
  intro i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      mrgRegimeA9, regimeADiag9, bridgeGateRef, regimeAWitness9] <;>
    norm_num <;>
    linarith

/-- Nonnegativity of `mrgRegimeA9 u` entries under the Bessel lower bounds. -/
theorem mrgRegimeA9_entry_nonneg {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, k < 8 → regimeABesselLower8 k ≤ u k) (i j : Fin 9) :
    0 ≤ mrgRegimeA9 u i j := by
  unfold mrgRegimeA9
  split_ifs with h1 h2 h3
  · fin_cases i <;> (dsimp [regimeADiag9]; norm_num)
  · exact bridgeGateRef_nonneg
  · have hi8 : i.val < 8 := by have := j.isLt; omega
    exact (regimeABesselLower8_nonneg i.val).trans (hu i.val hi8)
  · exact le_rfl

/-- **Exponential Runaway of Regime A Iterates at `N = 9`:**
    For every iteration `k : ℕ` and shell `i : Fin 9`,
    `((1005 / 1000)^k) * v_i ≤ ((M_A9^k) v)_i`. -/
theorem regimeA9_iterated_blowup {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, k < 8 → regimeABesselLower8 k ≤ u k) (k : ℕ) :
    ∀ i : Fin 9,
      ((1005 / 1000 : ℝ) ^ k) * regimeAWitness9 i ≤
        ((mrgRegimeA9 u ^ k).mulVec regimeAWitness9) i := by
  induction k with
  | zero =>
    intro i; simp
  | succ m ihm =>
    intro i
    have hpow : (mrgRegimeA9 u ^ (m + 1)).mulVec regimeAWitness9 =
        (mrgRegimeA9 u).mulVec ((mrgRegimeA9 u ^ m).mulVec regimeAWitness9) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]
    have hmono :
        (mrgRegimeA9 u).mulVec (fun j => ((1005 / 1000 : ℝ) ^ m) * regimeAWitness9 j) i ≤
          (mrgRegimeA9 u).mulVec ((mrgRegimeA9 u ^ m).mulVec regimeAWitness9) i := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (ihm j) (mrgRegimeA9_entry_nonneg hu i j)
    have hlin :
        (mrgRegimeA9 u).mulVec (fun j => ((1005 / 1000 : ℝ) ^ m) * regimeAWitness9 j) i =
          ((1005 / 1000 : ℝ) ^ m) * ((mrgRegimeA9 u).mulVec regimeAWitness9 i) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    have hstep := le_of_lt (regimeA9_collatz_wielandt_blowup hu i)
    have hpow_nonneg : 0 ≤ (1005 / 1000 : ℝ) ^ m := by positivity
    calc ((1005 / 1000 : ℝ) ^ (m + 1)) * regimeAWitness9 i
        = ((1005 / 1000 : ℝ) ^ m) * ((1005 / 1000 : ℝ) * regimeAWitness9 i) := by
            rw [pow_succ']; ring
      _ ≤ ((1005 / 1000 : ℝ) ^ m) * ((mrgRegimeA9 u).mulVec regimeAWitness9 i) :=
            mul_le_mul_of_nonneg_left hstep hpow_nonneg
      _ = (mrgRegimeA9 u).mulVec (fun j => ((1005 / 1000 : ℝ) ^ m) * regimeAWitness9 j) i :=
            hlin.symm
      _ ≤ (mrgRegimeA9 u).mulVec ((mrgRegimeA9 u ^ m).mulVec regimeAWitness9) i := hmono

/-- **Impossibility of Any Positive Weighted `ℓ^∞` Contraction Norm for Regime A at `N = 9`:**
    Unlike Regime C (which contracts `regimeCWeight` by `23/25 < 1` for all `N`),
    for **every** positive weight vector `wt : Fin 9 → ℝ`, at least one row of
    `mrgRegimeA9 u` expands `wt` strictly beyond `(1005 / 1000) * wt i > wt i`. -/
theorem regimeA9_no_positive_lyapunov_weight {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, k < 8 → regimeABesselLower8 k ≤ u k)
    (wt : Fin 9 → ℝ) (hwt : ∀ i : Fin 9, 0 < wt i)
    (rho : ℝ) (hrho : rho ≤ 1005 / 1000) :
    ∃ i : Fin 9, rho * wt i < ∑ j : Fin 9, mrgRegimeA9 u i j * wt j := by
  have huniv : (Finset.univ : Finset (Fin 9)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨iMin, _, hiMin⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin 9 => wt i / regimeAWitness9 i) huniv
  set c : ℝ := wt iMin / regimeAWitness9 iMin
  have hc_pos : 0 < c := div_pos (hwt iMin) (regimeAWitness9_pos iMin)
  have hwt_ge : ∀ j : Fin 9, c * regimeAWitness9 j ≤ wt j := by
    intro j
    have hj := hiMin j (Finset.mem_univ j)
    exact (le_div_iff₀ (regimeAWitness9_pos j)).mp hj
  have hwt_eq : wt iMin = c * regimeAWitness9 iMin := by
    dsimp [c]
    exact (div_mul_cancel₀ (wt iMin) (ne_of_gt (regimeAWitness9_pos iMin))).symm
  refine ⟨iMin, ?_⟩
  have hblow := regimeA9_collatz_wielandt_blowup hu iMin
  have hsum_ge :
      c * ((mrgRegimeA9 u).mulVec regimeAWitness9 iMin) ≤
        ∑ j : Fin 9, mrgRegimeA9 u iMin j * wt j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc c * (mrgRegimeA9 u iMin j * regimeAWitness9 j)
        = mrgRegimeA9 u iMin j * (c * regimeAWitness9 j) := by ring
      _ ≤ mrgRegimeA9 u iMin j * wt j :=
          mul_le_mul_of_nonneg_left (hwt_ge j) (mrgRegimeA9_entry_nonneg hu iMin j)
  have hstrict : (1005 / 1000 : ℝ) * wt iMin < c * ((mrgRegimeA9 u).mulVec regimeAWitness9 iMin) := by
    rw [hwt_eq]
    calc (1005 / 1000 : ℝ) * (c * regimeAWitness9 iMin)
        = c * ((1005 / 1000 : ℝ) * regimeAWitness9 iMin) := by ring
      _ < c * ((mrgRegimeA9 u).mulVec regimeAWitness9 iMin) := mul_lt_mul_of_pos_left hblow hc_pos
  have hrho_le : rho * wt iMin ≤ (1005 / 1000 : ℝ) * wt iMin :=
    mul_le_mul_of_nonneg_right hrho (le_of_lt (hwt iMin))
  exact lt_of_le_of_lt hrho_le (lt_of_lt_of_le hstrict hsum_ge)

end Flavor15RegimeCMultiscaleBridge
