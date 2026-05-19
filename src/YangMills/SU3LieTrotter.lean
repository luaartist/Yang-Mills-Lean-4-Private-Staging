/-
# SU(3) matrix Lie--Trotter analytic scaffold

This file starts the analytic phase needed to upgrade the commuting additivity
lemma in `SU3NormalSubgroupLieIdeal.lean` to full additivity.  It deliberately
contains only proved matrix facts: definitions of the positive-index Trotter
step/sequence and the exact commuting specialization.  The non-commuting
Lie--Trotter limit requires separate Taylor-remainder and product-estimate
lemmas and is not stated here until those estimates are available.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic
import SU3ExponentialMap

open Matrix Complex Filter NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace SU3LieTrotter

set_option maxHeartbeats 800000

abbrev SU3Mat := Matrix (Fin 3) (Fin 3) ℂ

lemma norm_real_smul_le (r : ℝ) (X : SU3Mat) : ‖r • X‖ ≤ ‖r‖ * ‖X‖ := by
  change ‖(r : ℂ) • X‖ ≤ ‖r‖ * ‖X‖
  rw [norm_smul, Complex.norm_real]

noncomputable section

/-! ### Positive-index Trotter sequence -/

/-- The single Lie--Trotter product step with denominator `n + 1`, avoiding the
zero denominator that would arise from indexing directly by `n`. -/
def trotterStep (X Y : SU3Mat) (t : ℝ) (n : ℕ) : SU3Mat :=
  NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X) *
    NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)

/-- The positive-index Lie--Trotter sequence
`(exp(tX/(n+1)) * exp(tY/(n+1)))^(n+1)`. -/
def trotterSeq (X Y : SU3Mat) (t : ℝ) (n : ℕ) : SU3Mat :=
  trotterStep X Y t n ^ (n + 1)

/-! ### Exact commuting specialization -/

/-- For commuting matrices, one Trotter step is exactly the exponential of the
scaled sum.  This is the matrix specialization of `exp_add_of_commute`. -/
lemma trotterStep_commute (X Y : SU3Mat) (t : ℝ) (n : ℕ) (hComm : Commute X Y) :
    trotterStep X Y t n =
      NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y)) := by
  unfold trotterStep
  have h_arg :
      ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y)
        = ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
          ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y := by
    exact smul_add _ _ _
  rw [h_arg]
  have hComm_scaled :
      Commute (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)
        (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y) :=
    (hComm.smul_left ((t / ((n + 1 : ℕ) : ℝ)) : ℝ)).smul_right
      ((t / ((n + 1 : ℕ) : ℝ)) : ℝ)
  exact (Matrix.exp_add_of_commute _ _ hComm_scaled).symm

/-- The scalar identity behind the positive-index Trotter normalization. -/
lemma succ_mul_div_cancel (t : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (t / ((n + 1 : ℕ) : ℝ)) = t := by
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

/-- Raising the exponential of the normalized sum to the positive index recovers
the exponential at time `t`. -/
lemma scaled_sum_exp_pow_succ (X Y : SU3Mat) (t : ℝ) (n : ℕ) :
    (NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))) ^ (n + 1) =
      NormedSpace.exp (t • (X + Y)) := by
  rw [← Matrix.exp_nsmul]
  congr 1
  ext i j
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  simp [Matrix.smul_apply]
  field_simp [hne]

/-- For commuting matrices, the Trotter sequence is already exactly constant at
`exp (t • (X + Y))`.  The full non-commuting theorem will replace this exact
identity by a genuine `Tendsto` statement. -/
lemma trotterSeq_commute (X Y : SU3Mat) (t : ℝ) (n : ℕ) (hComm : Commute X Y) :
    trotterSeq X Y t n = NormedSpace.exp (t • (X + Y)) := by
  unfold trotterSeq
  rw [trotterStep_commute X Y t n hComm]
  rw [← Matrix.exp_nsmul]
  congr 1
  ext i j
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  simp [Matrix.smul_apply]
  field_simp [hne]

/-! ### Basic norm controls -/

/-- The norm of a single Trotter step is bounded by the product of the norms of
its two exponential factors. -/
lemma norm_trotterStep_le (X Y : SU3Mat) (t : ℝ) (n : ℕ) :
    ‖trotterStep X Y t n‖ ≤
      ‖NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ *
        ‖NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ := by
  unfold trotterStep
  exact norm_mul_le (NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X))
    (NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y))

/-- The norm of the Trotter sequence is bounded by the corresponding power of
the norm of one Trotter step. -/
lemma norm_trotterSeq_le_pow_step (X Y : SU3Mat) (t : ℝ) (n : ℕ) :
    ‖trotterSeq X Y t n‖ ≤ ‖trotterStep X Y t n‖ ^ (n + 1) := by
  unfold trotterSeq
  exact norm_pow_le (trotterStep X Y t n) (n + 1)

/-! ### Telescoping product-difference backbone -/

/-- One-step noncommutative product-difference recurrence. -/
lemma pow_succ_sub_pow_succ (A B : SU3Mat) (n : ℕ) :
    A ^ (n + 1) - B ^ (n + 1) =
      A * (A ^ n - B ^ n) + (A - B) * B ^ n := by
  rw [pow_succ', pow_succ']
  noncomm_ring

/-- Left multiplication advances the `A`-power in a telescoping summand. -/
lemma left_mul_telescope_term (A B : SU3Mat) {n k : ℕ} (hk : k < n) :
    A * (A ^ (n - 1 - k) * (A - B) * B ^ k) =
      A ^ (n - k) * (A - B) * B ^ k := by
  have hpow : n - k = (n - 1 - k) + 1 := by omega
  rw [hpow, pow_succ']
  simp [mul_assoc]

/-- Algebraic telescoping identity for powers in the noncommutative matrix ring. -/
lemma pow_sub_pow_factorization (A B : SU3Mat) (n : ℕ) :
    A ^ n - B ^ n =
  (Finset.range n).sum (fun k => A ^ (n - 1 - k) * (A - B) * B ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ_sub_pow_succ]
      rw [ih]
      rw [Finset.mul_sum]
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        exact left_mul_telescope_term A B (Finset.mem_range.mp hk)
      · simp

/-- Telescoping norm bound before compressing the finite sum to a max-bound. -/
lemma norm_pow_sub_pow_le_sum (A B : SU3Mat) (n : ℕ) :
    ‖A ^ n - B ^ n‖ ≤
      (Finset.range n).sum (fun k =>
        ‖A‖ ^ (n - 1 - k) * ‖A - B‖ * ‖B‖ ^ k) := by
  rw [pow_sub_pow_factorization]
  calc
    ‖(Finset.range n).sum (fun k => A ^ (n - 1 - k) * (A - B) * B ^ k)‖
        ≤ (Finset.range n).sum (fun k => ‖A ^ (n - 1 - k) * (A - B) * B ^ k‖) :=
          norm_sum_le _ _
    _ ≤ (Finset.range n).sum (fun k =>
        ‖A‖ ^ (n - 1 - k) * ‖A - B‖ * ‖B‖ ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          calc
            ‖A ^ (n - 1 - k) * (A - B) * B ^ k‖
                ≤ ‖A ^ (n - 1 - k) * (A - B)‖ * ‖B ^ k‖ := norm_mul_le _ _
            _ ≤ (‖A‖ ^ (n - 1 - k) * ‖A - B‖) * ‖B‖ ^ k := by
              have hleft : ‖A ^ (n - 1 - k) * (A - B)‖ ≤
                  ‖A‖ ^ (n - 1 - k) * ‖A - B‖ := by
                exact (norm_mul_le _ _).trans <|
                  mul_le_mul (norm_pow_le A (n - 1 - k)) le_rfl
                    (norm_nonneg _) (by positivity)
              exact mul_le_mul hleft (norm_pow_le B k) (norm_nonneg _)
                (mul_nonneg (by positivity) (norm_nonneg _))
            _ = ‖A‖ ^ (n - 1 - k) * ‖A - B‖ * ‖B‖ ^ k := by ring

/-- Standard telescoping product-difference norm bound under the operator matrix
norm. -/
lemma norm_pow_sub_pow_le (A B : SU3Mat) (n : ℕ) :
    ‖A ^ n - B ^ n‖ ≤
      (n : ℝ) * (max ‖A‖ ‖B‖) ^ (n - 1) * ‖A - B‖ := by
  let M : ℝ := max ‖A‖ ‖B‖
  have hsum := norm_pow_sub_pow_le_sum A B n
  refine hsum.trans ?_
  calc
    (Finset.range n).sum (fun k => ‖A‖ ^ (n - 1 - k) * ‖A - B‖ * ‖B‖ ^ k)
        ≤ (Finset.range n).sum (fun _ => M ^ (n - 1) * ‖A - B‖) := by
          apply Finset.sum_le_sum
          intro k hk
          have hklt : k < n := Finset.mem_range.mp hk
          have hpow_add : n - 1 - k + k = n - 1 := by omega
          calc
            ‖A‖ ^ (n - 1 - k) * ‖A - B‖ * ‖B‖ ^ k
                ≤ M ^ (n - 1 - k) * ‖A - B‖ * M ^ k := by
                  gcongr
                  · exact le_max_left ‖A‖ ‖B‖
                  · exact le_max_right ‖A‖ ‖B‖
            _ = M ^ (n - 1) * ‖A - B‖ := by
              rw [mul_assoc, mul_comm ‖A - B‖ (M ^ k), ← mul_assoc, ← pow_add, hpow_add]
    _ = (n : ℝ) * M ^ (n - 1) * ‖A - B‖ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Product-difference control specialized to the positive-index Trotter
sequence.  The global error is bounded by the local one-step error against the
single exponential of the normalized sum. -/
lemma norm_trotterSeq_sub_exp_le_step_error (X Y : SU3Mat) (t : ℝ) (n : ℕ) :
    ‖trotterSeq X Y t n - NormedSpace.exp (t • (X + Y))‖ ≤
      (((n + 1 : ℕ) : ℝ) *
        (max ‖trotterStep X Y t n‖
          ‖NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖) ^ n *
        ‖trotterStep X Y t n -
          NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖) := by
  let B : SU3Mat := NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))
  have hpow := scaled_sum_exp_pow_succ X Y t n
  unfold trotterSeq
  rw [← hpow]
  simpa [B, Nat.add_sub_cancel_right] using
    norm_pow_sub_pow_le (trotterStep X Y t n) B (n + 1)

/-- In the commuting case, the specialized telescoping bound collapses because
the local one-step error is zero. -/
lemma norm_trotterSeq_sub_exp_commute_le_zero (X Y : SU3Mat) (t : ℝ) (n : ℕ)
    (hComm : Commute X Y) :
    ‖trotterSeq X Y t n - NormedSpace.exp (t • (X + Y))‖ ≤ 0 := by
  have hbound := norm_trotterSeq_sub_exp_le_step_error X Y t n
  have hstep :
      ‖trotterStep X Y t n -
        NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖ = 0 := by
    rw [trotterStep_commute X Y t n hComm]
    simp
  exact hbound.trans (by rw [hstep]; simp)

/-- Exact Taylor decomposition of the matrix exponential after the linear term. -/
lemma exp_eq_one_add_self_add_tsum_tail (Z : SU3Mat) :
    NormedSpace.exp Z =
  1 + Z + (∑' m : ℕ, ((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2)) := by
  have hs : Summable fun n : ℕ => (((Nat.factorial n : ℂ)⁻¹) • Z ^ n : SU3Mat) := by
    simpa only [Nat.factorial] using NormedSpace.expSeries_summable' (𝕂 := ℂ) Z
  rw [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • Z ^ n) =
    1 + Z + (∑' m : ℕ, ((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2))
  rw [← Summable.sum_add_tsum_nat_add 2 hs]
  norm_num [Finset.sum_range_succ]

/-- Exact form of the Taylor remainder after subtracting `1 + Z`. -/
lemma exp_sub_one_sub_self_eq_tsum_tail (Z : SU3Mat) :
    NormedSpace.exp Z - (1 + Z) =
  ∑' m : ℕ, ((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2) := by
  rw [exp_eq_one_add_self_add_tsum_tail Z]
  abel

/-- The scalar constant controlling the quadratic Taylor remainder on the unit ball. -/
noncomputable def expTaylorQuadraticConstant : ℝ :=
  ∑' m : ℕ, ‖((Nat.factorial (m + 2) : ℂ)⁻¹)‖

lemma summable_expTaylorQuadraticScalar :
    Summable fun m : ℕ => ‖((Nat.factorial (m + 2) : ℂ)⁻¹)‖ := by
  have h0 : Summable fun n : ℕ => ‖((Nat.factorial n : ℂ)⁻¹)‖ := by
    simpa [Nat.factorial] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (𝔸 := ℂ) (1 : ℂ))
  simpa using (summable_nat_add_iff 2).mpr h0

lemma exp_tail_term_norm_le_quadratic (Z : SU3Mat) (hZ : ‖Z‖ ≤ 1) (m : ℕ) :
  ‖(((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2) : SU3Mat)‖ ≤
      ‖((Nat.factorial (m + 2) : ℂ)⁻¹)‖ * ‖Z‖ ^ 2 := by
  rw [norm_smul]
  gcongr
  calc
    ‖Z ^ (m + 2)‖ ≤ ‖Z‖ ^ (m + 2) := norm_pow_le Z (m + 2)
    _ ≤ ‖Z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg Z) hZ (by omega)

/-- Quadratic Taylor remainder bound for the matrix exponential on the unit ball. -/
lemma exp_sub_one_sub_self_norm_le_quadratic (Z : SU3Mat) (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z - (1 + Z)‖ ≤ expTaylorQuadraticConstant * ‖Z‖ ^ 2 := by
  rw [exp_sub_one_sub_self_eq_tsum_tail Z]
  have htail : Summable fun m : ℕ =>
      ‖(((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2) : SU3Mat)‖ := by
    have h0 : Summable fun n : ℕ =>
        ‖(((Nat.factorial n : ℂ)⁻¹) • Z ^ n : SU3Mat)‖ := by
      simpa [Nat.factorial] using NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Z
    simpa using (summable_nat_add_iff 2).mpr h0
  have hscalar := summable_expTaylorQuadraticScalar
  have hright : Summable fun m : ℕ =>
      ‖((Nat.factorial (m + 2) : ℂ)⁻¹)‖ * ‖Z‖ ^ 2 :=
    hscalar.mul_right _
  calc
    ‖∑' m : ℕ, ((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2)‖
      ≤ ∑' m : ℕ, ‖(((Nat.factorial (m + 2) : ℂ)⁻¹) • Z ^ (m + 2) : SU3Mat)‖ :=
          norm_tsum_le_tsum_norm htail
    _ ≤ ∑' m : ℕ, ‖((Nat.factorial (m + 2) : ℂ)⁻¹)‖ * ‖Z‖ ^ 2 :=
          htail.tsum_le_tsum (exp_tail_term_norm_le_quadratic Z hZ) hright
    _ = expTaylorQuadraticConstant * ‖Z‖ ^ 2 := by
          rw [hscalar.tsum_mul_right (‖Z‖ ^ 2), expTaylorQuadraticConstant]

lemma expTaylorQuadraticConstant_nonneg : 0 ≤ expTaylorQuadraticConstant := by
  unfold expTaylorQuadraticConstant
  exact tsum_nonneg fun _ => norm_nonneg _

/-- Exact one-step product error decomposition into the bilinear term and three
Taylor remainders. -/
lemma exp_mul_exp_sub_exp_add_eq (U V : SU3Mat) :
    NormedSpace.exp U * NormedSpace.exp V - NormedSpace.exp (U + V) =
      U * V
        + (NormedSpace.exp U - (1 + U)) *
          (1 + V + (NormedSpace.exp V - (1 + V)))
        + (1 + U) * (NormedSpace.exp V - (1 + V))
        - (NormedSpace.exp (U + V) - (1 + (U + V))) := by
  noncomm_ring

/-- A local quadratic bound for the one-step product error on the unit ball. -/
lemma norm_exp_mul_exp_sub_exp_add_le_quadratic (U V : SU3Mat)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : ‖U + V‖ ≤ 1) :
    ‖NormedSpace.exp U * NormedSpace.exp V - NormedSpace.exp (U + V)‖ ≤
      ‖U‖ * ‖V‖
        + expTaylorQuadraticConstant * ‖U‖ ^ 2 *
          (1 + ‖V‖ + expTaylorQuadraticConstant * ‖V‖ ^ 2)
        + (1 + ‖U‖) * (expTaylorQuadraticConstant * ‖V‖ ^ 2)
        + expTaylorQuadraticConstant * ‖U + V‖ ^ 2 := by
  let RU : SU3Mat := NormedSpace.exp U - (1 + U)
  let RV : SU3Mat := NormedSpace.exp V - (1 + V)
  let RW : SU3Mat := NormedSpace.exp (U + V) - (1 + (U + V))
  have hC : 0 ≤ expTaylorQuadraticConstant := expTaylorQuadraticConstant_nonneg
  have hRU : ‖RU‖ ≤ expTaylorQuadraticConstant * ‖U‖ ^ 2 := by
    simpa [RU] using exp_sub_one_sub_self_norm_le_quadratic U hU
  have hRV : ‖RV‖ ≤ expTaylorQuadraticConstant * ‖V‖ ^ 2 := by
    simpa [RV] using exp_sub_one_sub_self_norm_le_quadratic V hV
  have hRW : ‖RW‖ ≤ expTaylorQuadraticConstant * ‖U + V‖ ^ 2 := by
    simpa [RW] using exp_sub_one_sub_self_norm_le_quadratic (U + V) hUV
  have hOneVRV : ‖(1 : SU3Mat) + V + RV‖ ≤
      1 + ‖V‖ + expTaylorQuadraticConstant * ‖V‖ ^ 2 := by
    calc
      ‖(1 : SU3Mat) + V + RV‖ ≤ ‖(1 : SU3Mat) + V‖ + ‖RV‖ := norm_add_le _ _
      _ ≤ (‖(1 : SU3Mat)‖ + ‖V‖) + expTaylorQuadraticConstant * ‖V‖ ^ 2 := by
        exact add_le_add (norm_add_le _ _) hRV
      _ = 1 + ‖V‖ + expTaylorQuadraticConstant * ‖V‖ ^ 2 := by
        rw [norm_one]
  have hOneU : ‖(1 : SU3Mat) + U‖ ≤ 1 + ‖U‖ := by
    calc
      ‖(1 : SU3Mat) + U‖ ≤ ‖(1 : SU3Mat)‖ + ‖U‖ := norm_add_le _ _
      _ = 1 + ‖U‖ := by rw [norm_one]
  have hUVmul : ‖U * V‖ ≤ ‖U‖ * ‖V‖ := norm_mul_le U V
  have hRUterm : ‖RU * ((1 : SU3Mat) + V + RV)‖ ≤
      expTaylorQuadraticConstant * ‖U‖ ^ 2 *
        (1 + ‖V‖ + expTaylorQuadraticConstant * ‖V‖ ^ 2) := by
    calc
      ‖RU * ((1 : SU3Mat) + V + RV)‖ ≤ ‖RU‖ * ‖(1 : SU3Mat) + V + RV‖ :=
        norm_mul_le _ _
      _ ≤ (expTaylorQuadraticConstant * ‖U‖ ^ 2) *
          (1 + ‖V‖ + expTaylorQuadraticConstant * ‖V‖ ^ 2) := by
        exact mul_le_mul hRU hOneVRV (norm_nonneg _)
          (mul_nonneg hC (sq_nonneg _))
  have hRVterm : ‖((1 : SU3Mat) + U) * RV‖ ≤
      (1 + ‖U‖) * (expTaylorQuadraticConstant * ‖V‖ ^ 2) := by
    calc
      ‖((1 : SU3Mat) + U) * RV‖ ≤ ‖(1 : SU3Mat) + U‖ * ‖RV‖ := norm_mul_le _ _
      _ ≤ (1 + ‖U‖) * (expTaylorQuadraticConstant * ‖V‖ ^ 2) := by
        exact mul_le_mul hOneU hRV (norm_nonneg _) (by positivity)
  have htri :
      ‖U * V + RU * ((1 : SU3Mat) + V + RV) + ((1 : SU3Mat) + U) * RV - RW‖ ≤
        ‖U * V‖ + ‖RU * ((1 : SU3Mat) + V + RV)‖ + ‖((1 : SU3Mat) + U) * RV‖ +
          ‖RW‖ := by
    have h1 :
        ‖U * V + RU * ((1 : SU3Mat) + V + RV) + ((1 : SU3Mat) + U) * RV - RW‖ ≤
          ‖U * V + RU * ((1 : SU3Mat) + V + RV) + ((1 : SU3Mat) + U) * RV‖ + ‖RW‖ := by
      simpa [sub_eq_add_neg] using
        norm_add_le (U * V + RU * ((1 : SU3Mat) + V + RV) + ((1 : SU3Mat) + U) * RV) (-RW)
    have h2 :
        ‖U * V + RU * ((1 : SU3Mat) + V + RV) + ((1 : SU3Mat) + U) * RV‖ ≤
          ‖U * V + RU * ((1 : SU3Mat) + V + RV)‖ + ‖((1 : SU3Mat) + U) * RV‖ :=
      norm_add_le _ _
    have h3 :
        ‖U * V + RU * ((1 : SU3Mat) + V + RV)‖ ≤
          ‖U * V‖ + ‖RU * ((1 : SU3Mat) + V + RV)‖ :=
      norm_add_le _ _
    linarith
  rw [exp_mul_exp_sub_exp_add_eq U V]
  change ‖U * V + RU * ((1 : SU3Mat) + V + RV) + ((1 : SU3Mat) + U) * RV - RW‖ ≤
    ‖U‖ * ‖V‖
      + expTaylorQuadraticConstant * ‖U‖ ^ 2 *
        (1 + ‖V‖ + expTaylorQuadraticConstant * ‖V‖ ^ 2)
      + (1 + ‖U‖) * (expTaylorQuadraticConstant * ‖V‖ ^ 2)
      + expTaylorQuadraticConstant * ‖U + V‖ ^ 2
  linarith

/-- The local Trotter one-step error is quadratically controlled whenever the
normalized inputs lie in the unit ball. -/
lemma norm_trotterStep_sub_scaled_sum_exp_le_quadratic (X Y : SU3Mat) (t : ℝ) (n : ℕ)
    (hX : ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ ≤ 1)
    (hY : ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1)
    (hXY : ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
        ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1) :
    ‖trotterStep X Y t n -
        NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖ ≤
      ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ *
        ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖
        + expTaylorQuadraticConstant *
          ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ ^ 2 *
          (1 + ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖
            + expTaylorQuadraticConstant *
              ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ^ 2)
        + (1 + ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖) *
          (expTaylorQuadraticConstant *
            ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ^ 2)
        + expTaylorQuadraticConstant *
          ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
            ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ^ 2 := by
  have harg :
      ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y) =
        ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
          ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y := by
    exact smul_add _ _ _
  unfold trotterStep
  rw [harg]
  exact norm_exp_mul_exp_sub_exp_add_le_quadratic _ _ hX hY hXY

/-! ### Scalar asymptotics for normalized Trotter inputs -/

/-- The normalized scalar `t / (n + 1)` tends to zero. -/
lemma scalar_div_succ_tendsto_zero (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)

/-- The norms of normalized Trotter arguments tend to zero. -/
lemma norm_scaled_trotter_arg_tendsto_zero (X : SU3Mat) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖) atTop (𝓝 0) := by
  have hnorm :
      Filter.Tendsto (fun n : ℕ => ‖t / ((n + 1 : ℕ) : ℝ)‖) atTop (𝓝 0) := by
    simpa using (scalar_div_succ_tendsto_zero t).norm
  have hmul :
      Filter.Tendsto (fun n : ℕ => ‖t / ((n + 1 : ℕ) : ℝ)‖ * ‖X‖) atTop (𝓝 0) := by
    simpa using hnorm.mul tendsto_const_nhds
  exact squeeze_zero (fun n : ℕ => norm_nonneg _) (fun n : ℕ => norm_real_smul_le _ X) hmul

/-- Every normalized Trotter argument is eventually in the unit ball. -/
lemma eventually_norm_scaled_trotter_arg_le_one (X : SU3Mat) (t : ℝ) :
    ∀ᶠ n in atTop, ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ ≤ 1 := by
  exact (norm_scaled_trotter_arg_tendsto_zero X t).eventually_le_const zero_lt_one

/-- The normalized sum argument is eventually in the unit ball. -/
lemma eventually_norm_scaled_trotter_sum_arg_le_one (X Y : SU3Mat) (t : ℝ) :
    ∀ᶠ n in atTop,
      ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
        ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1 := by
  filter_upwards [eventually_norm_scaled_trotter_arg_le_one (X + Y) t] with n hn
  have hEq :
      ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y) =
        ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
          ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y := by
    exact smul_add _ _ _
  rw [← hEq]
  exact hn

/-- The three unit-ball hypotheses needed by the local quadratic Trotter bound
hold eventually along the positive-index normalization. -/
lemma eventually_unit_ball_trotter_inputs (X Y : SU3Mat) (t : ℝ) :
    ∀ᶠ n in atTop,
      ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ ≤ 1 ∧
      ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1 ∧
      ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
        ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1 := by
  filter_upwards [eventually_norm_scaled_trotter_arg_le_one X t,
    eventually_norm_scaled_trotter_arg_le_one Y t,
    eventually_norm_scaled_trotter_sum_arg_le_one X Y t] with n hX hY hXY
  exact ⟨hX, hY, hXY⟩

/-! ### Local quadratic step-error asymptotics -/

/-- A conservative scalar constant controlling the local one-step Trotter error
at scale `(n + 1)⁻²`. -/
noncomputable def trotterStepQuadraticConstant (X Y : SU3Mat) (t : ℝ) : ℝ :=
  let a : ℝ := ‖t‖ * ‖X‖
  let b : ℝ := ‖t‖ * ‖Y‖
  let c : ℝ := ‖t‖ * ‖X + Y‖
  a * b + expTaylorQuadraticConstant * a ^ 2 * (2 + expTaylorQuadraticConstant)
    + 2 * expTaylorQuadraticConstant * b ^ 2
    + expTaylorQuadraticConstant * c ^ 2

lemma trotterStepQuadraticConstant_nonneg (X Y : SU3Mat) (t : ℝ) :
    0 ≤ trotterStepQuadraticConstant X Y t := by
  unfold trotterStepQuadraticConstant
  have hC : 0 ≤ expTaylorQuadraticConstant := expTaylorQuadraticConstant_nonneg
  positivity

/-- Under the eventual unit-ball hypotheses, the local Trotter step error is
bounded by an explicit constant times `(n + 1)⁻²`. -/
lemma norm_trotterStep_sub_scaled_sum_exp_le_const_div_sq_of_unit_ball
    (X Y : SU3Mat) (t : ℝ) (n : ℕ)
    (hX : ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ ≤ 1)
    (hY : ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1)
    (hXY : ‖(((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X +
        ((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • Y)‖ ≤ 1) :
    ‖trotterStep X Y t n -
        NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖ ≤
      trotterStepQuadraticConstant X Y t / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  let d : ℝ := ((n + 1 : ℕ) : ℝ)
  let s : ℝ := t / d
  let A : ℝ := ‖s • X‖
  let B : ℝ := ‖s • Y‖
  let S : ℝ := ‖s • X + s • Y‖
  let C : ℝ := expTaylorQuadraticConstant
  let a : ℝ := ‖t‖ * ‖X‖
  let b : ℝ := ‖t‖ * ‖Y‖
  let c : ℝ := ‖t‖ * ‖X + Y‖
  have hdpos : 0 < d := by
    dsimp [d]
    positivity
  have hdne : d ≠ 0 := ne_of_gt hdpos
  have hC : 0 ≤ C := by
    dsimp [C]
    exact expTaylorQuadraticConstant_nonneg
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact norm_nonneg _
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact norm_nonneg _
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact norm_nonneg _
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    positivity
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hs_norm : ‖s‖ = ‖t‖ / d := by
    simp [s, Real.norm_eq_abs, abs_of_pos hdpos]
  have hA_le : A ≤ a / d := by
    calc
      A = ‖s • X‖ := rfl
      _ ≤ ‖s‖ * ‖X‖ := norm_real_smul_le _ _
      _ = a / d := by
        rw [hs_norm]
        dsimp [a]
        ring
  have hB_le : B ≤ b / d := by
    calc
      B = ‖s • Y‖ := rfl
      _ ≤ ‖s‖ * ‖Y‖ := norm_real_smul_le _ _
      _ = b / d := by
        rw [hs_norm]
        dsimp [b]
        ring
  have hS_le : S ≤ c / d := by
    calc
      S = ‖s • X + s • Y‖ := rfl
      _ = ‖s • (X + Y)‖ := (congrArg norm (smul_add s X Y)).symm
      _ ≤ ‖s‖ * ‖X + Y‖ := norm_real_smul_le _ _
      _ = c / d := by
        rw [hs_norm]
        dsimp [c]
        ring
  have hA_unit : A ≤ 1 := by
    simpa [A, s, d] using hX
  have hB_unit : B ≤ 1 := by
    simpa [B, s, d] using hY
  have hS_unit : S ≤ 1 := by
    simpa [S, s, d] using hXY
  have ha_div_nonneg : 0 ≤ a / d := div_nonneg ha_nonneg hdpos.le
  have hb_div_nonneg : 0 ≤ b / d := div_nonneg hb_nonneg hdpos.le
  have hc_div_nonneg : 0 ≤ c / d := div_nonneg hc_nonneg hdpos.le
  have hA_sq : A ^ 2 ≤ (a / d) ^ 2 :=
    (sq_le_sq₀ hA_nonneg ha_div_nonneg).2 hA_le
  have hB_sq : B ^ 2 ≤ (b / d) ^ 2 :=
    (sq_le_sq₀ hB_nonneg hb_div_nonneg).2 hB_le
  have hS_sq : S ^ 2 ≤ (c / d) ^ 2 :=
    (sq_le_sq₀ hS_nonneg hc_div_nonneg).2 hS_le
  have hB_sq_unit : B ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ hB_nonneg zero_le_one).2 hB_unit
  have hAB : A * B ≤ (a * b) / d ^ 2 := by
    calc
      A * B ≤ (a / d) * (b / d) :=
        mul_le_mul hA_le hB_le hB_nonneg ha_div_nonneg
      _ = (a * b) / d ^ 2 := by
        field_simp [hdne]
  have hparen : 1 + B + C * B ^ 2 ≤ 2 + C := by
    have hCB : C * B ^ 2 ≤ C := by
      simpa using mul_le_mul_of_nonneg_left hB_sq_unit hC
    nlinarith
  have hparen_nonneg : 0 ≤ 1 + B + C * B ^ 2 := by positivity
  have hterm2 : C * A ^ 2 * (1 + B + C * B ^ 2) ≤
      (C * a ^ 2 * (2 + C)) / d ^ 2 := by
    calc
      C * A ^ 2 * (1 + B + C * B ^ 2)
          ≤ C * (a / d) ^ 2 * (2 + C) := by
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hA_sq hC)
              hparen hparen_nonneg (mul_nonneg hC (sq_nonneg _))
      _ = (C * a ^ 2 * (2 + C)) / d ^ 2 := by
        field_simp [hdne]
  have hterm3 : (1 + A) * (C * B ^ 2) ≤ (2 * C * b ^ 2) / d ^ 2 := by
    have hOneA : 1 + A ≤ 2 := by nlinarith
    calc
      (1 + A) * (C * B ^ 2) ≤ 2 * (C * (b / d) ^ 2) := by
        exact mul_le_mul hOneA (mul_le_mul_of_nonneg_left hB_sq hC)
          (mul_nonneg hC (sq_nonneg _)) (by norm_num)
      _ = (2 * C * b ^ 2) / d ^ 2 := by
        field_simp [hdne]
  have hterm4 : C * S ^ 2 ≤ (C * c ^ 2) / d ^ 2 := by
    calc
      C * S ^ 2 ≤ C * (c / d) ^ 2 := mul_le_mul_of_nonneg_left hS_sq hC
      _ = (C * c ^ 2) / d ^ 2 := by
        field_simp [hdne]
  have hlocal := norm_trotterStep_sub_scaled_sum_exp_le_quadratic X Y t n hX hY hXY
  refine hlocal.trans ?_
  change A * B + C * A ^ 2 * (1 + B + C * B ^ 2) +
      (1 + A) * (C * B ^ 2) + C * S ^ 2 ≤
    trotterStepQuadraticConstant X Y t / d ^ 2
  calc
    A * B + C * A ^ 2 * (1 + B + C * B ^ 2) +
        (1 + A) * (C * B ^ 2) + C * S ^ 2
        ≤ (a * b) / d ^ 2 + (C * a ^ 2 * (2 + C)) / d ^ 2 +
          (2 * C * b ^ 2) / d ^ 2 + (C * c ^ 2) / d ^ 2 := by
          linarith
    _ = trotterStepQuadraticConstant X Y t / d ^ 2 := by
      simp [trotterStepQuadraticConstant, a, b, c, C]
      ring

/-- The local `(n + 1)⁻²` step-error bound holds eventually, because the
normalized inputs eventually satisfy the unit-ball hypotheses. -/
lemma eventually_norm_trotterStep_sub_scaled_sum_exp_le_const_div_sq
    (X Y : SU3Mat) (t : ℝ) :
    ∀ᶠ n in atTop,
      ‖trotterStep X Y t n -
          NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖ ≤
        trotterStepQuadraticConstant X Y t / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  filter_upwards [eventually_unit_ball_trotter_inputs X Y t] with n h
  exact norm_trotterStep_sub_scaled_sum_exp_le_const_div_sq_of_unit_ball
    X Y t n h.1 h.2.1 h.2.2

/-! ### Skew-Hermitian unitarity and the global Trotter limit -/

lemma real_smul_skew {X : SU3Mat} (hX : Xᴴ = -X) (r : ℝ) :
    (r • X)ᴴ = -(r • X) := by
  rw [Matrix.conjTranspose_smul, hX]
  simp

lemma add_skew {X Y : SU3Mat} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (X + Y)ᴴ = -(X + Y) := by
  rw [Matrix.conjTranspose_add, hX, hY, neg_add]

lemma norm_eq_one_of_mem_unitaryGroup (U : SU3Mat)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) : ‖U‖ = 1 := by
  simpa [Matrix.unitaryGroup] using (CStarRing.norm_of_mem_unitary (E := SU3Mat) hU)

lemma norm_exp_eq_one_of_skew (Z : SU3Mat) (hZ : Zᴴ = -Z) :
    ‖NormedSpace.exp Z‖ = 1 := by
  exact norm_eq_one_of_mem_unitaryGroup (NormedSpace.exp Z)
    (SU3ExponentialMap.exp_mem_unitaryGroup_of_skew Z hZ)

lemma norm_exp_scaled_eq_one_of_skew {X : SU3Mat} (hX : Xᴴ = -X) (t : ℝ) (n : ℕ) :
    ‖NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • X)‖ = 1 := by
  exact norm_exp_eq_one_of_skew _ (real_smul_skew hX _)

lemma trotterStep_mem_unitaryGroup_of_skew {X Y : SU3Mat} (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) (n : ℕ) : trotterStep X Y t n ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  unfold trotterStep
  exact (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem
    (SU3ExponentialMap.exp_mem_unitaryGroup_of_skew _ (real_smul_skew hX _))
    (SU3ExponentialMap.exp_mem_unitaryGroup_of_skew _ (real_smul_skew hY _))

lemma norm_trotterStep_eq_one_of_skew {X Y : SU3Mat} (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) (n : ℕ) : ‖trotterStep X Y t n‖ = 1 := by
  exact norm_eq_one_of_mem_unitaryGroup _ (trotterStep_mem_unitaryGroup_of_skew hX hY t n)

lemma norm_scaled_sum_exp_eq_one_of_skew {X Y : SU3Mat} (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) (n : ℕ) :
    ‖NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖ = 1 := by
  exact norm_exp_eq_one_of_skew _ (real_smul_skew (add_skew hX hY) _)

lemma max_norm_trotter_factor_eq_one_of_skew {X Y : SU3Mat} (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) (n : ℕ) :
    max ‖trotterStep X Y t n‖
        ‖NormedSpace.exp (((t / ((n + 1 : ℕ) : ℝ)) : ℝ) • (X + Y))‖ = 1 := by
  rw [norm_trotterStep_eq_one_of_skew hX hY t n,
    norm_scaled_sum_exp_eq_one_of_skew hX hY t n, max_self]

theorem trotterSeq_tendsto_exp_of_skew (X Y : SU3Mat) (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => trotterSeq X Y t n) atTop
      (𝓝 (NormedSpace.exp (t • (X + Y)))) := by
  let K : ℝ := trotterStepQuadraticConstant X Y t
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact trotterStepQuadraticConstant_nonneg X Y t
  have hglobal : ∀ᶠ n in atTop,
      ‖trotterSeq X Y t n - NormedSpace.exp (t • (X + Y))‖ ≤
        K / ((n + 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_norm_trotterStep_sub_scaled_sum_exp_le_const_div_sq X Y t]
      with n hstep
    let d : ℝ := ((n + 1 : ℕ) : ℝ)
    let s : ℝ := t / d
    let stepError : ℝ := ‖trotterStep X Y t n -
      NormedSpace.exp (s • X + s • Y)‖
    have hdpos : 0 < d := by
      dsimp [d]
      positivity
    have hdne : d ≠ 0 := ne_of_gt hdpos
    have hbound := norm_trotterSeq_sub_exp_le_step_error X Y t n
    have hmax := max_norm_trotter_factor_eq_one_of_skew hX hY t n
    have harg : s • (X + Y) = s • X + s • Y := smul_add _ _ _
    have hmax_sum :
        max ‖trotterStep X Y t n‖ ‖NormedSpace.exp (s • X + s • Y)‖ = 1 := by
      simpa [d, s, harg] using hmax
    have hstep' : stepError ≤ K / d ^ 2 := by
      dsimp [stepError, K, d, s]
      simpa [harg] using hstep
    have hbound_s :
        ‖trotterSeq X Y t n - NormedSpace.exp (t • (X + Y))‖ ≤
          d * (max ‖trotterStep X Y t n‖ ‖NormedSpace.exp (s • X + s • Y)‖) ^ n *
            stepError := by
      simpa [d, s, stepError] using hbound
    calc
      ‖trotterSeq X Y t n - NormedSpace.exp (t • (X + Y))‖
          ≤ d * 1 ^ n * stepError := by
            simpa [hmax_sum] using hbound_s
      _ = d * stepError := by simp
      _ ≤ d * (K / d ^ 2) := mul_le_mul_of_nonneg_left hstep' hdpos.le
      _ = K / d := by
        field_simp [hdne]
  have hright : Filter.Tendsto (fun n : ℕ => K / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    exact scalar_div_succ_tendsto_zero K
  have hnorm : Filter.Tendsto
      (fun n : ℕ => ‖trotterSeq X Y t n - NormedSpace.exp (t • (X + Y))‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hglobal hright
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm

end

end SU3LieTrotter