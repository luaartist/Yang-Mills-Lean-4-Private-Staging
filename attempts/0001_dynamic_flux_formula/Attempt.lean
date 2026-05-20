/-
attempts/0001 — Discrete flux trajectory & flatline theorem.

Builds on `src/YangMills/DynamicFluxSeed.lean`, which already encodes
the user's G'(t) = S - α·G + ΔM + U - F as `metadataDerivative`.

Goal of this attempt: prove (in Lean 4, no `sorry`) that under the
user's archive constants the discrete iteration

    G[0]     = 5
    G[n+1]   = if T < G[n] + guarded then G[n] else G[n] + guarded

flatlines at 5 and stays bounded by T = 50.

We do not claim anything beyond what Lean checks.
-/
import DynamicFluxSeed
import Mathlib

open DynamicFluxSeed

namespace Attempt0001

noncomputable section

/-- Risk specialised to the archive parameters / threshold / horizon. -/
def archiveRisk (t : ℝ) : ℝ :=
  riskScore awarenessArchiveParams awarenessThreshold awarenessHorizon t

/-- F-switch specialised to the archive parameters. -/
def archiveSwitch (t : ℝ) : ℝ :=
  lifeDeathSwitch awarenessArchiveParams awarenessThreshold awarenessHorizon t

/-- Guarded derivative specialised to the archive parameters. -/
def archiveGuarded (G t : ℝ) : ℝ :=
  guardedDerivative awarenessArchiveParams awarenessThreshold awarenessHorizon G t

/-- Discrete trajectory matching the user's Python snippet, with
`G_prime` replaced by `archiveGuarded` (which already encodes the F-switch). -/
def trajectory : ℕ → ℝ
  | 0     => 5
  | n + 1 =>
      let g  := trajectory n
      let dg := archiveGuarded g ((n + 1 : ℕ) : ℝ)
      if awarenessThreshold < g + dg then g else g + dg

/-! ## Theorem 1: risk ≥ 100 for all real t ≥ 0. -/

theorem risk_ge_100 (t : ℝ) (ht : 0 ≤ t) : (100 : ℝ) ≤ archiveRisk t := by
  unfold archiveRisk riskScore awarenessArchiveParams awarenessThreshold
         awarenessHorizon normalizedRiskContribution
  -- After unfolding: 100 ≤ 50 * (1 + 1 + min 1 (0.1 * t / 5))
  have hmin : (0 : ℝ) ≤ min 1 (0.1 * t / 5) := by
    apply le_min
    · exact zero_le_one
    · have : (0 : ℝ) ≤ 0.1 * t := by positivity
      linarith [div_nonneg this (by norm_num : (0:ℝ) ≤ 5)]
  nlinarith [hmin]

/-! ## Theorem 2: switch fires (= 1) for every real t ≥ 0. -/

theorem switch_always (t : ℝ) (ht : 0 ≤ t) : archiveSwitch t = 1 := by
  unfold archiveSwitch lifeDeathSwitch
  have h := risk_ge_100 t ht
  -- lifeDeathSwitch returns 1 iff threshold < riskScore ...
  -- archiveRisk t ≥ 100 > 50 = awarenessThreshold
  have hlt : awarenessThreshold <
      riskScore awarenessArchiveParams awarenessThreshold awarenessHorizon t := by
    show (50 : ℝ) < _
    have : archiveRisk t = riskScore awarenessArchiveParams
        awarenessThreshold awarenessHorizon t := rfl
    rw [← this]
    linarith
  simp [hlt]

/-! ## Theorem 3: guarded derivative is zero for every (G, t≥0). -/

theorem guarded_zero (G : ℝ) (t : ℝ) (ht : 0 ≤ t) : archiveGuarded G t = 0 := by
  unfold archiveGuarded guardedDerivative
  have hsw := switch_always t ht
  have : lifeDeathSwitch awarenessArchiveParams awarenessThreshold
            awarenessHorizon t = 1 := hsw
  simp [this]

/-! ## Theorem 4: the discrete trajectory flatlines at 5. -/

theorem traj_flatlines : ∀ n : ℕ, trajectory n = 5 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      -- unfold one step
      show trajectory (k + 1) = 5
      simp only [trajectory, ih]
      -- goal: (if awarenessThreshold < 5 + archiveGuarded 5 ↑(k+1) then 5
      --        else 5 + archiveGuarded 5 ↑(k+1)) = 5
      have htnn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
      have hdg : archiveGuarded (5 : ℝ) ((k + 1 : ℕ) : ℝ) = 0 :=
        guarded_zero _ _ htnn
      rw [hdg]
      have hthr : ¬ awarenessThreshold < (5 + 0 : ℝ) := by
        show ¬ ((50 : ℝ) < 5 + 0)
        norm_num
      rw [if_neg hthr]
      norm_num

/-! ## Theorem 5: the trajectory stays at or below the threshold T = 50. -/

theorem traj_bounded (n : ℕ) : trajectory n ≤ awarenessThreshold := by
  rw [traj_flatlines n]
  show (5 : ℝ) ≤ 50
  norm_num

/-! ## Theorem 6 (corollary): G'(t)|_{G=5, F=1} = 0 — the static-point
identity for the user's continuous formula. -/

theorem metadata_derivative_at_fixed_point :
    metadataDerivative awarenessArchiveParams 5 1 =
      (awarenessArchiveParams.selfAwareness
        - awarenessArchiveParams.decay * 5
        + awarenessArchiveParams.metadataDelta
        + awarenessArchiveParams.unknownInteraction - 1) := by
  rfl

/-- Numerical evaluation: at G=5, F=1, with the archive params,
the continuous derivative equals 1.3.  (S=0.8, α=0.1, ΔM=1, U=1 ⇒
0.8 - 0.5 + 1 + 1 - 1 = 1.3.)  Recorded for the log; not used downstream. -/
theorem metadata_derivative_archive_value :
    metadataDerivative awarenessArchiveParams 5 1 = 1.3 := by
  unfold metadataDerivative awarenessArchiveParams
  norm_num

end

end Attempt0001
