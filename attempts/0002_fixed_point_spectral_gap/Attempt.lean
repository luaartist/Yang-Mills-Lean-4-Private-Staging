/-
attempts/0002 — Fixed point & scalar linearisation "spectral gap".

Builds on `src/YangMills/DynamicFluxSeed.lean` (`metadataDerivative`).

We treat G'(t) = S − α·G + ΔM + U − F as a scalar ODE and:

  (a) prove its vacuum condition G'(t) = 0,
  (b) compute the fixed point G* = (S+ΔM+U−F)/α (existence + uniqueness),
  (c) linearise around G*: the Jacobian is the 1×1 matrix [−α],
  (d) compute the discrete unguarded iteration, prove geometric contraction
      with rate (1−α), and the resulting Tendsto.

No `sorry`.  Honest disclaimers in notes.md and result.md.  This is not a
Wightman gap; it is a 1-D analogue.
-/
import DynamicFluxSeed
import Mathlib

open DynamicFluxSeed

namespace Attempt0002

noncomputable section

/-- The fixed-point candidate: `G* = (S + ΔM + U − F) / α`. -/
def fixedPoint (p : SeedParameters) (F : ℝ) : ℝ :=
  (p.selfAwareness + p.metadataDelta + p.unknownInteraction - F) / p.decay

/-! ## Theorem 1: vacuum condition (algebraic equivalence). -/

theorem vacuum_condition (p : SeedParameters) (G F : ℝ) :
    metadataDerivative p G F = 0 ↔
      p.decay * G = p.selfAwareness + p.metadataDelta + p.unknownInteraction - F := by
  unfold metadataDerivative
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ## Theorem 2: numerical fixed point with F = 0  (G* = 28). -/

theorem fixed_point_unfired :
    metadataDerivative awarenessArchiveParams 28 0 = 0 := by
  unfold metadataDerivative awarenessArchiveParams
  norm_num

/-! ## Theorem 3: numerical fixed point with F = 1  (G* = 18). -/

theorem fixed_point_fired :
    metadataDerivative awarenessArchiveParams 18 1 = 0 := by
  unfold metadataDerivative awarenessArchiveParams
  norm_num

/-! ## Theorem 4: `fixedPoint` zeros the derivative, and it is unique
    (when α ≠ 0). -/

theorem fixedPoint_isZero (p : SeedParameters) (F : ℝ) (hα : p.decay ≠ 0) :
    metadataDerivative p (fixedPoint p F) F = 0 := by
  unfold metadataDerivative fixedPoint
  field_simp
  ring

theorem fixed_point_unique (p : SeedParameters) (F G : ℝ) (hα : p.decay ≠ 0)
    (h : metadataDerivative p G F = 0) : G = fixedPoint p F := by
  unfold metadataDerivative at h
  unfold fixedPoint
  have hG : p.decay * G = p.selfAwareness + p.metadataDelta + p.unknownInteraction - F := by
    linarith
  field_simp
  linarith

/-! ## Theorem 5: linearisation around the fixed point.
For any δ, `G'(G* + δ) = −α · δ`. -/

theorem linearisation_about_fp
    (p : SeedParameters) (F δ : ℝ) (hα : p.decay ≠ 0) :
    metadataDerivative p (fixedPoint p F + δ) F = - p.decay * δ := by
  have h0 : metadataDerivative p (fixedPoint p F) F = 0 :=
    fixedPoint_isZero p F hα
  unfold metadataDerivative at h0 ⊢
  linarith

/-! ## Theorem 6: scalar Jacobian / "spectral gap".

The (1×1) Jacobian of `G ↦ metadataDerivative p G F` is the constant
`-p.decay`.  Its only "eigenvalue" is `-p.decay`; its spectral gap
(distance to 0) is `|p.decay|`.

We record this by noting that
`metadataDerivative p G F − metadataDerivative p G' F = -p.decay · (G − G')`.
-/

theorem jacobian_constant
    (p : SeedParameters) (F G G' : ℝ) :
    metadataDerivative p G F - metadataDerivative p G' F = - p.decay * (G - G') := by
  unfold metadataDerivative
  ring

theorem spectral_gap_archive :
    awarenessArchiveParams.decay = (1 : ℝ) / 10 := by
  unfold awarenessArchiveParams
  norm_num

/-! ## Theorem 7: unguarded discrete iteration (step 1) and its contraction.

We define `G_{n+1} = G_n + metadataDerivative p G_n F` and prove the
deviation from the fixed point contracts by factor `(1 − α)`.
-/

def unguardedStep (p : SeedParameters) (F G : ℝ) : ℝ :=
  G + metadataDerivative p G F

def unguardedIter (p : SeedParameters) (F : ℝ) : ℕ → ℝ → ℝ
  | 0,     G => G
  | n + 1, G => unguardedStep p F (unguardedIter p F n G)

theorem unguarded_contraction
    (p : SeedParameters) (F G : ℝ) (hα : p.decay ≠ 0) :
    unguardedStep p F G - fixedPoint p F = (1 - p.decay) * (G - fixedPoint p F) := by
  unfold unguardedStep
  have h0 : metadataDerivative p (fixedPoint p F) F = 0 :=
    fixedPoint_isZero p F hα
  -- metadataDerivative p G F = -α · (G - G*)  (Jacobian identity)
  have hjac : metadataDerivative p G F =
      - p.decay * (G - fixedPoint p F) := by
    have := jacobian_constant p F G (fixedPoint p F)
    linarith
  rw [hjac]; ring

/-! ## Theorem 8: geometric formula for the deviation after `n` steps. -/

theorem unguarded_geometric
    (p : SeedParameters) (F G : ℝ) (hα : p.decay ≠ 0) :
    ∀ n : ℕ,
      unguardedIter p F n G - fixedPoint p F =
        (1 - p.decay) ^ n * (G - fixedPoint p F) := by
  intro n
  induction n with
  | zero =>
      simp [unguardedIter]
  | succ k ih =>
      simp only [unguardedIter]
      have hstep := unguarded_contraction p F (unguardedIter p F k G) hα
      rw [hstep, ih]
      ring

/-! ## Theorem 9: convergence of the unguarded discrete iteration.

Under archive params, |1 − α| = 9/10 < 1, so the deviation tends to 0
and the iterate tends to the fixed point. -/

theorem unguarded_tendsto_archive (G : ℝ) :
    Filter.Tendsto
      (fun n => unguardedIter awarenessArchiveParams 1 n G)
      Filter.atTop
      (nhds (fixedPoint awarenessArchiveParams 1)) := by
  -- It suffices to show the deviation tends to 0.
  have hα : awarenessArchiveParams.decay ≠ 0 := by
    unfold awarenessArchiveParams; norm_num
  -- Rephrase using the geometric formula.
  have h_eq : ∀ n,
      unguardedIter awarenessArchiveParams 1 n G =
        fixedPoint awarenessArchiveParams 1 +
          (1 - awarenessArchiveParams.decay) ^ n *
            (G - fixedPoint awarenessArchiveParams 1) := by
    intro n
    have := unguarded_geometric awarenessArchiveParams 1 G hα n
    linarith
  -- The right-hand side tends to fixedPoint ... + 0.
  have h_pow :
      Filter.Tendsto
        (fun n : ℕ => (1 - awarenessArchiveParams.decay) ^ n)
        Filter.atTop
        (nhds 0) := by
    have h_abs : |1 - awarenessArchiveParams.decay| < 1 := by
      unfold awarenessArchiveParams; norm_num
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one h_abs
  have h_rhs :
      Filter.Tendsto
        (fun n : ℕ =>
          fixedPoint awarenessArchiveParams 1 +
            (1 - awarenessArchiveParams.decay) ^ n *
              (G - fixedPoint awarenessArchiveParams 1))
        Filter.atTop
        (nhds (fixedPoint awarenessArchiveParams 1 + 0 * (G - fixedPoint awarenessArchiveParams 1))) := by
    refine Filter.Tendsto.add tendsto_const_nhds ?_
    exact Filter.Tendsto.mul_const _ h_pow
  -- Simplify 0 * (...) and rewrite to the iterate.
  have h_rhs' :
      Filter.Tendsto
        (fun n : ℕ =>
          fixedPoint awarenessArchiveParams 1 +
            (1 - awarenessArchiveParams.decay) ^ n *
              (G - fixedPoint awarenessArchiveParams 1))
        Filter.atTop
        (nhds (fixedPoint awarenessArchiveParams 1)) := by
    have heq : fixedPoint awarenessArchiveParams 1 + 0 *
        (G - fixedPoint awarenessArchiveParams 1) =
        fixedPoint awarenessArchiveParams 1 := by ring
    rw [heq] at h_rhs
    exact h_rhs
  -- Transport along h_eq.
  refine h_rhs'.congr ?_
  intro n; exact (h_eq n).symm

/-! ## Theorem 10: numerical fixed-point identities for the archive. -/

theorem fixedPoint_unfired_archive_value :
    fixedPoint awarenessArchiveParams 0 = 28 := by
  unfold fixedPoint awarenessArchiveParams
  norm_num

theorem fixedPoint_fired_archive_value :
    fixedPoint awarenessArchiveParams 1 = 18 := by
  unfold fixedPoint awarenessArchiveParams
  norm_num

end

end Attempt0002
