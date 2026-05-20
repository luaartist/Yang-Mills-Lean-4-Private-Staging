import SU3NormalSubgroupLieIdeal
import Mathlib.Topology.Sequences

open Matrix Complex MillenniumYangMillsDefs
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchUnitNormSubsequenceProbe

open SU3NormalSubgroupLieIdeal

lemma unit_norm_sequence_has_convergent_subsequence
    (Y : ℕ → SU3LieAlgebraModel)
    (hY : ∀ n, ‖Y n‖ = (1 : ℝ)) :
    ∃ X : SU3LieAlgebraModel,
      ‖X‖ = (1 : ℝ) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun k => Y (φ k)) Filter.atTop (nhds X) := by
  obtain ⟨X, hX, φ, hφ, hlim⟩ :=
    su3LieAlgebraModel_unit_norm_set_compact.tendsto_subseq
      (x := Y) (fun n => hY n)
  exact ⟨X, hX, φ, hφ, hlim⟩

lemma unit_norm_limit_ne_zero
    {X : SU3LieAlgebraModel} (hX : ‖X‖ = (1 : ℝ)) : X ≠ 0 := by
  intro hzero
  have : ‖X‖ = (0 : ℝ) := by simp [hzero]
  linarith

lemma norm_inv_norm_smul_eq_one
    {X : SU3LieAlgebraModel} (hX : X ≠ 0) :
    ‖(‖X‖⁻¹ : ℝ) • X‖ = (1 : ℝ) := by
  have hnorm_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
  exact inv_mul_cancel₀ hnorm_pos.ne'

end SU3BottomBranchUnitNormSubsequenceProbe
