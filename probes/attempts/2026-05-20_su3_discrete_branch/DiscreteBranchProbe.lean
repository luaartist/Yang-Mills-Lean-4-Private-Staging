import SU3NormalSubgroupLieIdeal
import Mathlib.Analysis.SpecificLimits.Basic

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3DiscreteBranchProbe

open SU3NormalSubgroupLieIdeal

lemma tendsto_one_of_dist_lt_inv_succ
    (seq : ℕ → SU3)
    (hseq_dist : ∀ n : ℕ,
      dist (seq n) (1 : SU3) < (1 : ℝ) / ((n : ℝ) + 1)) :
    Filter.Tendsto seq Filter.atTop (nhds (1 : SU3)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hbound := hseq_dist n
  have hsmall : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    have hdist := hN n hn
    have hden_pos : 0 < (n : ℝ) + 1 := by positivity
    have hdist' : |(n : ℝ) + 1|⁻¹ < ε := by
      simpa [Real.dist_eq, one_div] using hdist
    simpa [one_div, abs_of_pos hden_pos] using hdist'
  exact lt_trans hbound hsmall

lemma exists_accumulating_seq_of_not_isolated
    {H : Subgroup SU3}
    (h_not_isolated :
      ¬ ∃ U : Set SU3, U ∈ 𝓝 (1 : SU3) ∧
        ∀ {g : SU3}, g ∈ H → g ∈ U → g = 1) :
    ∃ seq : ℕ → SU3,
      (∀ n : ℕ, seq n ∈ H) ∧
      Filter.Tendsto seq Filter.atTop (nhds (1 : SU3)) ∧
      ∀ n : ℕ, seq n ≠ 1 := by
  classical
  have hchoose : ∀ n : ℕ,
      ∃ g : SU3,
        g ∈ H ∧
        g ∈ Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)) ∧
        g ≠ 1 := by
    intro n
    have hr : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hball_nhds : Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)) ∈
        𝓝 (1 : SU3) :=
      Metric.ball_mem_nhds (1 : SU3) hr
    have hfail : ¬ ∀ {g : SU3},
        g ∈ H → g ∈ Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)) →
          g = 1 := by
      intro hgood
      exact h_not_isolated
        ⟨Metric.ball (1 : SU3) ((1 : ℝ) / ((n : ℝ) + 1)), hball_nhds, hgood⟩
    push Not at hfail
    exact hfail
  choose seq hseq_mem hseq_ball hseq_ne using hchoose
  refine ⟨seq, hseq_mem, ?_, hseq_ne⟩
  apply tendsto_one_of_dist_lt_inv_succ
  intro n
  simpa [Metric.mem_ball] using hseq_ball n

theorem subgroup_identity_isolated_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    ∃ U : Set SU3, U ∈ 𝓝 (1 : SU3) ∧
      ∀ {g : SU3}, g ∈ H → g ∈ U → g = 1 := by
  by_contra h_not_isolated
  obtain ⟨seq, hseq_mem, hseq_lim, hseq_ne⟩ :=
    exists_accumulating_seq_of_not_isolated (H := H) h_not_isolated
  obtain ⟨X, hX_ne, hX_mem⟩ :=
    lieAlgebra_element_of_accumulating_seq h_closed seq hseq_mem hseq_lim hseq_ne
  exact hX_ne (h_trivial X hX_mem)

theorem subgroup_discreteTopology_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    DiscreteTopology H := by
  obtain ⟨U, hU, h_isolated⟩ :=
    subgroup_identity_isolated_of_trivial_closed_lieAlgebra
      (H := H) h_closed h_trivial
  exact subgroup_discreteTopology_of_mem_nhds_one_isolated H hU
    (fun hg hmem => h_isolated hg hmem)

theorem subgroup_eq_bot_of_connected_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    H = ⊥ := by
  exact subgroup_eq_bot_of_connected_of_discrete H h_connected
    (subgroup_discreteTopology_of_trivial_closed_lieAlgebra
      (H := H) h_closed h_trivial)

end SU3DiscreteBranchProbe
