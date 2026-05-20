import SU3NormalSubgroupLieIdeal
import SU3Simplicity

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3LieBridgeProbe

open SU3NormalSubgroupLieIdeal

noncomputable section

theorem ad_invariant_closed_matrix {H : Subgroup SU3} [H.Normal]
    (h_closed : IsClosed (H : Set SU3))
    {X : SU3Matrix} (hX : X ∈ lieAlgebraOfClosedSubgroup H) (g : SU3) :
    ((g : SU3Matrix) * X * star (g : SU3Matrix)) ∈
      lieAlgebraOfClosedSubgroup H := by
  have hX_open : X ∈ lieAlgebraOfSubgroup H := by
    rw [lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed H h_closed]
    exact hX
  have hAd_open := ad_invariant_matrix hX_open g
  rwa [lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed H h_closed]
    at hAd_open

theorem lieIdealOfNormalSubgroup_ne_bot_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
    (hX_mem : (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H) :
    lieIdealOfNormalSubgroup H ≠ ⊥ := by
  intro hbot
  have hXI : X ∈ lieIdealOfNormalSubgroup H := by
    exact (mem_lieIdealOfNormalSubgroup_iff_closed_of_isClosed
      (H := H) h_closed X).mpr hX_mem
  have hX_bot : X ∈ (⊥ : LieIdeal ℝ SU3LieAlgebraModel) := by
    simpa [hbot] using hXI
  exact hX_ne ((LieSubmodule.mem_bot X).mp hX_bot)

theorem lieIdealOfNormalSubgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
    (hX_mem : (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H) :
    lieIdealOfNormalSubgroup H = ⊤ := by
  have h_ne_bot : lieIdealOfNormalSubgroup H ≠ ⊥ :=
    lieIdealOfNormalSubgroup_ne_bot_of_nonzero_closed_carrier
      (H := H) h_closed hX_ne hX_mem
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top
      (I := lieIdealOfNormalSubgroup H) with hbot | htop
  · exact False.elim (h_ne_bot hbot)
  · exact htop

theorem lieIdealOfNormalConnectedSubgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
    (hX_mem : (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H) :
    lieIdealOfNormalConnectedSubgroup H h_connected = ⊤ := by
  simpa [lieIdealOfNormalConnectedSubgroup] using
    lieIdealOfNormalSubgroup_eq_top_of_nonzero_closed_carrier
      (H := H) h_closed hX_ne hX_mem

theorem subgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
    (hX_mem : (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H) :
    H = ⊤ := by
  have hTop : lieIdealOfNormalConnectedSubgroup H h_connected = ⊤ :=
    lieIdealOfNormalConnectedSubgroup_eq_top_of_nonzero_closed_carrier
      (H := H) h_closed h_connected hX_ne hX_mem
  exact subgroup_eq_top_of_lieIdeal_eq_top_of_isClosed h_closed h_connected hTop

end
end SU3LieBridgeProbe
