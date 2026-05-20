import SU3NormalSubgroupLieIdeal
import Mathlib.Topology.Separation.Connected

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomTopologyProbe

example (H : Subgroup SU3)
    (h_conn : _root_.IsConnected (H : Set SU3))
    (h_disc : DiscreteTopology H) :
    ∃ x : SU3, (H : Set SU3) = {x} := by
  haveI : PreconnectedSpace H := Subtype.preconnectedSpace h_conn.isPreconnected
  haveI : DiscreteTopology H := h_disc
  have h_subsingleton : Subsingleton H := PreconnectedSpace.trivial_of_discrete
  refine ⟨1, Set.eq_singleton_iff_unique_mem.mpr ⟨H.one_mem, ?_⟩⟩
  intro y hy
  have h_eq : (⟨y, hy⟩ : H) = ⟨1, H.one_mem⟩ := Subsingleton.elim _ _
  exact congrArg Subtype.val h_eq

example (H : Subgroup SU3)
    (h_conn : _root_.IsConnected (H : Set SU3))
    (h_disc : DiscreteTopology H) :
    H = ⊥ := by
  haveI : PreconnectedSpace H := Subtype.preconnectedSpace h_conn.isPreconnected
  haveI : DiscreteTopology H := h_disc
  have h_subsingleton : Subsingleton H := PreconnectedSpace.trivial_of_discrete
  refine eq_bot_iff.mpr ?_
  intro y hy
  have h_eq : (⟨y, hy⟩ : H) = ⟨1, H.one_mem⟩ := Subsingleton.elim _ _
  exact congrArg Subtype.val h_eq

end SU3BottomTopologyProbe
