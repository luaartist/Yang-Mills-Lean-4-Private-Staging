import SU3NormalSubgroupLieIdeal

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchClosedCarrierProbe

def lieAlgebraOfPrime (H : Subgroup SU3) : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  { X | ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, SU3NormalSubgroupLieIdeal.oneParamSubgroup X hX t ∈ H }

example (H : Subgroup SU3) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebraOfPrime H ↔
      ∃ hX : X ∈ su3LieSubalgebra,
        ∀ t : ℝ, SU3NormalSubgroupLieIdeal.oneParamSubgroup X hX t ∈ H :=
  Iff.rfl

lemma prime_subset_closure_carrier (H : Subgroup SU3) :
    lieAlgebraOfPrime H ⊆ SU3NormalSubgroupLieIdeal.lieAlgebraOfSubgroup H := by
  intro X hX
  rcases hX with ⟨hX_su3, hX_oneParam⟩
  refine ⟨hX_su3, ?_⟩
  intro t
  simpa [Subgroup.topologicalClosure_coe] using
    (subset_closure (hX_oneParam t) :
      SU3NormalSubgroupLieIdeal.oneParamSubgroup X hX_su3 t ∈ closure (H : Set SU3))

lemma closure_carrier_subset_prime_of_isClosed (H : Subgroup SU3)
    (h_closed : IsClosed (H : Set SU3)) :
    SU3NormalSubgroupLieIdeal.lieAlgebraOfSubgroup H ⊆ lieAlgebraOfPrime H := by
  intro X hX
  rcases hX with ⟨hX_su3, hX_oneParam⟩
  refine ⟨hX_su3, ?_⟩
  intro t
  have ht : SU3NormalSubgroupLieIdeal.oneParamSubgroup X hX_su3 t ∈
      closure (H : Set SU3) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact hX_oneParam t
  change SU3NormalSubgroupLieIdeal.oneParamSubgroup X hX_su3 t ∈ (H : Set SU3)
  exact h_closed.closure_eq ▸ ht

end SU3BottomBranchClosedCarrierProbe
