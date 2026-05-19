import SU3
import Mathlib.Topology.Algebra.Group.Basic

open Matrix

example : ContinuousMul SU3 := inferInstance

example : Continuous (Star.star : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) :=
  continuous_star

instance probe_continuous_inv : ContinuousInv SU3 where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

example : IsTopologicalGroup SU3 := ⟨⟩
