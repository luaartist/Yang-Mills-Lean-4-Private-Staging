import Mathlib

namespace Attempt0006a
noncomputable section
open Finset

/-- The Cartan subalgebra is `Fin 2 → ℝ`, defeq to TorusAngle. -/
abbrev CartanVec := Fin 2 → ℝ

/-- The Laplacian symbol at trivial connection: sum of squares. -/
def cartanCovariantLaplacianSymbol (k : CartanVec) : ℝ :=
  ∑ i, (k i)^2

/-- The symbol is nonnegative, and positive iff k ≠ 0. -/
theorem cartanCovariantLaplacianSymbol_pos {k : CartanVec} (h : k ≠ 0) :
    0 < cartanCovariantLaplacianSymbol k :=
  by
    have : ∃ i, k i ≠ 0 :=
      by
        contrapose! h
        ext i; specialize h i; exact h
    obtain ⟨i, hi⟩ := this
    have hsq : 0 < (k i)^2 := by apply sq_pos_of_ne_zero; exact hi

    have bound : k i ^ 2 ≤ ∑ j, (k j)^2 := single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hsq bound

/-- The minimal nonzero value is achieved at the shortest nonzero vector. -/
def minimalSpectralGap (Λ : ℝ) : ℝ :=
  let L := Λ -- torus period (to be matched to repo geometry)
  (2 * Real.pi / L)^2

end
