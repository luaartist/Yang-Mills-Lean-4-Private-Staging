import Mathlib

/-- Step-D vacuum cyclicity interface used by the reconstruction and harness layers. -/
class WightmanVacuumCyclic (H : Type) (A : Type)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Ring A] [Algebra ℝ A] [Module A H] where
  vacuum : H
  is_cyclic : Dense (Set.range (fun a : A => a • vacuum))

lemma zero_of_orthogonal_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Dense D) {y : H} (hy : ∀ x ∈ D, inner ℝ x y = (0 : ℝ)) : y = 0 := by
  have h_cont : Continuous (fun x => (inner ℝ x y : ℝ)) :=
    Continuous.inner continuous_id continuous_const
  have h_closed : IsClosed {x | inner ℝ x y = (0 : ℝ)} := isClosed_eq h_cont continuous_const
  have h_subset : D ⊆ {x | inner ℝ x y = (0 : ℝ)} := hy
  have h_closure : closure D ⊆ {x | inner ℝ x y = (0 : ℝ)} :=
    closure_minimal h_subset h_closed
  have hyy : inner ℝ y y = (0 : ℝ) := by
    have h_mem : y ∈ closure D := hD y
    exact h_closure h_mem
  exact inner_self_eq_zero.mp hyy

lemma eq_zero_of_orthogonal_vacuum_cyclic {H : Type} {A : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring A] [Algebra ℝ A] [Module A H] [WightmanVacuumCyclic H A]
    (ψ : H)
    (h_ortho : ∀ a : A,
      inner ℝ (a • WightmanVacuumCyclic.vacuum (H := H) (A := A)) ψ = (0 : ℝ)) : ψ = 0 := by
  apply zero_of_orthogonal_dense (WightmanVacuumCyclic.is_cyclic (H := H) (A := A))
  intro x hx
  rcases hx with ⟨a, ha⟩
  rw [← ha]
  exact h_ortho a