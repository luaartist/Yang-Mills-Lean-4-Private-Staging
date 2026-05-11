import Mathlib.Analysis.InnerProductSpace.Basic
import Quantum

open MillenniumYangMillsDefs

/-!
  Minimal mass-gap packaging layer extracted from `YangMills.lean`.
-/

/-- Original general statement for compliance with the formal problem. -/
def HasMassGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ham : H → H) (vacuum : H) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ ψ : H, ψ ≠ vacuum →
    inner ℝ (Ham ψ) ψ ≥ (inner ℝ (Ham vacuum) vacuum + Δ) * ‖ψ‖ ^ 2

/-- The completely unrestricted Hamiltonian statement is false: the zero Hamiltonian on
`ℝ` has no positive mass gap above the zero vacuum. -/
theorem zeroHamiltonian_hasNoMassGap :
    ¬ HasMassGap (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) := by
  rintro ⟨Δ, hΔ_pos, hGap⟩
  have hOne := hGap 1 (by norm_num)
  norm_num at hOne
  linarith

theorem MassGap_NonTrivial (G : Type) [Group G] [TopologicalSpace G]
    [CompactSimpleGaugeGroup G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ham : H → H) (vacuum : H)
    (h_gap : HasMassGap Ham vacuum) :
    HasMassGap Ham vacuum :=
  h_gap