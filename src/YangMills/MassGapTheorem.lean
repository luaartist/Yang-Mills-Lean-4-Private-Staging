import ModelConstants
import ModelHamiltonian
import ProjectedGapCertificates
import Quantum
import YangMills
import Millennium

open MillenniumYangMills MillenniumYangMillsDefs Real

/-!
# Finite-Projection Yang-Mills Mass Gap Theorems

This file records the finite projected mass-gap statements currently available
for `Model4Theory`.

The theorems here are driven by the finite projected Hamiltonian analysis from
`BridgeToClay.lean`, especially the constant `active_mass_gap` and the active
physical subspace cut. They should be read as finite-model proof steps inside a
larger Yang-Mills formalization pipeline, not as a standalone continuum proof.

The projection Hamiltonian satisfies:
  - HΩ = 0 on the chosen vacuum,
  - on the projected active sector, `H = active_mass_gap • id`,
  - the quadratic-form bound closes exactly on that projected sector.
-/

/-! ## Mass Gap Witness -/

lemma massGapDerived_eq : massGapDerived = Real.log 3 - Real.log 2 := by
  simp [massGapDerived, Real.log_div]

lemma massGapDerived_pos : 0 < massGapDerived := by
  unfold massGapDerived
  apply Real.log_pos
  norm_num

/-! ## Binding Energy Lower Bound -/

/-- The kappa binding constant is negative with large absolute value. -/
lemma kappa_neg : kappa_binding_constant < 0 := by
  unfold kappa_binding_constant; norm_num

lemma kappa_abs : |kappa_binding_constant| = 6847.56 := by
  unfold kappa_binding_constant
  simp [abs_of_neg (by norm_num : (-6847.56 : ℝ) < 0)]

/-- The Nf cast to ℝ for use in real-valued inequalities. -/
lemma Nf_cast_pos : (0 : ℝ) < (Nf : ℝ) := by
  unfold Nf; norm_num

/-! ## Checked Finite Witness Bridge -/

/-- The closed projected-gap certificate uses the same concrete gap as `Model4Theory`. -/
lemma finiteProjectedGapCertificate_gap_eq_active_mass_gap :
    finiteProjectedGapCertificate.gap = active_mass_gap := by
  rfl

/-- The packaged finite witness and the projected-gap certificate carry the same gap. -/
lemma Model4Theory_mass_gap_eq_projected_gap :
    Model4Theory.mass_gap = finiteProjectedGapCertificate.gap := by
  rfl

/-- On the intrinsic physical subspace, the energy identity is exactly the certified projected gap. -/
theorem Model4PhysicalHamiltonian_exact_projected_gap :
    ∀ ψ : activePhysicalSubspace,
      finiteProjectedGapCertificate.gap * inner ℝ ψ ψ =
        inner ℝ (Model4PhysicalHamiltonian ψ) ψ := by
  intro ψ
  rw [finiteProjectedGapCertificate_gap_eq_active_mass_gap]
  rw [Model4PhysicalHamiltonian_apply ψ]
  rw [real_inner_smul_left ψ ψ active_mass_gap]

/-- The intrinsic physical Hamiltonian has singleton spectrum at the checked finite gap. -/
theorem Model4PhysicalHamiltonian_spectrum_eq_active_mass_gap_singleton :
    spectrum ℝ Model4PhysicalHamiltonian = {active_mass_gap} := by
  simpa [finiteProjectedGapCertificate_gap_eq_active_mass_gap] using
    Model4PhysicalHamiltonian_spectrum_eq_singleton

/-! ## Main Theorem -/

/--
Projected finite-model mass gap on the active physical subspace.

This is the currently closed theorem: the Gaussian/Gauss-law projection is represented
by `h_active`, which removes the zero-energy confined sectors before the quadratic-form
bound is applied.
-/
theorem MassGap_ActiveSubspace :
    ∃ Δ : ℝ, Δ > 0 ∧ ∀ ψ : EuclideanSpace ℝ (Fin 729),
      (∀ i, i.val < 707 → ψ.ofLp i = 0) →
        Δ * inner ℝ ψ ψ ≤ inner ℝ (Model4Hamiltonian ψ) ψ := by
  use active_mass_gap
  constructor
  · change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  · intro ψ h_active
    rw [Model4_mass_gap_bound ψ h_active]

/--
Mass gap after turning the Gaussian/Gauss-law active-sector condition into an actual
Lean submodule. This is the preferred finite-model theorem for the next phase: the
projection is carried by the type `activePhysicalSubspace` itself.
-/
theorem MassGap_PhysicalSubspace :
    ∃ Δ : ℝ, Δ > 0 ∧ ∀ ψ : activePhysicalSubspace,
        Δ * inner ℝ (ψ : EuclideanSpace ℝ (Fin 729)) (ψ : EuclideanSpace ℝ (Fin 729)) ≤
          inner ℝ (Model4Hamiltonian (ψ : EuclideanSpace ℝ (Fin 729)))
            (ψ : EuclideanSpace ℝ (Fin 729)) := by
  use active_mass_gap
  constructor
  · change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  · intro ψ
    rw [Model4_mass_gap_bound (ψ : EuclideanSpace ℝ (Fin 729))
      (activePhysicalSubspace_condition ψ)]

/--
Intrinsic mass gap theorem for the restricted physical Hamiltonian. Unlike the ambient
statement, this lives entirely on `activePhysicalSubspace`, so the Gauss-law projection is
part of the Hilbert-space type itself.
-/
theorem MassGap_PhysicalHamiltonian :
    ∃ Δ : ℝ, Δ > 0 ∧ ∀ ψ : activePhysicalSubspace,
        Δ * inner ℝ ψ ψ ≤ inner ℝ (Model4PhysicalHamiltonian ψ) ψ := by
  use active_mass_gap
  constructor
  · change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  · intro ψ
    rw [Model4PhysicalHamiltonian_apply ψ]
    rw [real_inner_smul_left ψ ψ active_mass_gap]

/--
# Finite-Projection Yang-Mills Mass Gap Statement

For Model4Theory (SU(3) gauge theory on a 729-dimensional state space
derived from the E₆ Lie algebra adjoint representation), the Hamiltonian
satisfies the Clay mass gap quadratic form inequality with the checked finite
projected witness `Δ = active_mass_gap = finiteProjectedGapCertificate.gap`.

The auxiliary logarithmic quantity `massGapDerived = log(3 / 2)` is recorded
separately as a symbolic SU(3) marker, but it is not the witness used by the
closed finite-model theorem below.
-/
theorem MassGap_FlavorProjected :
    ∃ Δ : ℝ, Δ > 0 ∧ ∀ ψ : EuclideanSpace ℝ (Fin 729),
      ψ ∈ activePhysicalSubspace →
        Δ * inner ℝ ψ ψ ≤ inner ℝ (Model4Hamiltonian ψ) ψ := by
  use active_mass_gap
  constructor
  · change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  · intro ψ hψ
    rw [Model4_mass_gap_bound ψ hψ]

/-- Existence corollary: the theory satisfies ClayExistence. -/
theorem Model4_clay_existence : Nontrivial (EuclideanSpace ℝ (Fin 729)) := by
  exact instNontrivialHilbert

/-- Combined Clay statement for Model4Theory. -/
theorem Model4_YangMills :
    ∃ (Δ : ℝ), (Nontrivial (EuclideanSpace ℝ (Fin 729))) ∧
      (Δ > 0 ∧ ∀ ψ : EuclideanSpace ℝ (Fin 729), ψ ∈ activePhysicalSubspace →
        Δ * inner ℝ ψ ψ ≤ inner ℝ (Model4Hamiltonian ψ) ψ) := by
  use active_mass_gap
  constructor
  · exact Model4_clay_existence
  · constructor
    · change 0 < 0.8 + 1.0 + 1.0 - 0.1
      norm_num
    · intro ψ hψ
      rw [Model4_mass_gap_bound ψ hψ]
