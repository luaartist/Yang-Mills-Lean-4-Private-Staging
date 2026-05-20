import A1UniformBoundSurface
import ProjectedGapCertificates

noncomputable section

namespace MassGapBMethodology

/-!
# A1 Finitary Spectral Options

This module records small, proof-producing route surfaces for the unsolved
finitary A1-prime spectral obligation. Each route still requires its stated
finitary hypothesis; no physics-derived `Q` family is proved here.
-/

/-- The checked finite projected Hamiltonian gap is stronger than `cFold`. -/
theorem cFold_le_finiteProjectedGap :
    Z3Ternary.cFold ≤ finiteProjectedGapCertificate.gap := by
  rw [Z3Ternary.cFold_eq]
  norm_num [finiteProjectedGapCertificate, active_mass_gap, self_interaction,
    state_fluctuation, vacuum_coupling, harmonic_decay]

/--
Route option: a `Q` family is A1-prime if every finite gap value dominates the
already checked finite projected Hamiltonian gap.
-/
structure A1FiniteProjectionDominance (Q : ∀ N, Z3TernaryInvariant N) where
  gap_value_dominates_projected_gap :
    ∀ N, finiteProjectedGapCertificate.gap ≤ (Q N).gap_value

namespace A1FiniteProjectionDominance

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- Finite-projection dominance is sufficient for the A1 uniform-bound surface. -/
def toA1UniformBoundSurface (D : A1FiniteProjectionDominance Q) :
    A1UniformBoundSurface Q where
  uniform_bound := fun N =>
    le_trans cFold_le_finiteProjectedGap (D.gap_value_dominates_projected_gap N)

@[simp] theorem toA1UniformBoundSurface_uniform_bound
    (D : A1FiniteProjectionDominance Q) :
    D.toA1UniformBoundSurface.uniform_bound = fun N =>
      le_trans cFold_le_finiteProjectedGap (D.gap_value_dominates_projected_gap N) :=
  rfl

end A1FiniteProjectionDominance

/--
Route option: an exact fold-gap family closes A1 by equality. This includes the
Phase 4b canonical scaffold but is stated independently of that particular `Q`.
-/
structure A1ExactFoldGapFamily (Q : ∀ N, Z3TernaryInvariant N) where
  gap_value_eq_cFold : ∀ N, (Q N).gap_value = Z3Ternary.cFold

namespace A1ExactFoldGapFamily

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- Exact fold-gap equality is sufficient for the A1 uniform-bound surface. -/
def toA1UniformBoundSurface (E : A1ExactFoldGapFamily Q) :
    A1UniformBoundSurface Q where
  uniform_bound := fun N => le_of_eq (E.gap_value_eq_cFold N).symm

@[simp] theorem toA1UniformBoundSurface_uniform_bound
    (E : A1ExactFoldGapFamily Q) :
    E.toA1UniformBoundSurface.uniform_bound = fun N =>
      le_of_eq (E.gap_value_eq_cFold N).symm :=
  rfl

end A1ExactFoldGapFamily

end MassGapBMethodology

end
