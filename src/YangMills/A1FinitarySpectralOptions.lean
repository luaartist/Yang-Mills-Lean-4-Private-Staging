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
Stronger route option: the `Q` family reports the checked projected Hamiltonian
gap exactly. This is the cleanest bridge shape if the production extractor is
meant to make `gap_value` equal to the finite projected spectral gap.
-/
structure A1ProjectedGapValueFamily (Q : ∀ N, Z3TernaryInvariant N) where
  gap_value_eq_projected_gap :
    ∀ N, (Q N).gap_value = finiteProjectedGapCertificate.gap

namespace A1ProjectedGapValueFamily

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- Exact projected-gap reporting implies the finite-projection dominance route. -/
def toFiniteProjectionDominance (E : A1ProjectedGapValueFamily Q) :
    A1FiniteProjectionDominance Q where
  gap_value_dominates_projected_gap := fun N =>
    le_of_eq (E.gap_value_eq_projected_gap N).symm

/-- Exact projected-gap reporting is sufficient for the A1 uniform-bound surface. -/
def toA1UniformBoundSurface (E : A1ProjectedGapValueFamily Q) :
    A1UniformBoundSurface Q :=
  E.toFiniteProjectionDominance.toA1UniformBoundSurface

@[simp] theorem toFiniteProjectionDominance_gap_value_dominates_projected_gap
    (E : A1ProjectedGapValueFamily Q) :
    E.toFiniteProjectionDominance.gap_value_dominates_projected_gap = fun N =>
      le_of_eq (E.gap_value_eq_projected_gap N).symm :=
  rfl

end A1ProjectedGapValueFamily

/--
Generic scalar route: any lower bound above `cFold` that is uniformly below the
`Q` gap values closes A1. This records future routes without privileging the
finite projected gap as the only possible transported scalar.
-/
structure A1ScalarLowerBoundRoute (Q : ∀ N, Z3TernaryInvariant N) where
  lower_bound : ℝ
  cFold_le_lower_bound : Z3Ternary.cFold ≤ lower_bound
  lower_bound_le_gap_value : ∀ N, lower_bound ≤ (Q N).gap_value

namespace A1ScalarLowerBoundRoute

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- A scalar route supplies the A1 uniform-bound surface by transitivity. -/
def toA1UniformBoundSurface (R : A1ScalarLowerBoundRoute Q) :
    A1UniformBoundSurface Q where
  uniform_bound := fun N =>
    le_trans R.cFold_le_lower_bound (R.lower_bound_le_gap_value N)

@[simp] theorem toA1UniformBoundSurface_uniform_bound
    (R : A1ScalarLowerBoundRoute Q) :
    R.toA1UniformBoundSurface.uniform_bound = fun N =>
      le_trans R.cFold_le_lower_bound (R.lower_bound_le_gap_value N) :=
  rfl

end A1ScalarLowerBoundRoute

/-- The finite-projection route is a scalar lower-bound route. -/
def A1FiniteProjectionDominance.toScalarLowerBoundRoute
    {Q : ∀ N, Z3TernaryInvariant N} (D : A1FiniteProjectionDominance Q) :
    A1ScalarLowerBoundRoute Q where
  lower_bound := finiteProjectedGapCertificate.gap
  cFold_le_lower_bound := cFold_le_finiteProjectedGap
  lower_bound_le_gap_value := D.gap_value_dominates_projected_gap

/--
The raw computed basis witness is positive and feeds finite quadratic bounds, but
it is smaller than `cFold`; by itself it cannot close the A1-prime fold bound.
-/
theorem computedBasisGapWitness_lt_cFold :
    computedBasisGapWitness < Z3Ternary.cFold := by
  rw [Z3Ternary.cFold_eq]
  norm_num [computedBasisGapWitness,
    ModelWitnessCertificates.computedBasisDeltaGapScaled,
    ModelWitnessCertificates.computedBasisScale]

/-- Compatibility alias for the earlier generated-name theorem. -/
theorem tphBasisComputedGapWitness_lt_cFold :
    tphBasisComputedGapWitness < Z3Ternary.cFold := by
  simpa using computedBasisGapWitness_lt_cFold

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
