import Mathlib
import ProjectedGapCertificates
import DirectedApproximation

noncomputable section

/--
Flow-surgery certificate for Gaussian artifacts.

The intent is not to assert a Ricci-flow theorem. It records the computationally necessary
idea that a late-stage Gaussian artifact may have to be processed as a sequence of stable
chunks/cuts, while preserving the moments and Hilbert-space bounds needed by the projected
mass-gap proof.
-/
structure GaussianFlowSurgery (A : DirectedApproximationSystem) where
  surgeryStage : Type
  stage_le : surgeryStage → surgeryStage → Prop
  gaussianArtifact : surgeryStage → Type
  complexity : (s : surgeryStage) → gaussianArtifact s → ℝ
  blowupRisk : (s : surgeryStage) → gaussianArtifact s → Prop
  prune : (s : surgeryStage) → gaussianArtifact s → gaussianArtifact s
  moment : (s : surgeryStage) → gaussianArtifact s → ℝ
  hilbertBound : (s : surgeryStage) → gaussianArtifact s → ℝ
  stable_chunks_exist : Prop
  stage_order_directed : Prop
  blowup_detection_sound : Prop
  pruning_allowed_only_when_invariants_tracked : Prop
  pruning_reduces_or_controls_complexity : Prop
  pruning_preserves_gauss_constraint : Prop
  moment_preserved_under_pruning : Prop
  hilbert_bound_preserved_under_pruning : Prop
  surgery_reconstructs_limit_artifact : Prop

/--
Future-branch probe certificate. This is a lightweight warning layer for proof branches
whose Gaussian or continuum derivations may become too large to handle monolithically.
-/
structure ContinuumBranchProbe (A : DirectedApproximationSystem)
    (S : GaussianFlowSurgery A) where
  branch : Type
  branch_complexity : branch → ℝ
  branch_requires_surgery : branch → Prop
  branch_has_external_certificate : branch → Prop
  branch_safe_to_probe : branch → Prop
  safe_probe_requires_invariant_record : Prop
  unsafe_branches_require_external_resolution : Prop

/--
The Gaussian/Gauss-law projection must survive the approximation limit. This is where
the Gaussian-smearing parameters and any supplementary formal or symbolic checks
should attach.
-/
structure GaussianProjectionSurvival (A : DirectedApproximationSystem) where
  finitePhysicalSpace := activePhysicalSubspace
  flow_surgery : GaussianFlowSurgery A
  branch_probe : ContinuumBranchProbe A flow_surgery
  continuumPhysicalSpace : Type
  finite_to_continuum_projection : finitePhysicalSpace → continuumPhysicalSpace
  projection_is_gauss_law_filter : Prop
  projection_commutes_with_approximation_limit : Prop
  confined_zero_energy_sectors_removed : Prop
  projection_survives_flow_surgery : Prop

/--
The spectral lower bound must remain uniform through the limit. This is the formal
version of “the gap does not decay to zero as the continuum is approached.”
-/
structure UniformSpectralBoundSurvival (A : DirectedApproximationSystem)
    (G : GaussianProjectionSurvival A) where
  continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace
  continuumNormSq : G.continuumPhysicalSpace → ℝ
  continuumEnergy : G.continuumPhysicalSpace → ℝ
  inherited_gap : ℝ
  inherited_gap_pos : 0 < inherited_gap
  inherited_gap_eq_finite_gap : inherited_gap = finiteProjectedGapCertificate.gap
  quadratic_bound_survives : ∀ Ψ : G.continuumPhysicalSpace,
    inherited_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ
