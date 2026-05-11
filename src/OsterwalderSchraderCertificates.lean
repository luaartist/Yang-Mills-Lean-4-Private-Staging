import Mathlib
import DirectedLimitCertificates

namespace ClayStepE

/-- Osterwalder-Schrader reflection positivity on a positive-time subspace. -/
structure ReflectionPositivityAxiom (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  theta : H → H
  positive_time_subspace : Set H
  reflection_positive : ∀ F : H, F ∈ positive_time_subspace → 0 ≤ inner ℝ (theta F) F

theorem reflection_positivity_axiom_holds
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (RP : ReflectionPositivityAxiom H)
    (F : H) (hF : F ∈ RP.positive_time_subspace) :
    0 ≤ inner ℝ (RP.theta F) F := by
  exact RP.reflection_positive F hF

theorem reflection_positivity_preserved_under_reconstruction
    {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (RP : ReflectionPositivityAxiom H)
    (U : H → K)
    (inner_preserved : ∀ x y : H, inner ℝ (U x) (U y) = inner ℝ x y)
    (F : H) (hF : F ∈ RP.positive_time_subspace) :
    0 ≤ inner ℝ (U (RP.theta F)) (U F) := by
  rw [inner_preserved]
  exact RP.reflection_positive F hF

theorem reflection_positive_side_condition
    {H : Type} (sys : DirectedApproximationSystem H)
    (h_full : sys.fully_valid_continuum_limit) :
    sys.reflection_positive = true := by
  unfold DirectedApproximationSystem.fully_valid_continuum_limit at h_full
  exact h_full.right.right.right.left

/-- Bundled OS reconstruction certificate used for the Step E to Wightman handoff. -/
structure OsterwalderSchraderCertificate (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  reflection : ReflectionPositivityAxiom H
  euclidean_covariance : Prop
  schwinger_symmetry : Prop
  clustering : Prop
  reconstructed_hilbert_space_exists : Prop

def OsterwalderSchraderCertificate.allObligations
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (OS : OsterwalderSchraderCertificate H) : Prop :=
  (∀ F : H, F ∈ OS.reflection.positive_time_subspace →
      0 ≤ inner ℝ (OS.reflection.theta F) F) ∧
    OS.euclidean_covariance ∧
    OS.schwinger_symmetry ∧
    OS.clustering ∧
    OS.reconstructed_hilbert_space_exists

theorem os_certificate_reflection_obligation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (OS : OsterwalderSchraderCertificate H) :
    ∀ F : H, F ∈ OS.reflection.positive_time_subspace →
      0 ≤ inner ℝ (OS.reflection.theta F) F := by
  intro F hF
  exact OS.reflection.reflection_positive F hF

theorem os_certificate_all_obligations
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (OS : OsterwalderSchraderCertificate H)
    (h_covariance : OS.euclidean_covariance)
    (h_symmetry : OS.schwinger_symmetry)
    (h_clustering : OS.clustering)
    (h_reconstruction : OS.reconstructed_hilbert_space_exists) :
    OS.allObligations := by
  exact ⟨os_certificate_reflection_obligation OS,
    h_covariance, h_symmetry, h_clustering, h_reconstruction⟩

end ClayStepE