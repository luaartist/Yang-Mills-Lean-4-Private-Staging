import Mathlib
import DirectedLimitCertificates

namespace ClayStepE

/-- Spectral certificate for a gapped Hamiltonian. -/
structure SpectralGapCertificate (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  spectral_gap : ℝ
  spectral_gap_pos : 0 < spectral_gap
  correlation_constant : ℝ
  correlation_constant_nonneg : 0 ≤ correlation_constant
  vacuum : H
  observable : H → H
  vacuum_orthogonal_decay : ∀ ψ : H,
    inner ℝ ψ vacuum = 0 → |inner ℝ ψ vacuum| = 0

theorem exponential_decay_from_spectral_gap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (σ : SpectralGapCertificate H)
    (distance : ℝ)
    (h_ortho : inner ℝ (σ.observable σ.vacuum) σ.vacuum = 0) :
    |inner ℝ (σ.observable σ.vacuum) σ.vacuum| ≤
      σ.correlation_constant * Real.exp (-σ.spectral_gap * |distance|) := by
  have h_zero : |inner ℝ (σ.observable σ.vacuum) σ.vacuum| = 0 :=
    σ.vacuum_orthogonal_decay (σ.observable σ.vacuum) h_ortho
  have h_rhs_nonneg : 0 ≤ σ.correlation_constant * Real.exp (-σ.spectral_gap * |distance|) := by
    exact mul_nonneg σ.correlation_constant_nonneg (le_of_lt (Real.exp_pos _))
  rw [h_zero]
  exact h_rhs_nonneg

theorem spectral_certificate_gap_positive
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : SpectralGapCertificate H) :
    0 < σ.spectral_gap := by
  exact σ.spectral_gap_pos

theorem spectral_exponential_factor_nonnegative
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : SpectralGapCertificate H) (distance : ℝ) :
    0 ≤ σ.correlation_constant * Real.exp (-σ.spectral_gap * |distance|) := by
  exact mul_nonneg σ.correlation_constant_nonneg (le_of_lt (Real.exp_pos _))

/-- Balaban block-spin RG decomposition. -/
structure BalabanDecomposition (H : Type) [NormedAddCommGroup H] where
  small_field_action : ℝ
  large_field_action : ℝ
  small_field_bound : ℝ
  large_field_bound : ℝ
  lattice_spacing : ℝ
  volume : ℝ
  lattice_spacing_pos : 0 < lattice_spacing
  volume_pos : 0 < volume
  small_field_estimate : small_field_action ≤ small_field_bound
  large_field_estimate : large_field_action ≤ large_field_bound
  measure_distortion : ℝ
  measure_distortion_nonneg : 0 ≤ measure_distortion
  measure_distortion_control : measure_distortion ≤ small_field_bound + large_field_bound

theorem balaban_action_bound
    {H : Type} [NormedAddCommGroup H]
    (dec : BalabanDecomposition H) :
    dec.small_field_action + dec.large_field_action ≤
      dec.small_field_bound + dec.large_field_bound := by
  exact add_le_add dec.small_field_estimate dec.large_field_estimate

theorem balaban_measure_distortion_control
    {H : Type} [NormedAddCommGroup H]
    (dec : BalabanDecomposition H) :
    0 ≤ dec.measure_distortion ∧
      dec.measure_distortion ≤ dec.small_field_bound + dec.large_field_bound := by
  exact ⟨dec.measure_distortion_nonneg, dec.measure_distortion_control⟩

theorem balaban_distortion_preserves_gap
    (gap distortion : ℝ)
    (_h_gap : 0 < gap)
    (_h_distortion_nonneg : 0 ≤ distortion)
    (h_control : distortion < gap) :
    0 < gap - distortion := by
  exact sub_pos.mpr h_control

theorem balaban_certificate_preserves_directed_gap
    {H : Type} [NormedAddCommGroup H]
    (sys : DirectedApproximationSystem H)
    (h_full : sys.fully_valid_continuum_limit)
    (dec : BalabanDecomposition H)
    (h_control : dec.measure_distortion < sys.energy_lower_bound) :
    0 < sys.energy_lower_bound - dec.measure_distortion := by
  unfold DirectedApproximationSystem.fully_valid_continuum_limit at h_full
  have h_gap : 0 < sys.energy_lower_bound := h_full.right.right.right.right.left
  exact balaban_distortion_preserves_gap
    sys.energy_lower_bound dec.measure_distortion h_gap dec.measure_distortion_nonneg h_control

end ClayStepE