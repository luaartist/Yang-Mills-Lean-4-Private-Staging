import MillenniumCore

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

/--
The endpoint surface needed to turn a spectral exclusion theorem for the chosen
Hamiltonian into the Clay-facing mass-gap spectrum certificate.
-/
structure SpectralExclusionPortSurface
  (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) (Delta : ℝ) where
  gap_pos : 0 < Delta
  spectrum_exclusion :
    ∀ E, E ∈ spectrum ℝ qft.wightman.hamiltonian → E = 0 ∨ Delta ≤ E

namespace SpectralExclusionPortSurface

variable {G : Type} [CompactGaugeGroup G]
  {qft : QuantumYangMillsTheory G} {Delta : ℝ}

/-- Convert the audited spectral port into the existing Clay-facing certificate. -/
def toHamiltonianSpectralExclusionCertificate
    (S : SpectralExclusionPortSurface G qft Delta) :
    HamiltonianSpectralExclusionCertificate G qft Delta where
  gap_pos := S.gap_pos
  spectrum_exclusion := S.spectrum_exclusion

theorem to_hasMassGapSpectrum
    (S : SpectralExclusionPortSurface G qft Delta) :
    HasMassGapSpectrum G qft Delta := by
  exact S.toHamiltonianSpectralExclusionCertificate.to_hasMassGapSpectrum

end SpectralExclusionPortSurface

end