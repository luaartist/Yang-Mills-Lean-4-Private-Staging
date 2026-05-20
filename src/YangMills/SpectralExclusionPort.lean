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

/-! ## Weyl-style reduction: HasMassGap + approximate-eigenvector data → SpectralExclusionPortSurface

The Wightman axioms already supply the Hamiltonian's self-adjointness,
positivity, and the fact that the vacuum lies in the kernel. The remaining
content needed to upgrade the quadratic-form mass gap (`HasMassGap`, which
controls `⟨Hψ, ψ⟩` on vacuum-orthogonal `ψ`) to the Clay spectral statement
(`SpectralExclusionPortSurface`, which controls `spectrum H` directly) is the
**Weyl approximate-eigenvector criterion**: for a bounded self-adjoint operator
on a Hilbert space, every nonzero spectral value admits a sequence of
approximate eigenvectors orthogonal to any chosen unit vector in the kernel.

We name this content as a single bridge structure. Producing it for a concrete
QFT is the standard self-adjoint spectral theory step; it is *not* part of the
Yang-Mills construction problem itself. With this bridge in hand the transfer
to `SpectralExclusionPortSurface` becomes a pure ε/Δ argument. -/

/-- Approximate-eigenvector data for the Hamiltonian, providing for every
positive spectral value `E` and every tolerance `ε > 0` a vacuum-orthogonal
unit vector `ψ` whose energy expectation undershoots `E + ε`.

This is the standard "Weyl criterion + projection onto the vacuum complement"
content for bounded self-adjoint operators on Hilbert spaces. -/
structure WeylSpectralApproximation
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) where
  approximate_eigenvector :
    ∀ {E : ℝ}, E ∈ spectrum ℝ qft.wightman.hamiltonian → 0 < E →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ ψ : qft.hilbertSpace,
          inner ℝ ψ qft.wightman.vacuum = 0 ∧
            inner ℝ ψ ψ = 1 ∧
            inner ℝ (qft.wightman.hamiltonian ψ) ψ ≤ E + ε

namespace WeylSpectralApproximation

variable {G : Type} [CompactGaugeGroup G] {qft : QuantumYangMillsTheory G}

/--
**Main analytic reduction.** A quadratic-form mass gap `HasMassGap G qft Δ`,
together with Weyl approximate-eigenvector data, gives the full Clay-facing
spectral exclusion port at the same `Δ`.

The vacuum branch (`E = 0`) is handled by the fact that Wightman's
`is_hamiltonian_positive` and `spectrum_nonneg` give `0 ≤ E`; combined with
the contrapositive of the approximate-eigenvector hypothesis, every spectral
value is either zero or at least `Δ`.
-/
theorem to_spectralExclusionPortSurface
    (W : WeylSpectralApproximation G qft) {Δ : ℝ}
    (h_gap : HasMassGap G qft Δ) :
    SpectralExclusionPortSurface G qft Δ where
  gap_pos := h_gap.1
  spectrum_exclusion := by
    intro E hE_mem
    -- Wightman positivity gives E ≥ 0.
    have hE_nonneg : 0 ≤ E := qft.wightman.spectrum_nonneg E hE_mem
    rcases eq_or_lt_of_le hE_nonneg with hE_zero | hE_pos
    · exact Or.inl hE_zero.symm
    · -- E > 0: use Weyl approximation + the quadratic-form bound.
      refine Or.inr ?_
      -- Suppose for contradiction E < Δ. Choose ε = (Δ - E) / 2 > 0.
      by_contra hlt
      push_neg at hlt
      -- hlt : E < Δ
      have hgap_pos : 0 < Δ - E := sub_pos.mpr hlt
      set ε : ℝ := (Δ - E) / 2 with hε_def
      have hε_pos : 0 < ε := by
        rw [hε_def]; exact half_pos hgap_pos
      obtain ⟨ψ, hψ_orth, hψ_norm, hψ_energy⟩ :=
        W.approximate_eigenvector hE_mem hE_pos hε_pos
      -- Quadratic-form bound: Δ * ⟨ψ,ψ⟩ ≤ ⟨Hψ,ψ⟩
      have h_qbound : Δ * inner ℝ ψ ψ ≤ inner ℝ (qft.wightman.hamiltonian ψ) ψ :=
        h_gap.2 ψ hψ_orth
      -- Specialise via ⟨ψ,ψ⟩ = 1.
      rw [hψ_norm, mul_one] at h_qbound
      -- So Δ ≤ ⟨Hψ,ψ⟩ ≤ E + ε = E + (Δ - E)/2 = (Δ + E)/2 < Δ. Contradiction.
      have hchain : Δ ≤ E + ε := le_trans h_qbound hψ_energy
      have hε_lt : E + ε < Δ := by
        rw [hε_def]; linarith
      exact (lt_irrefl Δ) (lt_of_le_of_lt hchain hε_lt)

end WeylSpectralApproximation

end