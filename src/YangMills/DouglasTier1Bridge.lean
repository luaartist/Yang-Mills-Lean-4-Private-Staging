import OsterwalderSchraderReconstruction
import MillenniumCore

open MillenniumYangMillsDefs

noncomputable section

namespace DouglasTier1Bridge

/-- Audit status for a Douglas upstream surface before it is allowed to feed the main proof. -/
inductive ExtractionStatus where
  | verifiedImportCandidate
  | patternOnly
  | blockedByAxiomsOrSorries
deriving DecidableEq, Repr

/-- A compact, in-Lean extraction note for the Tier 1 upstream material. -/
structure ExtractionMapEntry where
  source : String
  upstreamLean : String
  status : ExtractionStatus
  userModelNeed : String
  caveat : String
deriving Repr

/-- Douglas `lgt`: periodic lattice distance lemmas are clean metric fuel. -/
def lgtPeriodicDistanceEntry : ExtractionMapEntry where
  source := "mrdouglasny/lgt"
  upstreamLean := "LGT/Lattice/LatticeDistance.lean"
  status := .verifiedImportCandidate
  userModelNeed := "finite Z3/T^d distance control for fold and clustering surfaces"
  caveat := "Port only the interface first; do not attach it to A1-prime without a uniform-gap proof."

/-- Douglas `lgt`: strong-coupling decay is useful theorem fuel for clustering rates. -/
def lgtStrongCouplingDecayEntry : ExtractionMapEntry where
  source := "mrdouglasny/lgt"
  upstreamLean := "LGT/MassGap/StrongCoupling.lean"
  status := .verifiedImportCandidate
  userModelNeed := "positive exponential clustering rate for the OS clustering witness"
  caveat := "The theorem is a strong-coupling lattice result; a continuum-survival argument is still separate."

/-- Douglas `spectral-positivity`: Jentzsch/Perron-Frobenius is the cleanest spectral-upgrade target. -/
def spectralPositivityEntry : ExtractionMapEntry where
  source := "mrdouglasny/spectral-positivity"
  upstreamLean := "SpectralPositivity/Operator/JentzschProof.lean"
  status := .verifiedImportCandidate
  userModelNeed := "strict spectral separation feeding Hamiltonian spectrum exclusion"
  caveat := "Eigenvalue separation still has to be transported to Mathlib spectrum exclusion for the chosen QFT Hamiltonian."

/-- Douglas `pphi2`: architecture is useful, but uniform gap statements are not clean proof fuel yet. -/
def pphi2UniformGapEntry : ExtractionMapEntry where
  source := "mrdouglasny/pphi2"
  upstreamLean := "Pphi2/TransferMatrix/SpectralGap.lean"
  status := .blockedByAxiomsOrSorries
  userModelNeed := "OS packaging and transfer-matrix patterns"
  caveat := "The uniform and lower-bound mass-gap statements are axioms; upstream also has active sorries elsewhere."

/-- Minimal metric interface extracted from the `lgt` periodic-distance layer. -/
structure PeriodicDistanceInterface (Point : Type u) where
  dist : Point → Point → ℕ
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

namespace PeriodicDistanceInterface

variable {Point : Type u} (D : PeriodicDistanceInterface Point)

/-- Symmetric triangle form matching the link-distance hypothesis in Douglas `lgt`. -/
theorem dist_triangle_symm (x y z : Point) :
    D.dist x y ≤ D.dist x z + D.dist z y := by
  simpa [D.dist_comm y z] using D.dist_triangle x z y

end PeriodicDistanceInterface

/--
Abstract strong-coupling exponential-decay surface distilled from Douglas `lgt`.

The upstream theorem supplies this shape with `alpha = dobrushinAlpha n d beta`.
This record deliberately keeps only the part our OS bridge needs: a positive
rate and a decay bound over a periodic plaquette distance.
-/
structure StrongCouplingDecaySurface (Plaquette : Type u) where
  alpha : ℝ
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  prefactor : ℝ
  prefactor_nonneg : 0 ≤ prefactor
  distance : Plaquette → Plaquette → ℕ
  correlation : Plaquette → Plaquette → ℝ
  decay_bound : ∀ p q,
    |correlation p q| ≤ prefactor * alpha ^ ((distance p q - 1) / 2)

namespace StrongCouplingDecaySurface

variable {Plaquette : Type u} (D : StrongCouplingDecaySurface Plaquette)

/-- The positive exponential rate carried by a Dobrushin coefficient `0 < alpha < 1`. -/
def exponentialRate : ℝ := -Real.log D.alpha / 2

theorem exponentialRate_pos : 0 < D.exponentialRate := by
  unfold exponentialRate
  have hlog_neg : Real.log D.alpha < 0 := Real.log_neg D.alpha_pos D.alpha_lt_one
  have hneg_pos : 0 < -Real.log D.alpha := neg_pos.mpr hlog_neg
  nlinarith

theorem decay_factor_nonneg (p q : Plaquette) :
    0 ≤ D.alpha ^ ((D.distance p q - 1) / 2) := by
  exact pow_nonneg (le_of_lt D.alpha_pos) _

/-- Feed the audited decay rate into the existing OS clustering-witness slot. -/
def toClusteringWitness {A : DirectedApproximationSystem}
    (sample_index : A.approximationIndex) : ClusteringWitness A where
  sample_index := sample_index
  clustering_rate := D.exponentialRate
  clustering_rate_pos := D.exponentialRate_pos

@[simp] theorem toClusteringWitness_holds {A : DirectedApproximationSystem}
    (sample_index : A.approximationIndex) :
    (D.toClusteringWitness (A := A) sample_index).holds := by
  exact D.exponentialRate_pos

end StrongCouplingDecaySurface

/--
The exact port surface needed to turn Jentzsch/Perron-Frobenius separation into
the project's final Mathlib-spectrum mass-gap statement.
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
    MillenniumYangMills.HamiltonianSpectralExclusionCertificate G qft Delta where
  gap_pos := S.gap_pos
  spectrum_exclusion := S.spectrum_exclusion

theorem to_hasMassGapSpectrum
    (S : SpectralExclusionPortSurface G qft Delta) :
    MillenniumYangMills.HasMassGapSpectrum G qft Delta := by
  exact S.toHamiltonianSpectralExclusionCertificate.to_hasMassGapSpectrum

end SpectralExclusionPortSurface

end DouglasTier1Bridge
