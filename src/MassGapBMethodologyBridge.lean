import Z3TernaryInvariant
import DouglasTier1Bridge
import SpectralGapCertificates

open MillenniumYangMillsDefs

noncomputable section

namespace MassGapBMethodology

/-!
# Mass-Gap-B Methodology Bridge

This file turns the research methodology in `Yang_Mills_Mapps_Gap_B` into
typed Lean surfaces that feed the existing proof chain.  It deliberately keeps
the same audit boundary as the rest of the project: finite arithmetic claims
are proved here, while continuum persistence and Wightman reconstruction remain
named obligations until supplied by analytic input.
-/

/-- Audit status for a Mass-Gap-B methodology layer after Lean translation. -/
inductive MethodologyStatus where
  | provedFiniteArithmetic
  | exactConstantPackage
  | namedAnalyticObligation
  | axiomaticSeed
deriving DecidableEq, Repr

/-- A compact method-to-Lean entry, kept in code so the bridge is not just prose. -/
structure MethodologyEntry where
  sourceLayer : String
  status : MethodologyStatus
  leanSurface : String
  caveat : String
deriving Repr

/-- Layer 7: the `62/63` arithmetic-hole regulator is now a finite Lean proof path. -/
def layer7ArithmeticHoleEntry : MethodologyEntry where
  sourceLayer := "ISABELLE_RECONSTRUCTION/Layer_7_Z_Sector_Exclusion.thy"
  status := .provedFiniteArithmetic
  leanSurface := "ArithmeticHoles.stabilityNum_le_125_of_inZSector_by_holes"
  caveat := "This proves the finite 729-state ceiling; it is not by itself A1-prime."

/-- Layer 8: harmonic redshift constants are exact rationals, not floats. -/
def layer8HarmonicRedshiftEntry : MethodologyEntry where
  sourceLayer := "ISABELLE_RECONSTRUCTION/Layer_8_Mass_Gap_Derivation.thy"
  status := .exactConstantPackage
  leanSurface := "HarmonicRedshift.deltaPureQ / deltaObservableQ"
  caveat := "These constants seed spectral packages only after units and Hamiltonian alignment are supplied."

/-- Layer 9: Wightman clustering remains a seed/obligation, matching the source layer. -/
def layer9DiscreteWightmanEntry : MethodologyEntry where
  sourceLayer := "ISABELLE_RECONSTRUCTION/Layer_9_Wightman_Axioms.thy"
  status := .axiomaticSeed
  leanSurface := "DiscreteWightmanSeed.clustering_at_observable_gap"
  caveat := "The source layer axiomatizes QFT correlation decay; this bridge records that honestly."

namespace ArithmeticHoles

/-- Planar part of the 729-sector stability numerator. -/
def planarSum (x y : Fin 9) : ℕ := x.val ^ 2 + y.val ^ 2

/-- Bounded finite analogue of `is_sum2sq_nat` used by Layer 7. -/
def boundedSumTwoSquares (n : ℕ) : Prop :=
  ∃ x y : Fin 9, planarSum x y = n

instance (n : ℕ) : Decidable (boundedSumTwoSquares n) := by
  unfold boundedSumTwoSquares
  infer_instance

/-- The finite 729-sector planar grid cannot realise the forbidden value `62`. -/
theorem not_boundedSumTwoSquares_62 : ¬ boundedSumTwoSquares 62 := by
  decide

/-- The finite 729-sector planar grid cannot realise the forbidden value `63`. -/
theorem not_boundedSumTwoSquares_63 : ¬ boundedSumTwoSquares 63 := by
  decide

theorem planarSum_ne_62 (x y : Fin 9) : planarSum x y ≠ 62 := by
  intro h
  exact not_boundedSumTwoSquares_62 ⟨x, y, h⟩

theorem planarSum_ne_63 (x y : Fin 9) : planarSum x y ≠ 63 := by
  intro h
  exact not_boundedSumTwoSquares_63 ⟨x, y, h⟩

/-- Once `62` and `63` are excluded, any planar value below `64` is at most `61`. -/
theorem planarSum_le_61_of_lt64_of_holes
    (x y : Fin 9) (h_lt : planarSum x y < 64)
    (h62 : planarSum x y ≠ 62) (h63 : planarSum x y ≠ 63) :
    planarSum x y ≤ 61 := by
  omega

theorem planarSum_le_61_of_lt64 (x y : Fin 9)
    (h_lt : planarSum x y < 64) : planarSum x y ≤ 61 :=
  planarSum_le_61_of_lt64_of_holes x y h_lt
    (planarSum_ne_62 x y) (planarSum_ne_63 x y)

/-- Every `Fin 9` Z-coordinate has square at most `64`. -/
theorem zCoord_sq_le_64 (z : Fin 9) : z.val ^ 2 ≤ 64 := by
  fin_cases z <;> norm_num

/--
Layer-7 style Z-sector ceiling: instead of directly enumerating all 729 states,
factor the proof through the `62/63` arithmetic holes recorded in the research
methodology.
-/
theorem stabilityNum_le_125_of_inZSector_by_holes :
    ∀ t : HZ9, inZSector t → stabilityNum t ≤ 125 := by
  intro t ht
  have hz_bound : t.2.2.val ^ 2 ≤ 64 := zCoord_sq_le_64 t.2.2
  have h_planar_lt_z : planarSum t.1 t.2.1 < t.2.2.val ^ 2 := by
    simpa [planarSum, HZ9.x, HZ9.y, HZ9.z] using ht.1
  have h_planar_lt64 : planarSum t.1 t.2.1 < 64 := lt_of_lt_of_le h_planar_lt_z hz_bound
  have h_planar_le61 : planarSum t.1 t.2.1 ≤ 61 :=
    planarSum_le_61_of_lt64 t.1 t.2.1 h_planar_lt64
  unfold stabilityNum planarSum HZ9.x HZ9.y HZ9.z at *
  omega

/-- The arithmetic-hole path gives the same rational stability ceiling. -/
theorem zSectorStabilityCeiling_by_holes :
    ∀ t : HZ9, inZSector t → stability t ≤ zSectorPeakStability := by
  intro t ht
  have hnum : stabilityNum t ≤ 125 := stabilityNum_le_125_of_inZSector_by_holes t ht
  have hnumQ : (stabilityNum t : ℚ) ≤ (125 : ℚ) := by exact_mod_cast hnum
  unfold stability zSectorPeakStability
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 192)).mpr hnumQ

/-- The Layer-7 route also yields the downstream threshold exclusion. -/
theorem zSectorThresholdExclusion_by_holes :
    ∀ t : HZ9, inZSector t → stability t < vacuumThreshold := by
  intro t ht
  exact lt_of_le_of_lt
    (zSectorStabilityCeiling_by_holes t ht)
    zSectorPeakStability_lt_vacuumThreshold

end ArithmeticHoles

namespace HarmonicRedshift

/-- Exact rational encoding of `-6847.56`. -/
def kappaBindingQ : ℚ := -171189 / 25

def colorCountQ : ℚ := 3

def flavorCountQ : ℚ := 15

/-- Pure-gauge mass-gap scale from Layer 8, as an exact rational. -/
def deltaPureQ : ℚ := |kappaBindingQ| / colorCountQ

/-- Observable harmonic mass-gap scale from Layer 8, as an exact rational. -/
def deltaObservableQ : ℚ := |kappaBindingQ| / flavorCountQ

theorem kappaBindingQ_abs : |kappaBindingQ| = 171189 / 25 := by
  norm_num [kappaBindingQ]

theorem deltaPureQ_eq : deltaPureQ = 57063 / 25 := by
  norm_num [deltaPureQ, kappaBindingQ, colorCountQ]

theorem deltaObservableQ_eq : deltaObservableQ = 57063 / 125 := by
  norm_num [deltaObservableQ, kappaBindingQ, flavorCountQ]

theorem deltaPureQ_pos : 0 < deltaPureQ := by
  norm_num [deltaPureQ, kappaBindingQ, colorCountQ]

theorem deltaObservableQ_pos : 0 < deltaObservableQ := by
  norm_num [deltaObservableQ, kappaBindingQ, flavorCountQ]

/-- The pure-gauge scale is exactly the fifth harmonic of the observable scale. -/
theorem fifthHarmonicBridge : deltaPureQ = 5 * deltaObservableQ := by
  norm_num [deltaPureQ, deltaObservableQ, kappaBindingQ, colorCountQ, flavorCountQ]

def deltaPureR : ℝ := (deltaPureQ : ℝ)

def deltaObservableR : ℝ := (deltaObservableQ : ℝ)

theorem deltaPureR_pos : 0 < deltaPureR := by
  unfold deltaPureR
  exact_mod_cast deltaPureQ_pos

theorem deltaObservableR_pos : 0 < deltaObservableR := by
  unfold deltaObservableR
  exact_mod_cast deltaObservableQ_pos

theorem deltaPureR_eq_fifth_harmonic : deltaPureR = 5 * deltaObservableR := by
  unfold deltaPureR deltaObservableR
  exact_mod_cast fifthHarmonicBridge

/--
Use the observable Layer-8 harmonic scale as the gap in the existing Step-E
spectral certificate, once the caller supplies the Hilbert-space correlation
data and orthogonality decay proof.
-/
def observableGapSpectralCertificate
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (correlation_constant : ℝ) (h_corr : 0 ≤ correlation_constant)
    (vacuum : H) (observable : H → H)
    (orthogonal_decay : ∀ ψ : H,
      inner ℝ ψ vacuum = 0 → |inner ℝ ψ vacuum| = 0) :
    ClayStepE.SpectralGapCertificate H where
  spectral_gap := deltaObservableR
  spectral_gap_pos := deltaObservableR_pos
  correlation_constant := correlation_constant
  correlation_constant_nonneg := h_corr
  vacuum := vacuum
  observable := observable
  vacuum_orthogonal_decay := orthogonal_decay

@[simp] theorem observableGapSpectralCertificate_gap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (correlation_constant : ℝ) (h_corr : 0 ≤ correlation_constant)
    (vacuum : H) (observable : H → H)
    (orthogonal_decay : ∀ ψ : H,
      inner ℝ ψ vacuum = 0 → |inner ℝ ψ vacuum| = 0) :
    (observableGapSpectralCertificate correlation_constant h_corr vacuum observable
      orthogonal_decay).spectral_gap = deltaObservableR := rfl

end HarmonicRedshift

/--
Named A1-prime bridge input from the Mass-Gap-B methodology.  The finite fold
constant is already proved in `Z3TernaryInvariant`; the uniform bound remains
the explicit analytic obligation.
-/
structure A1PrimeMethodologyObligations
    (Q : ∀ N, Z3TernaryInvariant N) where
  uniform_bound : ∀ N, Z3Ternary.cFold ≤ (Q N).gap_value
  continuum_gap : { Delta : ℝ // Z3Ternary.cFold ≤ Delta }

namespace A1PrimeMethodologyObligations

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- Convert the named Mass-Gap-B A1-prime obligations into the existing persistence certificate. -/
def toContinuumPersistenceCertificate
    (A : A1PrimeMethodologyObligations Q) :
    ContinuumPersistenceCertificate Q :=
  ContinuumPersistenceCertificate.ofFoldOperator A.uniform_bound A.continuum_gap

theorem persistence_constant_eq_fold
    (A : A1PrimeMethodologyObligations Q) :
    A.toContinuumPersistenceCertificate.c = Z3Ternary.cFold := rfl

theorem persistence_constant_eq_three_halves
    (A : A1PrimeMethodologyObligations Q) :
    A.toContinuumPersistenceCertificate.c = 3 / 2 := by
  simp [toContinuumPersistenceCertificate]

theorem continuum_gap_positive
    (A : A1PrimeMethodologyObligations Q) :
    0 < A.toContinuumPersistenceCertificate.continuum_gap.val :=
  A.toContinuumPersistenceCertificate.continuum_gap_pos

end A1PrimeMethodologyObligations

/--
Layer-9-style discrete Wightman seed.  This mirrors the source layer honestly:
correlation decay is supplied as an axiom/assumption, then rewritten at the
observable harmonic gap.
-/
structure DiscreteWightmanSeed where
  correlation_decay : ℝ → ℝ → ℝ
  mass_parameter : ℝ
  mass_parameter_eq_observable : mass_parameter = HarmonicRedshift.deltaObservableR
  cluster_decomposition_axiom : ∀ x y : ℝ,
    correlation_decay x y ≤ Real.exp (-mass_parameter * |x - y|)

namespace DiscreteWightmanSeed

theorem clustering_at_observable_gap
    (W : DiscreteWightmanSeed) (x y : ℝ) :
    W.correlation_decay x y ≤
      Real.exp (-HarmonicRedshift.deltaObservableR * |x - y|) := by
  simpa [W.mass_parameter_eq_observable] using W.cluster_decomposition_axiom x y

end DiscreteWightmanSeed

end MassGapBMethodology
