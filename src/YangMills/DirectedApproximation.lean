import DirectedLimitCertificates
import Mathlib

noncomputable section

/--
Continuum lift obligations. These are not asserted here; they are the exact next proof
targets needed to turn the finite projected certificate into a Clay-facing continuum
argument.
-/
structure DirectedApproximationSystem where
  approximationIndex : Type
  continuumStateSpace : Type
  approximationStateSpace : approximationIndex → Type
  approximationFilter : Filter approximationIndex
  latticeSpacing : approximationIndex → ℝ
  volumeScale : approximationIndex → ℝ
  directed_refinement : Prop
  lattice_spacing_tends_to_zero : Filter.Tendsto latticeSpacing approximationFilter (nhds 0)
  volume_tends_to_infinity : Filter.Tendsto volumeScale approximationFilter Filter.atTop

/-! ## Concrete Nat-indexed directed approximation scaffold -/

/-- Canonical lattice spacing for the first explicit continuum ladder. -/
def natLatticeSpacing (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- Canonical volume scale for the first explicit continuum ladder. -/
def natVolumeScale (n : ℕ) : ℝ := (n : ℝ) + 1

lemma natLatticeSpacing_tendsto_zero :
    Filter.Tendsto natLatticeSpacing Filter.atTop (nhds 0) := by
  unfold natLatticeSpacing
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma natVolumeScale_tendsto_atTop :
    Filter.Tendsto natVolumeScale Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  refine ⟨N, ?_⟩
  intro a ha
  dsimp [natVolumeScale]
  have hNa : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  linarith

/--
An infinite-coordinate continuum scaffold used to break the concrete `729`
pattern on the continuum side while leaving the closed finite approximation
proof intact.
-/
abbrev InfiniteCoordinateStateSpace := ℕ → ℝ

instance : Infinite InfiniteCoordinateStateSpace := by
  dsimp [InfiniteCoordinateStateSpace]
  infer_instance

/--
Zero-extend a closed `729`-state vector into the infinite-coordinate continuum
scaffold. This is the first typed bridge from the finite proof object into an
honestly infinite carrier.
-/
def finite729ToInfiniteCoordinateStateSpace
    (ψ : EuclideanSpace ℝ (Fin 729)) : InfiniteCoordinateStateSpace :=
  fun n => if h : n < 729 then ψ.ofLp ⟨n, h⟩ else 0

@[simp] lemma finite729ToInfiniteCoordinateStateSpace_apply_fin
    (ψ : EuclideanSpace ℝ (Fin 729)) (n : Fin 729) :
    finite729ToInfiniteCoordinateStateSpace ψ n = ψ.ofLp n := by
  simp [finite729ToInfiniteCoordinateStateSpace, n.is_lt]

lemma finite729ToInfiniteCoordinateStateSpace_apply_of_ge
    (ψ : EuclideanSpace ℝ (Fin 729)) {n : ℕ} (h : 729 ≤ n) :
    finite729ToInfiniteCoordinateStateSpace ψ n = 0 := by
  simp [finite729ToInfiniteCoordinateStateSpace, Nat.not_lt.mpr h]

/-- A proof-grade replacement for the earlier prose target: spacing tends to zero and volume tends to infinity. -/
structure NatDirectedApproximationCertificate where
  latticeSpacing : ℕ → ℝ
  volumeScale : ℕ → ℝ
  lattice_spacing_tends_to_zero : Filter.Tendsto latticeSpacing Filter.atTop (nhds 0)
  volume_tends_to_infinity : Filter.Tendsto volumeScale Filter.atTop Filter.atTop

def natDirectedApproximationCertificate : NatDirectedApproximationCertificate where
  latticeSpacing := natLatticeSpacing
  volumeScale := natVolumeScale
  lattice_spacing_tends_to_zero := natLatticeSpacing_tendsto_zero
  volume_tends_to_infinity := natVolumeScale_tendsto_atTop

/-- The concrete Nat ladder as a typed directed approximation system. -/
def NatDirectedApproximationCertificate.toDirectedApproximationSystem
    (C : NatDirectedApproximationCertificate) : DirectedApproximationSystem where
  approximationIndex := ℕ
  continuumStateSpace := InfiniteCoordinateStateSpace
  approximationStateSpace := fun _ => EuclideanSpace ℝ (Fin 729)
  approximationFilter := Filter.atTop
  latticeSpacing := C.latticeSpacing
  volumeScale := C.volumeScale
  directed_refinement := True
  lattice_spacing_tends_to_zero := C.lattice_spacing_tends_to_zero
  volume_tends_to_infinity := C.volume_tends_to_infinity

def natDirectedApproximationSystem : DirectedApproximationSystem :=
  natDirectedApproximationCertificate.toDirectedApproximationSystem

theorem natDirectedApproximationSystem_continuumStateSpace_infinite :
    Infinite natDirectedApproximationSystem.continuumStateSpace := by
  dsimp [natDirectedApproximationSystem,
    NatDirectedApproximationCertificate.toDirectedApproximationSystem,
    InfiniteCoordinateStateSpace]
  infer_instance

lemma natDirectedApproximationSystem_lattice_spacing_tends_to_zero :
    Filter.Tendsto natDirectedApproximationSystem.latticeSpacing
      natDirectedApproximationSystem.approximationFilter (nhds 0) :=
  natDirectedApproximationSystem.lattice_spacing_tends_to_zero

lemma natDirectedApproximationSystem_volume_tends_to_infinity :
    Filter.Tendsto natDirectedApproximationSystem.volumeScale
      natDirectedApproximationSystem.approximationFilter Filter.atTop :=
  natDirectedApproximationSystem.volume_tends_to_infinity

/--
Compatibility data interpreting the continuum harness as a concrete Step E side-condition
bundle. The harness keeps the full directed family, while `ClayStepE` asks for a single
audited approximation record with explicit positivity and symmetry obligations.
-/
structure ClayStepECompatibility (A : DirectedApproximationSystem) where
  sample_index : A.approximationIndex
  gauge_fixed : Bool
  reflection_positive : Bool
  euclidean_invariant : Bool
  clustering_rate : ℝ
  energy_lower_bound : ℝ
  sample_lattice_spacing_pos : 0 < A.latticeSpacing sample_index
  sample_volume_pos : 0 < A.volumeScale sample_index
  gauge_fixed_true : gauge_fixed = true
  reflection_positive_true : reflection_positive = true
  euclidean_invariant_true : euclidean_invariant = true
  clustering_rate_pos : 0 < clustering_rate
  energy_lower_bound_pos : 0 < energy_lower_bound

/-- Collapse one audited harness stage into the simpler Step E directed system. -/
def DirectedApproximationSystem.toClayStepESystem
    (A : DirectedApproximationSystem) (C : ClayStepECompatibility A) :
    ClayStepE.DirectedApproximationSystem A.continuumStateSpace where
  lattice_spacing := A.latticeSpacing C.sample_index
  volume := A.volumeScale C.sample_index
  gauge_fixed := C.gauge_fixed
  energy_lower_bound := C.energy_lower_bound
  reflection_positive := C.reflection_positive
  euclidean_invariant := C.euclidean_invariant
  clustering_rate := C.clustering_rate

lemma DirectedApproximationSystem.toClayStepE_valid_continuum_limit
    (A : DirectedApproximationSystem) (C : ClayStepECompatibility A) :
    (A.toClayStepESystem C).valid_continuum_limit := by
  exact ⟨C.sample_lattice_spacing_pos, C.sample_volume_pos, C.gauge_fixed_true,
    C.reflection_positive_true, C.energy_lower_bound_pos⟩

lemma DirectedApproximationSystem.toClayStepE_fully_valid_continuum_limit
    (A : DirectedApproximationSystem) (C : ClayStepECompatibility A) :
    (A.toClayStepESystem C).fully_valid_continuum_limit := by
  exact ⟨C.sample_lattice_spacing_pos, C.sample_volume_pos, C.gauge_fixed_true,
    C.reflection_positive_true, C.energy_lower_bound_pos, C.euclidean_invariant_true,
    C.clustering_rate_pos⟩

/-- The harness can reuse the Step E positivity theorem once a compatibility witness is supplied. -/
theorem DirectedApproximationSystem.limit_gap_positive_via_clay_stepE
  (A : DirectedApproximationSystem) (C : ClayStepECompatibility A)
  [NormedAddCommGroup A.continuumStateSpace]
  [InnerProductSpace ℝ A.continuumStateSpace]
  [CompleteSpace A.continuumStateSpace]
    (gap_n : ℕ → ℝ)
    (gap_pos : ∀ n, 0 < gap_n n)
    (uniform_lower_bound : ∀ n, gap_n n ≥ C.energy_lower_bound)
    (limit_gap : ℝ)
    (h_tendsto : Filter.Tendsto gap_n Filter.atTop (nhds limit_gap)) :
    0 < limit_gap := by
  exact ClayStepE.gap_survives_continuum_limit
    (sys := A.toClayStepESystem C)
    (h_valid := A.toClayStepE_valid_continuum_limit C)
    (gap_n := gap_n)
    (gap_pos := gap_pos)
    (uniform_lower_bound := uniform_lower_bound)
    (limit_gap := limit_gap)
    h_tendsto
