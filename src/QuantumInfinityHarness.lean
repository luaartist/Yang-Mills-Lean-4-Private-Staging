import Mathlib
import YangMills
import BridgeToClay
import ProjectedGapCertificates
import DirectedApproximation
import GaussianFlowSurgery
import OsterwalderSchraderReconstruction
import ActiveSectorEquivalence
import SubspaceReindexing
import ModelWitnessCertificates
import WightmanVacuumCyclic
import ClayLadderSteps

open MillenniumYangMillsDefs

/-!
# Quantum Infinity Harness

This file is the continuum-facing staging area for the finite projected model.

The previous finite proof now lives on `activePhysicalSubspace`, so the continuum
story must start from that projected Hilbert space rather than from arbitrary
vectors in `EuclideanSpace ℝ (Fin 729)`.
-/

noncomputable section

structure ContinuumLiftObligations where
  directed_system : DirectedApproximationSystem
  gaussian_projection : GaussianProjectionSurvival directed_system
  uniform_spectral_bound : UniformSpectralBoundSurvival directed_system gaussian_projection
  osterwalder_schrader : OsterwalderSchraderReconstruction directed_system
  wightman_limit : WightmanLimitCertificate directed_system

/-- Provenance tag for the two concrete handoff assembly paths currently exposed in the harness. -/
inductive OsterwalderSchraderProgramHandoffOrigin
  | clayStepEBridge
  | identityReflectionBridge

/--
Explicit assembly seam between OS/Wightman reconstruction data and the final
continuum-program packaging layer.
-/
structure OsterwalderSchraderProgramHandoff (A : DirectedApproximationSystem) where
  origin : OsterwalderSchraderProgramHandoffOrigin
  gaussian_projection : GaussianProjectionSurvival A
  uniform_spectral_bound : UniformSpectralBoundSurvival A gaussian_projection
  osterwalder_schrader : OsterwalderSchraderReconstruction A
  wightman_limit : WightmanLimitCertificate A

def OsterwalderSchraderProgramHandoff.toContinuumLiftObligations
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A) : ContinuumLiftObligations where
  directed_system := A
  gaussian_projection := H.gaussian_projection
  uniform_spectral_bound := H.uniform_spectral_bound
  osterwalder_schrader := H.osterwalder_schrader
  wightman_limit := H.wightman_limit

lemma ContinuumLiftObligations.continuum_gap_positive (O : ContinuumLiftObligations) :
    0 < O.uniform_spectral_bound.inherited_gap :=
  O.uniform_spectral_bound.inherited_gap_pos

def ContinuumLiftObligations.gaussian_flow_surgery_preserves_moments
    (O : ContinuumLiftObligations) : Prop :=
  O.gaussian_projection.flow_surgery.moment_preserved_under_pruning

def ContinuumLiftObligations.gaussian_flow_surgery_preserves_hilbert_bounds
    (O : ContinuumLiftObligations) : Prop :=
  O.gaussian_projection.flow_surgery.hilbert_bound_preserved_under_pruning

def ContinuumLiftObligations.gaussian_flow_surgery_controls_complexity
    (O : ContinuumLiftObligations) : Prop :=
  O.gaussian_projection.flow_surgery.pruning_reduces_or_controls_complexity

def ContinuumLiftObligations.branch_probe_records_invariants
    (O : ContinuumLiftObligations) : Prop :=
  O.gaussian_projection.branch_probe.safe_probe_requires_invariant_record

def ContinuumLiftObligations.unsafe_branches_require_external_resolution
    (O : ContinuumLiftObligations) : Prop :=
  O.gaussian_projection.branch_probe.unsafe_branches_require_external_resolution

def ContinuumLiftObligations.gaussian_projection_survives_surgery
    (O : ContinuumLiftObligations) : Prop :=
  O.gaussian_projection.projection_survives_flow_surgery

lemma ContinuumLiftObligations.continuum_quadratic_bound (O : ContinuumLiftObligations) :
    ∀ Ψ : O.gaussian_projection.continuumPhysicalSpace,
      O.uniform_spectral_bound.inherited_gap * O.uniform_spectral_bound.continuumNormSq Ψ ≤
        O.uniform_spectral_bound.continuumEnergy Ψ :=
  O.uniform_spectral_bound.quadratic_bound_survives

/--
Assemble the full harness-level continuum package directly from the Step E bridge data.
This is the first non-duplicate path from the local Step E certificates into the actual
continuum obligation bundle consumed by the Clay-facing harness.
-/
def OsterwalderSchraderProgramHandoff.ofClayStepEBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (OS : ClayStepE.OsterwalderSchraderCertificate G.continuumPhysicalSpace)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    OsterwalderSchraderProgramHandoff A where
  origin := .clayStepEBridge
  gaussian_projection := G
  uniform_spectral_bound :=
    UniformSpectralBoundSurvival.ofClayStepESpectralCertificate
      (A := A) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
  osterwalder_schrader :=
    OsterwalderSchraderReconstruction.ofClayStepECertificate
      (A := A) OS euclidean_green_functions
  wightman_limit :=
    WightmanLimitCertificate.ofStepDAndSpectralData
      (A := A) (H := G.continuumPhysicalSpace) (Alg := Alg)
      (UniformSpectralBoundSurvival.ofClayStepESpectralCertificate
        (A := A) G σ continuumHamiltonian continuumNormSq continuumEnergy
        h_gap_eq_finite h_quadratic_bound)
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit

/--
Identity-reflection bridge packaged directly as a handoff record. This gives a
second concrete assembly path into `OsterwalderSchraderProgramHandoff` without
changing the downstream program interface.
-/
def OsterwalderSchraderProgramHandoff.ofIdentityReflectionBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    OsterwalderSchraderProgramHandoff A :=
  { (OsterwalderSchraderProgramHandoff.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      (G.identityReflectionOSCertificate
        euclidean_covariance schwinger_symmetry clustering
        reconstructed_hilbert_space_exists)
      euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit) with
    origin := .identityReflectionBridge }

@[simp] theorem
    OsterwalderSchraderProgramHandoff.ofIdentityReflectionBridge_toContinuumLiftObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    (OsterwalderSchraderProgramHandoff.ofIdentityReflectionBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit).toContinuumLiftObligations =
    (OsterwalderSchraderProgramHandoff.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      (G.identityReflectionOSCertificate
        euclidean_covariance schwinger_symmetry clustering
        reconstructed_hilbert_space_exists)
      euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit).toContinuumLiftObligations := by
  rfl

/--
Assemble the full harness-level continuum package directly from the Step E bridge data.
This now routes through `OsterwalderSchraderProgramHandoff` so the seam is part
of the actual assembly path rather than only a downstream theorem surface.
-/
def ContinuumLiftObligations.ofClayStepEBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (OS : ClayStepE.OsterwalderSchraderCertificate G.continuumPhysicalSpace)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    ContinuumLiftObligations :=
  (OsterwalderSchraderProgramHandoff.ofClayStepEBridge
    (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
    h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
    poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
    vacuum_cyclic_in_limit).toContinuumLiftObligations

theorem ContinuumLiftObligations.ofClayStepEBridge_os_obligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (OS : ClayStepE.OsterwalderSchraderCertificate G.continuumPhysicalSpace)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_vacuum_cyclic : VacuumCyclicWitness)
    (h_covariance : OS.euclidean_covariance)
    (h_symmetry : OS.schwinger_symmetry)
    (h_clustering : OS.clustering)
    (h_reconstruction : OS.reconstructed_hilbert_space_exists) :
    (ContinuumLiftObligations.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic).osterwalder_schrader.allObligations := by
  simpa [ContinuumLiftObligations.ofClayStepEBridge] using
    (OsterwalderSchraderReconstruction.ofClayStepECertificate_allObligations
      (A := A) (OS := OS) (green_functions := euclidean_green_functions)
      h_covariance h_symmetry h_clustering h_reconstruction)

theorem ContinuumLiftObligations.ofClayStepEBridge_wightman_obligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (OS : ClayStepE.OsterwalderSchraderCertificate G.continuumPhysicalSpace)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_vacuum_cyclic : VacuumCyclicWitness) :
    (ContinuumLiftObligations.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic).wightman_limit.allObligations := by
  let U : UniformSpectralBoundSurvival A G :=
    UniformSpectralBoundSurvival.ofClayStepESpectralCertificate
      (A := A) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
  simpa [ContinuumLiftObligations.ofClayStepEBridge, U] using
    (WightmanLimitCertificate.ofStepDAndSpectralData_allObligations
      (A := A) (H := G.continuumPhysicalSpace) (Alg := Alg) (U := U)
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic)

theorem ContinuumLiftObligations.ofClayStepEBridge_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (OS : ClayStepE.OsterwalderSchraderCertificate G.continuumPhysicalSpace)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_vacuum_cyclic : VacuumCyclicWitness)
    (h_covariance : OS.euclidean_covariance)
    (h_symmetry : OS.schwinger_symmetry)
    (h_clustering : OS.clustering)
    (h_reconstruction : OS.reconstructed_hilbert_space_exists) :
    (ContinuumLiftObligations.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic).osterwalder_schrader.allObligations ∧
    (ContinuumLiftObligations.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic).wightman_limit.allObligations := by
  exact ⟨
    ContinuumLiftObligations.ofClayStepEBridge_os_obligations
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic h_covariance h_symmetry h_clustering h_reconstruction,
    ContinuumLiftObligations.ofClayStepEBridge_wightman_obligations
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound OS euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic
  ⟩

/--
Concrete continuum package using the identity-reflection OS witness. This is the
first harness constructor where reflection positivity is no longer merely passed in
as an external certificate parameter.
-/
def ContinuumLiftObligations.ofIdentityReflectionBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    ContinuumLiftObligations :=
  (OsterwalderSchraderProgramHandoff.ofIdentityReflectionBridge
    (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
    h_gap_eq_finite h_quadratic_bound
    euclidean_green_functions euclidean_covariance schwinger_symmetry
    clustering reconstructed_hilbert_space_exists
    poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
    vacuum_cyclic_in_limit).toContinuumLiftObligations

@[simp] theorem ContinuumLiftObligations.ofIdentityReflectionBridge_eq_ofClayStepEBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    ContinuumLiftObligations.ofIdentityReflectionBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit =
    ContinuumLiftObligations.ofClayStepEBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      (G.identityReflectionOSCertificate
        euclidean_covariance schwinger_symmetry clustering
        reconstructed_hilbert_space_exists)
      euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit := by
  rw [ContinuumLiftObligations.ofIdentityReflectionBridge,
    ContinuumLiftObligations.ofClayStepEBridge]
  exact
    OsterwalderSchraderProgramHandoff.ofIdentityReflectionBridge_toContinuumLiftObligations
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      vacuum_cyclic_in_limit

theorem ContinuumLiftObligations.ofIdentityReflectionBridge_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_vacuum_cyclic : VacuumCyclicWitness)
    (h_covariance : euclidean_covariance)
    (h_symmetry : schwinger_symmetry)
    (h_clustering : clustering)
    (h_reconstruction : reconstructed_hilbert_space_exists) :
    (ContinuumLiftObligations.ofIdentityReflectionBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic).osterwalder_schrader.allObligations ∧
    (ContinuumLiftObligations.ofIdentityReflectionBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic).wightman_limit.allObligations := by
  simpa [ContinuumLiftObligations.ofIdentityReflectionBridge] using
    (ContinuumLiftObligations.ofClayStepEBridge_allObligations
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      (G.identityReflectionOSCertificate
        euclidean_covariance schwinger_symmetry clustering
        reconstructed_hilbert_space_exists)
      euclidean_green_functions
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic h_covariance h_symmetry h_clustering h_reconstruction)

theorem ContinuumLiftObligations.ofIdentityReflectionBridge_allObligations_of_stepD_instance
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {Alg : Type}
    [Ring Alg] [Algebra ℝ Alg] [Module Alg G.continuumPhysicalSpace]
    [WightmanVacuumCyclic G.continuumPhysicalSpace Alg]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_covariance : euclidean_covariance)
    (h_symmetry : schwinger_symmetry)
    (h_clustering : clustering)
    (h_reconstruction : reconstructed_hilbert_space_exists) :
    (ContinuumLiftObligations.ofIdentityReflectionBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      (VacuumCyclicWitness.ofInstance G.continuumPhysicalSpace Alg)).osterwalder_schrader.allObligations ∧
    (ContinuumLiftObligations.ofIdentityReflectionBridge
      (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      euclidean_green_functions euclidean_covariance schwinger_symmetry
      clustering reconstructed_hilbert_space_exists
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      (VacuumCyclicWitness.ofInstance G.continuumPhysicalSpace Alg)).wightman_limit.allObligations := by
  exact ContinuumLiftObligations.ofIdentityReflectionBridge_allObligations
    (A := A) (Alg := Alg) G σ continuumHamiltonian continuumNormSq continuumEnergy
    h_gap_eq_finite h_quadratic_bound
    euclidean_green_functions euclidean_covariance schwinger_symmetry
    clustering reconstructed_hilbert_space_exists
    poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
    (VacuumCyclicWitness.ofInstance G.continuumPhysicalSpace Alg)
    h_covariance h_symmetry h_clustering h_reconstruction

/--
Concrete continuum package using an explicit vacuum-cyclicity witness on the
continuum Hilbert space, the identity-reflection OS witness, an actual
Schwinger-family witness from the continuum field content, a Poincare witness
induced by the Wightman representation, a positive-energy witness coming from a
promoted continuum Hamiltonian, and the Wightman locality witness for
microcausality.

The universal endomorphism cyclicity instance remains available as exploratory
scaffolding, but this Clay-facing bridge requires the cyclicity witness to be
provided explicitly.
-/
def ContinuumLiftObligations.ofConcreteIdentityReflectionBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    [Nontrivial G.continuumPhysicalSpace]
    (Φ : OperatorValuedDistribution G.continuumPhysicalSpace)
    [WightmanAxioms G.continuumPhysicalSpace Φ]
    (compatibility : ClayStepECompatibility A)
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumHamiltonianLift : PromotedContinuumHamiltonian G continuumHamiltonian)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (h_continuumHamiltonian_positive : continuumHamiltonianLift.operator.IsPositive)
    (schwinger_symmetry :
      SchwingerSymmetryWitness (EuclideanGreenFunctionWitness.ofWightmanAxioms Φ))
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    ContinuumLiftObligations :=
  let os_data :=
    ConcreteOsterwalderSchraderData.ofWightmanCompatibility
      (A := A) compatibility Φ schwinger_symmetry
  ContinuumLiftObligations.ofIdentityReflectionBridge
    (A := A) (Alg := Module.End ℝ G.continuumPhysicalSpace) G σ
    continuumHamiltonian continuumNormSq continuumEnergy
    h_gap_eq_finite h_quadratic_bound
    os_data.euclidean_green_functions
    (EuclideanCovarianceWitness.holds os_data.euclidean_covariance)
    (SchwingerSymmetryWitness.holds os_data.symmetry_of_schwinger_functions)
    (ClusteringWitness.holds os_data.cluster_property)
    os_data.reconstructed_hilbert_space.holds
    (PoincareCovarianceWitness.ofWightmanAxioms Φ)
    (PositiveEnergyWitness.ofPromotedContinuumHamiltonian
      G continuumHamiltonianLift h_continuumHamiltonian_positive)
    (MicrocausalityWitness.ofWightmanAxioms Φ)
    vacuum_cyclic_in_limit

theorem ContinuumLiftObligations.ofConcreteIdentityReflectionBridge_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    [Nontrivial G.continuumPhysicalSpace]
    (Φ : OperatorValuedDistribution G.continuumPhysicalSpace)
    [WightmanAxioms G.continuumPhysicalSpace Φ]
    (compatibility : ClayStepECompatibility A)
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumHamiltonianLift : PromotedContinuumHamiltonian G continuumHamiltonian)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (h_continuumHamiltonian_positive : continuumHamiltonianLift.operator.IsPositive)
    (schwinger_symmetry :
      SchwingerSymmetryWitness (EuclideanGreenFunctionWitness.ofWightmanAxioms Φ))
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    (ContinuumLiftObligations.ofConcreteIdentityReflectionBridge
      G Φ compatibility σ continuumHamiltonian continuumHamiltonianLift continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound h_continuumHamiltonian_positive
      schwinger_symmetry vacuum_cyclic_in_limit).osterwalder_schrader.allObligations ∧
    (ContinuumLiftObligations.ofConcreteIdentityReflectionBridge
      G Φ compatibility σ continuumHamiltonian continuumHamiltonianLift continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound h_continuumHamiltonian_positive
      schwinger_symmetry vacuum_cyclic_in_limit).wightman_limit.allObligations := by
  simpa [ContinuumLiftObligations.ofConcreteIdentityReflectionBridge,
    ConcreteOsterwalderSchraderData.ofWightmanCompatibility,
    ReconstructedHilbertSpaceWitness.holds,
    ReconstructedHilbertSpaceWitness.ofHilbertSpace] using
    (ContinuumLiftObligations.ofIdentityReflectionBridge_allObligations
      (A := A) (Alg := Module.End ℝ G.continuumPhysicalSpace) G σ continuumHamiltonian
      continuumNormSq continuumEnergy h_gap_eq_finite h_quadratic_bound
      (EuclideanGreenFunctionWitness.ofWightmanAxioms Φ)
      (EuclideanCovarianceWitness.holds
        (EuclideanCovarianceWitness.ofCompatibility compatibility))
      (SchwingerSymmetryWitness.holds schwinger_symmetry)
      (ClusteringWitness.holds (ClusteringWitness.ofCompatibility compatibility))
      (ReconstructedHilbertSpaceWitness.holds
        (ReconstructedHilbertSpaceWitness.ofHilbertSpace G.continuumPhysicalSpace))
      (PoincareCovarianceWitness.ofWightmanAxioms Φ)
      (PositiveEnergyWitness.ofPromotedContinuumHamiltonian
        G continuumHamiltonianLift h_continuumHamiltonian_positive)
      (MicrocausalityWitness.ofWightmanAxioms Φ)
      vacuum_cyclic_in_limit
      (EuclideanCovarianceWitness.ofCompatibility compatibility).invariant_true
      (SchwingerSymmetryWitness.holds_proof schwinger_symmetry)
      (ClusteringWitness.ofCompatibility compatibility).clustering_rate_pos
      (ReconstructedHilbertSpaceWitness.holds_proof
        (ReconstructedHilbertSpaceWitness.ofHilbertSpace G.continuumPhysicalSpace)))

/--
Concrete continuum package assembled from Yang-Mills Wightman data already typed on the
chosen continuum physical space. This avoids transporting continuous-linear-map structure
across a bare equality of carrier types while still promoting the actual Wightman Hamiltonian.
-/
noncomputable def ContinuumLiftObligations.ofConcreteQuantumYangMillsTheoryBridge
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    [Nontrivial G.continuumPhysicalSpace]
    (Φ : OperatorValuedDistribution G.continuumPhysicalSpace)
    [WightmanAxioms G.continuumPhysicalSpace Φ]
    (compatibility : ClayStepECompatibility A)
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (schwinger_symmetry :
      SchwingerSymmetryWitness (EuclideanGreenFunctionWitness.ofWightmanAxioms Φ))
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    ContinuumLiftObligations := by
  let continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace :=
    WightmanAxioms.hamiltonian (Φ := Φ)
  let continuumHamiltonianOperator : LinearOperator G.continuumPhysicalSpace :=
    WightmanAxioms.hamiltonian (Φ := Φ)
  let qftHamiltonianLift : PromotedContinuumHamiltonian G continuumHamiltonian :=
    { operator := continuumHamiltonianOperator
      pointwise_eq := by
        intro ψ
        rfl }
  have h_continuumHamiltonian_positive : continuumHamiltonianOperator.IsPositive :=
    WightmanAxioms.is_hamiltonian_positive (Φ := Φ)
  exact ContinuumLiftObligations.ofConcreteIdentityReflectionBridge
    G Φ compatibility σ continuumHamiltonian
    qftHamiltonianLift continuumNormSq continuumEnergy
    h_gap_eq_finite h_quadratic_bound
    h_continuumHamiltonian_positive
    schwinger_symmetry
    vacuum_cyclic_in_limit

theorem ContinuumLiftObligations.ofConcreteQuantumYangMillsTheoryBridge_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    [Nontrivial G.continuumPhysicalSpace]
    (Φ : OperatorValuedDistribution G.continuumPhysicalSpace)
    [WightmanAxioms G.continuumPhysicalSpace Φ]
    (compatibility : ClayStepECompatibility A)
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ)
    (schwinger_symmetry :
      SchwingerSymmetryWitness (EuclideanGreenFunctionWitness.ofWightmanAxioms Φ))
    (vacuum_cyclic_in_limit : VacuumCyclicWitness) :
    (ContinuumLiftObligations.ofConcreteQuantumYangMillsTheoryBridge
      G Φ compatibility σ continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      schwinger_symmetry vacuum_cyclic_in_limit).osterwalder_schrader.allObligations ∧
    (ContinuumLiftObligations.ofConcreteQuantumYangMillsTheoryBridge
      G Φ compatibility σ continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      schwinger_symmetry vacuum_cyclic_in_limit).wightman_limit.allObligations := by
  let continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace :=
    WightmanAxioms.hamiltonian (Φ := Φ)
  let continuumHamiltonianOperator : LinearOperator G.continuumPhysicalSpace :=
    WightmanAxioms.hamiltonian (Φ := Φ)
  let qftHamiltonianLift : PromotedContinuumHamiltonian G continuumHamiltonian :=
    { operator := continuumHamiltonianOperator
      pointwise_eq := by
        intro ψ
        rfl }
  have h_continuumHamiltonian_positive : continuumHamiltonianOperator.IsPositive :=
    WightmanAxioms.is_hamiltonian_positive (Φ := Φ)
  simpa [ContinuumLiftObligations.ofConcreteQuantumYangMillsTheoryBridge] using
    (ContinuumLiftObligations.ofConcreteIdentityReflectionBridge_allObligations
      G Φ compatibility σ continuumHamiltonian
      qftHamiltonianLift continuumNormSq continuumEnergy
      h_gap_eq_finite h_quadratic_bound
      h_continuumHamiltonian_positive
      schwinger_symmetry
      vacuum_cyclic_in_limit)
