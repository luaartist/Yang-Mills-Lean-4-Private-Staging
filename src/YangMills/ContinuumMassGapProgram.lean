import QuantumInfinityHarness
import MillenniumCore
import ProjectedGapCertificates

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

/-!
# Continuum Mass-Gap Program

Final Clay-facing packaging for the continuum program extracted from
`QuantumInfinityHarness.lean`.
-/

/--
Clay-facing continuum mass-gap package. This is deliberately constructed from
certificates, not from the partial evidence ledger: it represents what remains to
be supplied by the actual continuum proof.
-/
structure ClayLevelContinuumMassGap where
  continuumPhysicalSpace : Type
  gap : ℝ
  gap_pos : 0 < gap
  gap_eq_finite_gap : gap = finiteProjectedGapCertificate.gap
  normSq : continuumPhysicalSpace → ℝ
  energy : continuumPhysicalSpace → ℝ
  quadratic_bound : ∀ Ψ : continuumPhysicalSpace, gap * normSq Ψ ≤ energy Ψ
  os_obligations : Prop
  wightman_obligations : Prop

/-- A completed lift-obligation bundle assembles the Clay-facing mass-gap package. -/
def ContinuumLiftObligations.toClayLevelContinuumMassGap
    (O : ContinuumLiftObligations) : ClayLevelContinuumMassGap where
  continuumPhysicalSpace := O.gaussian_projection.continuumPhysicalSpace
  gap := O.uniform_spectral_bound.inherited_gap
  gap_pos := O.uniform_spectral_bound.inherited_gap_pos
  gap_eq_finite_gap := O.uniform_spectral_bound.inherited_gap_eq_finite_gap
  normSq := O.uniform_spectral_bound.continuumNormSq
  energy := O.uniform_spectral_bound.continuumEnergy
  quadratic_bound := O.uniform_spectral_bound.quadratic_bound_survives
  os_obligations := O.osterwalder_schrader.allObligations
  wightman_obligations := O.wightman_limit.allObligations

theorem ContinuumLiftObligations.yields_clay_level_mass_gap_package
    (O : ContinuumLiftObligations) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = O.uniform_spectral_bound.inherited_gap ∧
        C.gap = finiteProjectedGapCertificate.gap := by
  refine ⟨O.toClayLevelContinuumMassGap, rfl, ?_⟩
  exact O.uniform_spectral_bound.inherited_gap_eq_finite_gap

/--
Canonical Clay-level mass-gap package coming from the infinite continuum scaffold.
This is the first place where the inserted infinity reaches the Clay-facing surface.
-/
noncomputable def natInfiniteClayLevelContinuumMassGap : ClayLevelContinuumMassGap :=
  natInfiniteContinuumLiftObligations.toClayLevelContinuumMassGap

theorem natInfiniteClayLevelContinuumMassGap_continuumPhysicalSpace_infinite :
    Infinite natInfiniteClayLevelContinuumMassGap.continuumPhysicalSpace := by
  dsimp [natInfiniteClayLevelContinuumMassGap,
    ContinuumLiftObligations.toClayLevelContinuumMassGap]
  exact natInfiniteContinuumLiftObligations_continuumPhysicalSpace_infinite

/--
Explicit boundary record between OS reconstruction and the final continuum
program layer. This isolates the exact data that must cross from reconstruction
into program packaging.
-/
def ContinuumLiftObligations.toOsterwalderSchraderProgramHandoff
    (O : ContinuumLiftObligations) :
    OsterwalderSchraderProgramHandoff O.directed_system where
  origin := .clayStepEBridge
  gaussian_projection := O.gaussian_projection
  uniform_spectral_bound := O.uniform_spectral_bound
  osterwalder_schrader := O.osterwalder_schrader
  wightman_limit := O.wightman_limit

@[simp] theorem ContinuumLiftObligations.toOsterwalderSchraderProgramHandoff_round_trip
    (O : ContinuumLiftObligations) :
    O.toOsterwalderSchraderProgramHandoff.toContinuumLiftObligations = O := by
  cases O
  rfl

/--
The next theorem shape: a continuum proof is a finite projected certificate plus the
continuum lift obligations. This statement does not claim the obligations are solved;
it names precisely what must be supplied by the Gaussian-smearing control data,
supplementary formal checks, symbolic algebra, and finite constant extraction.
-/
structure ContinuumMassGapProgram where
  finite_certificate : FiniteProjectedGapCertificate
  lift_obligations : ContinuumLiftObligations

/-- The accepted computed-basis gap is dominated by any inherited continuum gap. -/
theorem UniformSpectralBoundSurvival.computedBasisGapWitness_le_inherited_gap
    {A : DirectedApproximationSystem} {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G) :
    computedBasisGapWitness ≤ U.inherited_gap := by
  rw [U.inherited_gap_eq_finite_gap]
  exact computedBasisGapWitness_le_finiteProjectedGap

/-- The accepted computed-basis gap is positive on every continuum program surface. -/
theorem ContinuumMassGapProgram.accepted_computedBasisGapWitness_pos
    (_P : ContinuumMassGapProgram) : 0 < computedBasisGapWitness :=
  _root_.computedBasisGapWitness_pos

/-- The accepted computed-basis gap is below the inherited gap of any continuum program. -/
theorem ContinuumMassGapProgram.computedBasisGapWitness_le_inherited_gap
    (P : ContinuumMassGapProgram) :
    computedBasisGapWitness ≤ P.lift_obligations.uniform_spectral_bound.inherited_gap :=
  P.lift_obligations.uniform_spectral_bound.computedBasisGapWitness_le_inherited_gap

/-- The accepted computed-basis gap is below the gap of any Clay-level continuum package. -/
theorem ClayLevelContinuumMassGap.computedBasisGapWitness_le_gap
    (C : ClayLevelContinuumMassGap) : computedBasisGapWitness ≤ C.gap := by
  rw [C.gap_eq_finite_gap]
  exact computedBasisGapWitness_le_finiteProjectedGap

def OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A) : ContinuumMassGapProgram where
  finite_certificate := finiteProjectedGapCertificate
  lift_obligations := H.toContinuumLiftObligations

def ContinuumLiftObligations.toContinuumMassGapProgram
    (O : ContinuumLiftObligations) : ContinuumMassGapProgram :=
  O.toOsterwalderSchraderProgramHandoff.toContinuumMassGapProgram

/-- Canonical continuum program built from the infinite continuum scaffold. -/
noncomputable def natInfiniteContinuumMassGapProgram : ContinuumMassGapProgram where
  finite_certificate := finiteProjectedGapCertificate
  lift_obligations := natInfiniteContinuumLiftObligations

theorem natInfiniteContinuumMassGapProgram_continuumPhysicalSpace_infinite :
    Infinite natInfiniteContinuumMassGapProgram.lift_obligations.gaussian_projection.continuumPhysicalSpace := by
  dsimp [natInfiniteContinuumMassGapProgram]
  exact natInfiniteContinuumLiftObligations_continuumPhysicalSpace_infinite

theorem ContinuumLiftObligations.yields_continuum_mass_gap_program
    (O : ContinuumLiftObligations) :
    ∃ P : ContinuumMassGapProgram,
      P.finite_certificate = finiteProjectedGapCertificate ∧
        P.lift_obligations = O := by
  refine ⟨O.toContinuumMassGapProgram, rfl, ?_⟩
  rw [ContinuumLiftObligations.toContinuumMassGapProgram,
    OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram]
  exact O.toOsterwalderSchraderProgramHandoff_round_trip

theorem OsterwalderSchraderProgramHandoff.discharged_obligations_yield_program
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A)
    (h_os : H.osterwalder_schrader.allObligations)
    (h_w : H.wightman_limit.allObligations) :
    ∃ P : ContinuumMassGapProgram,
      P.finite_certificate = finiteProjectedGapCertificate ∧
        P.lift_obligations = H.toContinuumLiftObligations ∧
        P.lift_obligations.osterwalder_schrader.allObligations ∧
        P.lift_obligations.wightman_limit.allObligations := by
  refine ⟨H.toContinuumMassGapProgram, rfl, rfl, ?_, ?_⟩
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations] using h_os
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations] using h_w

theorem OsterwalderSchraderProgramHandoff.discharged_obligations_yield_clay_level_mass_gap_package
    {A : DirectedApproximationSystem}
    (H : OsterwalderSchraderProgramHandoff A)
    (h_os : H.osterwalder_schrader.allObligations)
    (h_w : H.wightman_limit.allObligations) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = H.uniform_spectral_bound.inherited_gap ∧
        C.gap = finiteProjectedGapCertificate.gap ∧
        C.os_obligations ∧
        C.wightman_obligations := by
  refine ⟨H.toContinuumLiftObligations.toClayLevelContinuumMassGap, rfl, ?_, ?_, ?_⟩
  · exact H.uniform_spectral_bound.inherited_gap_eq_finite_gap
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumLiftObligations,
      ContinuumLiftObligations.toClayLevelContinuumMassGap] using h_os
  · simpa [OsterwalderSchraderProgramHandoff.toContinuumLiftObligations,
      ContinuumLiftObligations.toClayLevelContinuumMassGap] using h_w

/-! ## Continuum/QFT endpoint interface -/

/--
Alignment data needed to read the continuum quadratic form as the Hamiltonian
quadratic form of a concrete quantum Yang-Mills theory on vacuum-orthogonal states.
-/
structure ContinuumQFTQuadraticAlignment
    (G : Type) [CompactGaugeGroup G]
    (O : ContinuumLiftObligations)
    (qft : QuantumYangMillsTheory G) where
  stateMap : O.gaussian_projection.continuumPhysicalSpace → qft.hilbertSpace
  vacuum_orthogonal_lift : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 → ∃ Ψ, stateMap Ψ = ψ
  normSq_matches : ∀ Ψ,
    O.uniform_spectral_bound.continuumNormSq Ψ =
      inner ℝ (stateMap Ψ) (stateMap Ψ)
  energy_matches : ∀ Ψ,
    O.uniform_spectral_bound.continuumEnergy Ψ =
      inner ℝ (qft.wightman.hamiltonian (stateMap Ψ)) (stateMap Ψ)

/-- The transported continuum quadratic bound gives the Lean-level quadratic mass gap. -/
theorem ContinuumQFTQuadraticAlignment.to_hasMassGap
    {G : Type} [CompactGaugeGroup G]
    {O : ContinuumLiftObligations}
    {qft : QuantumYangMillsTheory G}
    (A : ContinuumQFTQuadraticAlignment G O qft) :
    HasMassGap G qft O.uniform_spectral_bound.inherited_gap := by
  constructor
  · exact O.uniform_spectral_bound.inherited_gap_pos
  · intro ψ hψ
    obtain ⟨Ψ, rfl⟩ := A.vacuum_orthogonal_lift ψ hψ
    rw [← A.normSq_matches Ψ, ← A.energy_matches Ψ]
    exact O.uniform_spectral_bound.quadratic_bound_survives Ψ

/--
The transported continuum quadratic bound also gives a mass gap at the accepted
computed-basis value, since that value is dominated by the inherited finite gap.
-/
theorem ContinuumQFTQuadraticAlignment.to_hasMassGap_computedBasisGapWitness
    {G : Type} [CompactGaugeGroup G]
    {O : ContinuumLiftObligations}
    {qft : QuantumYangMillsTheory G}
    (A : ContinuumQFTQuadraticAlignment G O qft) :
    HasMassGap G qft computedBasisGapWitness := by
  constructor
  · exact _root_.computedBasisGapWitness_pos
  · intro ψ hψ
    obtain ⟨Ψ, rfl⟩ := A.vacuum_orthogonal_lift ψ hψ
    rw [← A.normSq_matches Ψ, ← A.energy_matches Ψ]
    have hnorm : 0 ≤ O.uniform_spectral_bound.continuumNormSq Ψ := by
      rw [A.normSq_matches Ψ]
      exact real_inner_self_nonneg
    have hscaled :
        computedBasisGapWitness * O.uniform_spectral_bound.continuumNormSq Ψ ≤
          O.uniform_spectral_bound.inherited_gap *
            O.uniform_spectral_bound.continuumNormSq Ψ :=
      mul_le_mul_of_nonneg_right
        O.uniform_spectral_bound.computedBasisGapWitness_le_inherited_gap hnorm
    exact le_trans hscaled (O.uniform_spectral_bound.quadratic_bound_survives Ψ)

/--
The analytic upgrade from the transported quadratic gap to Mathlib's spectral
disjointness statement for the concrete Hamiltonian.
-/
structure ContinuumQFTSpectralUpgrade
    (G : Type) [CompactGaugeGroup G]
    (O : ContinuumLiftObligations)
    (qft : QuantumYangMillsTheory G) where
  alignment : ContinuumQFTQuadraticAlignment G O qft
  spectral_upgrade :
    HasMassGap G qft O.uniform_spectral_bound.inherited_gap →
      HasMassGapSpectrum G qft O.uniform_spectral_bound.inherited_gap

/-- Apply the analytic upgrade to the transported continuum quadratic gap. -/
theorem ContinuumQFTSpectralUpgrade.to_hasMassGapSpectrum
    {G : Type} [CompactGaugeGroup G]
    {O : ContinuumLiftObligations}
    {qft : QuantumYangMillsTheory G}
    (U : ContinuumQFTSpectralUpgrade G O qft) :
    HasMassGapSpectrum G qft O.uniform_spectral_bound.inherited_gap := by
  exact U.spectral_upgrade U.alignment.to_hasMassGap

/-- Build the quadratic-to-spectral upgrade from an explicit Hamiltonian exclusion certificate. -/
def ContinuumQFTSpectralUpgrade.ofSpectralExclusion
    {G : Type} [CompactGaugeGroup G]
    {O : ContinuumLiftObligations}
    {qft : QuantumYangMillsTheory G}
    (alignment : ContinuumQFTQuadraticAlignment G O qft)
    (spectralExclusion : HamiltonianSpectralExclusionCertificate G qft
      O.uniform_spectral_bound.inherited_gap) :
    ContinuumQFTSpectralUpgrade G O qft where
  alignment := alignment
  spectral_upgrade := fun _ => spectralExclusion.to_hasMassGapSpectrum

/--
Continuum/QFT feed into the endpoint: a continuum program plus a concrete QFT whose
spectral gap is the inherited continuum gap.
-/
structure ContinuumQFTEndpointFeed (G : Type) [CompactGaugeGroup G] where
  program : ContinuumMassGapProgram
  qft : QuantumYangMillsTheory G
  os_obligations : program.lift_obligations.osterwalder_schrader.allObligations
  wightman_obligations : program.lift_obligations.wightman_limit.allObligations
  existence : ClayExistence qft
  spectralGap :
    HasMassGapSpectrum G qft program.lift_obligations.uniform_spectral_bound.inherited_gap
  finiteMass : FiniteMassSpectrum G qft

/-- The endpoint-feed gap is exactly the checked finite projected gap. -/
theorem ContinuumQFTEndpointFeed.gap_eq_finiteProjectedGap
    {G : Type} [CompactGaugeGroup G]
    (F : ContinuumQFTEndpointFeed G) :
    F.program.lift_obligations.uniform_spectral_bound.inherited_gap =
      finiteProjectedGapCertificate.gap :=
  F.program.lift_obligations.uniform_spectral_bound.inherited_gap_eq_finite_gap

/-- The continuum side of the endpoint feed has discharged reconstruction obligations. -/
theorem ContinuumQFTEndpointFeed.bridge_obligations_hold
    {G : Type} [CompactGaugeGroup G]
    (F : ContinuumQFTEndpointFeed G) :
    F.program.lift_obligations.osterwalder_schrader.allObligations ∧
      F.program.lift_obligations.wightman_limit.allObligations := by
  exact ⟨F.os_obligations, F.wightman_obligations⟩

/-- A completed continuum/QFT feed closes the compact-gauge-group core endpoint. -/
theorem ContinuumQFTEndpointFeed.proves_core_endpoint
    {G : Type} [CompactGaugeGroup G]
    (F : ContinuumQFTEndpointFeed G) :
    CoreYangMillsExistenceAndMassGap G := by
  exact core_yangMillsExistenceAndMassGap_of_witness
    F.existence F.spectralGap F.finiteMass

/-- A completed continuum/QFT feed closes the simple-gauge-group Millennium endpoint. -/
theorem ContinuumQFTEndpointFeed.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (F : ContinuumQFTEndpointFeed G) :
    YangMillsExistenceAndMassGap G := by
  exact yangMillsExistenceAndMassGap_of_witness
    F.existence F.spectralGap F.finiteMass

/-!
## Backward endpoint chain

The proof-search direction from here is backward from the Millennium endpoint:
first name the exact endpoint premises, then discharge each premise from the
continuum/QFT bridge and its Wightman/Osterwalder obligations.
-/

/--
The endpoint premises in the order used when working backward from
`YangMillsExistenceAndMassGap`: choose the continuum program and QFT, discharge
OS/Wightman bridge obligations, then provide existence, spectral gap, and finite
mass-spectrum witnesses.
-/
structure BackwardEndpointObligations (G : Type) [CompactGaugeGroup G] where
  program : ContinuumMassGapProgram
  qft : QuantumYangMillsTheory G
  os_obligations : program.lift_obligations.osterwalder_schrader.allObligations
  wightman_obligations : program.lift_obligations.wightman_limit.allObligations
  existence : ClayExistence qft
  spectralGap :
    HasMassGapSpectrum G qft program.lift_obligations.uniform_spectral_bound.inherited_gap
  finiteMass : FiniteMassSpectrum G qft

/-- Convert the backward endpoint checklist into the existing forward endpoint feed. -/
def BackwardEndpointObligations.toEndpointFeed
    {G : Type} [CompactGaugeGroup G]
    (B : BackwardEndpointObligations G) : ContinuumQFTEndpointFeed G where
  program := B.program
  qft := B.qft
  os_obligations := B.os_obligations
  wightman_obligations := B.wightman_obligations
  existence := B.existence
  spectralGap := B.spectralGap
  finiteMass := B.finiteMass

/-- The backward checklist closes the compact-gauge-group core endpoint. -/
theorem BackwardEndpointObligations.proves_core_endpoint
    {G : Type} [CompactGaugeGroup G]
    (B : BackwardEndpointObligations G) :
    CoreYangMillsExistenceAndMassGap G := by
  exact B.toEndpointFeed.proves_core_endpoint

/-- The backward checklist closes the simple-gauge-group Millennium endpoint. -/
theorem BackwardEndpointObligations.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (B : BackwardEndpointObligations G) :
    YangMillsExistenceAndMassGap G := by
  exact B.toEndpointFeed.proves_target

/-!
## Backward proof vessel

The backward chain has three independent seams that each support the reverse
direction of the proof. Naming them as separate structures lets the strategy
"pop up" at the layer it is needed and lets each seam be discharged in
isolation, then combined at the final vessel without any forward scaffolding.

Seams (in reverse-proof order from the endpoint):

* `BackwardReconstructionSeam` — packages a `ContinuumLiftObligations` together
  with its discharged OS and Wightman obligations.
* `BackwardSpectralSeam` — packages the analytic upgrade from the continuum
  quadratic gap to a `HasMassGapSpectrum` statement on the chosen QFT.
* `BackwardExistenceSeam` — packages the Clay existence record and the finite
  mass-spectrum witness on the chosen QFT.

These three plug into `BackwardProofVessel`, which collapses to a
`BackwardEndpointObligations` and therefore to the Millennium target via the
existing forward feed. The vessel is the "larger chunk at the proof vessel":
it materialises the reverse skeleton at three layers at once instead of
threading one premise at a time.
-/

/-- Reconstruction seam: a continuum lift bundle with discharged OS and Wightman obligations. -/
structure BackwardReconstructionSeam where
  lift : ContinuumLiftObligations
  os_discharged : lift.osterwalder_schrader.allObligations
  w_discharged : lift.wightman_limit.allObligations

/-- Repackage the reconstruction seam through the existing OS/program handoff. -/
def BackwardReconstructionSeam.toOsterwalderSchraderProgramHandoff
    (R : BackwardReconstructionSeam) :
    OsterwalderSchraderProgramHandoff R.lift.directed_system :=
  R.lift.toOsterwalderSchraderProgramHandoff

/-- The reconstruction seam yields a continuum mass-gap program with discharged obligations. -/
theorem BackwardReconstructionSeam.yields_program
    (R : BackwardReconstructionSeam) :
    ∃ P : ContinuumMassGapProgram,
      P.lift_obligations = R.lift ∧
        P.lift_obligations.osterwalder_schrader.allObligations ∧
        P.lift_obligations.wightman_limit.allObligations := by
  refine ⟨R.lift.toContinuumMassGapProgram, ?_, ?_, ?_⟩
  · simp [ContinuumLiftObligations.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram]
  · simpa [ContinuumLiftObligations.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations]
      using R.os_discharged
  · simpa [ContinuumLiftObligations.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations]
      using R.w_discharged

/--
Canonical backward reconstruction seam coming from the infinite continuum
scaffold. Infinity now reaches the first seam of the backward proof vessel.
-/
noncomputable def natInfiniteBackwardReconstructionSeam : BackwardReconstructionSeam where
  lift := natInfiniteContinuumLiftObligations
  os_discharged := natInfiniteOsterwalderSchraderReconstruction_allObligations
  w_discharged := natInfiniteWightmanLimitCertificate_allObligations

theorem natInfiniteBackwardReconstructionSeam_continuumPhysicalSpace_infinite :
    Infinite natInfiniteBackwardReconstructionSeam.lift.gaussian_projection.continuumPhysicalSpace := by
  dsimp [natInfiniteBackwardReconstructionSeam]
  exact natInfiniteContinuumLiftObligations_continuumPhysicalSpace_infinite

/--
Spectral seam: an analytic upgrade carrying the continuum quadratic gap on
`R.lift` into a `HasMassGapSpectrum` statement on the chosen QFT.
-/
structure BackwardSpectralSeam (G : Type) [CompactGaugeGroup G]
    (R : BackwardReconstructionSeam) where
  qft : QuantumYangMillsTheory G
  upgrade : ContinuumQFTSpectralUpgrade G R.lift qft

/-- The spectral seam discharges the `HasMassGapSpectrum` premise of the endpoint. -/
theorem BackwardSpectralSeam.gives_spectrum
    {G : Type} [CompactGaugeGroup G]
    {R : BackwardReconstructionSeam}
    (S : BackwardSpectralSeam G R) :
    HasMassGapSpectrum G S.qft R.lift.uniform_spectral_bound.inherited_gap :=
  S.upgrade.to_hasMassGapSpectrum

/--
Existence seam: the Clay existence record and the finite mass-spectrum witness
on the QFT chosen by the spectral seam.
-/
structure BackwardExistenceSeam (G : Type) [CompactGaugeGroup G]
    {R : BackwardReconstructionSeam} (S : BackwardSpectralSeam G R) where
  existence : ClayExistence S.qft
  finiteMass : FiniteMassSpectrum G S.qft

/--
Backward proof vessel: the three reverse seams glued at the points where each
backward direction enters the endpoint. This is the vessel-level reverse
skeleton; it collapses to the existing `BackwardEndpointObligations`.
-/
structure BackwardProofVessel (G : Type) [CompactGaugeGroup G] where
  reconstruction : BackwardReconstructionSeam
  spectral : BackwardSpectralSeam G reconstruction
  existence : BackwardExistenceSeam G spectral

/-- Collapse the vessel to the existing backward endpoint checklist. -/
def BackwardProofVessel.toBackwardEndpointObligations
    {G : Type} [CompactGaugeGroup G]
    (V : BackwardProofVessel G) : BackwardEndpointObligations G where
  program := V.reconstruction.lift.toContinuumMassGapProgram
  qft := V.spectral.qft
  os_obligations := by
    simpa [ContinuumLiftObligations.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations]
      using V.reconstruction.os_discharged
  wightman_obligations := by
    simpa [ContinuumLiftObligations.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations]
      using V.reconstruction.w_discharged
  existence := V.existence.existence
  spectralGap := by
    simpa [ContinuumLiftObligations.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumMassGapProgram,
      OsterwalderSchraderProgramHandoff.toContinuumLiftObligations]
      using V.spectral.gives_spectrum
  finiteMass := V.existence.finiteMass

/-- The vessel proves the compact-gauge-group core endpoint. -/
theorem BackwardProofVessel.proves_core_endpoint
    {G : Type} [CompactGaugeGroup G]
    (V : BackwardProofVessel G) :
    CoreYangMillsExistenceAndMassGap G :=
  V.toBackwardEndpointObligations.proves_core_endpoint

/-- The vessel proves the simple-gauge-group Millennium endpoint. -/
theorem BackwardProofVessel.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (V : BackwardProofVessel G) :
    YangMillsExistenceAndMassGap G :=
  V.toBackwardEndpointObligations.proves_target

/-- The vessel routes through the same endpoint feed as the forward bridge. -/
def BackwardProofVessel.toEndpointFeed
    {G : Type} [CompactGaugeGroup G]
    (V : BackwardProofVessel G) : ContinuumQFTEndpointFeed G :=
  V.toBackwardEndpointObligations.toEndpointFeed

/--
Reverse-entry constructor: build the vessel directly from a discharged lift
bundle, a spectral upgrade, and the existence/finite-mass witnesses. This is
the most common reverse-direction entry point — every premise is named.
-/
def BackwardProofVessel.ofDischargedSeams
    {G : Type} [CompactGaugeGroup G]
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    (upgrade : ContinuumQFTSpectralUpgrade G lift qft)
    (existence : ClayExistence qft)
    (finiteMass : FiniteMassSpectrum G qft) :
    BackwardProofVessel G :=
  let R : BackwardReconstructionSeam :=
    { lift := lift
      os_discharged := h_os
      w_discharged := h_w }
  let S : BackwardSpectralSeam G R :=
    { qft := qft
      upgrade := upgrade }
  let E : BackwardExistenceSeam G S :=
    { existence := existence
      finiteMass := finiteMass }
  { reconstruction := R
    spectral := S
    existence := E }

/-- The reverse-entry constructor proves the Millennium endpoint directly. -/
theorem BackwardProofVessel.ofDischargedSeams_proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    (upgrade : ContinuumQFTSpectralUpgrade G lift qft)
    (existence : ClayExistence qft)
    (finiteMass : FiniteMassSpectrum G qft) :
    YangMillsExistenceAndMassGap G :=
  (BackwardProofVessel.ofDischargedSeams lift h_os h_w qft upgrade existence finiteMass).proves_target

/-!
## Clay-axis reverse atoms

The next layer attacks each Clay-statement Prop directly so that the reverse
direction reaches into Clay-level surface area. Each atom is a small structure
with a constructor that produces the Clay Prop, plus a wrapper into the
existing seams. None of these change the forward theorem surface — they each
provide a strictly new reverse-entry that compiles into a forward Lean term.
-/

/--
Reverse-entry from the spectrum side: a `HamiltonianSpectralExclusionCertificate`
together with a `ContinuumQFTQuadraticAlignment`. This is the strongest
analytic seam — it lets the spectral premise of the endpoint be discharged by
a direct Mathlib-spectrum statement instead of going through the quadratic
intermediate, while still routing through the existing upgrade layer.
-/
def BackwardSpectralSeam.ofSpectralExclusion
    {G : Type} [CompactGaugeGroup G]
    {R : BackwardReconstructionSeam}
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G R.lift qft)
    (exclusion : HamiltonianSpectralExclusionCertificate G qft
      R.lift.uniform_spectral_bound.inherited_gap) :
    BackwardSpectralSeam G R where
  qft := qft
  upgrade := ContinuumQFTSpectralUpgrade.ofSpectralExclusion alignment exclusion

/--
Clay-existence atom: nontriviality of the QFT Hilbert space packaged with the
Clay Prop name. Two distinct states is the minimal data.
-/
structure BackwardClayExistenceAtom (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) where
  nontrivial : Nontrivial qft.hilbertSpace

/-- The atom discharges the Clay-existence Prop. -/
theorem BackwardClayExistenceAtom.toClayExistence
    {G : Type} [CompactGaugeGroup G]
    {qft : QuantumYangMillsTheory G}
    (A : BackwardClayExistenceAtom G qft) : ClayExistence qft :=
  A.nontrivial

/--
Build the existence atom from any explicit witness of two distinct Hilbert-space states.
-/
def BackwardClayExistenceAtom.ofDistinctStates
    {G : Type} [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G)
    (ψ₁ ψ₂ : qft.hilbertSpace)
    (h_ne : ψ₁ ≠ ψ₂) :
    BackwardClayExistenceAtom G qft where
  nontrivial := ⟨ψ₁, ψ₂, h_ne⟩

/--
Finite-mass atom: an explicit upper bound on every Mathlib-spectrum mass gap.
This is the literal Clay finiteness statement, exposed as a constructor.
-/
structure BackwardFiniteMassAtom (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) where
  bound : ℝ
  bound_pos : 0 < bound
  bound_dominates : ∀ Δ : ℝ, HasMassGapSpectrum G qft Δ → Δ ≤ bound

/-- The atom discharges the Clay finite-mass-spectrum Prop. -/
theorem BackwardFiniteMassAtom.toFiniteMassSpectrum
    {G : Type} [CompactGaugeGroup G]
    {qft : QuantumYangMillsTheory G}
    (A : BackwardFiniteMassAtom G qft) : FiniteMassSpectrum G qft :=
  ⟨A.bound, A.bound_pos, A.bound_dominates⟩

/--
Build the existence seam directly from the two Clay atoms; no QFT-side
existence proof needs to be threaded by hand.
-/
def BackwardExistenceSeam.ofAtoms
    {G : Type} [CompactGaugeGroup G]
    {R : BackwardReconstructionSeam} (S : BackwardSpectralSeam G R)
    (existence : BackwardClayExistenceAtom G S.qft)
    (finiteMass : BackwardFiniteMassAtom G S.qft) :
    BackwardExistenceSeam G S where
  existence := existence.toClayExistence
  finiteMass := finiteMass.toFiniteMassSpectrum

/-!
## Clay-Millennium reverse chain

The vessel-level structure naming **every Clay-statement Prop** as a separate
obligation. This is the strongest reverse swing: the user of the chain only
sees Clay-level data (a continuum lift bundle, a spectral exclusion
certificate, two distinct states, a finite mass bound), and the chain proves
the Millennium target by routing through `BackwardProofVessel`.

If the Clay writeup demands clustering, the chain also yields the clustering
corollary as a bonus, derived from any supplied
`MassGapImpliesClustering` witness.
-/

structure ClayMillenniumReverseChain (G : Type) [CompactGaugeGroup G] where
  reconstruction : BackwardReconstructionSeam
  qft : QuantumYangMillsTheory G
  alignment : ContinuumQFTQuadraticAlignment G reconstruction.lift qft
  spectral_exclusion : HamiltonianSpectralExclusionCertificate G qft
    reconstruction.lift.uniform_spectral_bound.inherited_gap
  existence_atom : BackwardClayExistenceAtom G qft
  finite_mass_atom : BackwardFiniteMassAtom G qft

/-- Materialise the spectral seam from the chain's Clay atoms. -/
def ClayMillenniumReverseChain.spectralSeam
    {G : Type} [CompactGaugeGroup G]
    (C : ClayMillenniumReverseChain G) :
    BackwardSpectralSeam G C.reconstruction :=
  BackwardSpectralSeam.ofSpectralExclusion
    (R := C.reconstruction) C.qft C.alignment C.spectral_exclusion

/-- Materialise the existence seam from the chain's Clay atoms. -/
def ClayMillenniumReverseChain.existenceSeam
    {G : Type} [CompactGaugeGroup G]
    (C : ClayMillenniumReverseChain G) :
    BackwardExistenceSeam G C.spectralSeam :=
  BackwardExistenceSeam.ofAtoms (R := C.reconstruction) (S := C.spectralSeam)
    C.existence_atom C.finite_mass_atom

/-- Collapse the reverse chain into the proof vessel. -/
def ClayMillenniumReverseChain.toBackwardProofVessel
    {G : Type} [CompactGaugeGroup G]
    (C : ClayMillenniumReverseChain G) : BackwardProofVessel G where
  reconstruction := C.reconstruction
  spectral := C.spectralSeam
  existence := C.existenceSeam

/-- The Clay reverse chain proves the compact-gauge-group core endpoint. -/
theorem ClayMillenniumReverseChain.proves_core_endpoint
    {G : Type} [CompactGaugeGroup G]
    (C : ClayMillenniumReverseChain G) :
    CoreYangMillsExistenceAndMassGap G :=
  C.toBackwardProofVessel.proves_core_endpoint

/-- The Clay reverse chain proves the simple-gauge-group Millennium endpoint. -/
theorem ClayMillenniumReverseChain.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (C : ClayMillenniumReverseChain G) :
    YangMillsExistenceAndMassGap G :=
  C.toBackwardProofVessel.proves_target

/--
The same chain projects out the Clay-level mass-gap value used by the spectral
exclusion certificate, equal to the inherited continuum gap on the lift bundle
(and therefore equal to the finite projected gap).
-/
theorem ClayMillenniumReverseChain.gap_eq_finiteProjectedGap
    {G : Type} [CompactGaugeGroup G]
    (C : ClayMillenniumReverseChain G) :
    C.reconstruction.lift.uniform_spectral_bound.inherited_gap =
      finiteProjectedGapCertificate.gap :=
  C.reconstruction.lift.uniform_spectral_bound.inherited_gap_eq_finite_gap

/--
Bonus Clay corollary: if the user supplies a `MassGapImpliesClustering` witness
for the chain's QFT, the chain produces clustering at the inherited gap.
This is *strictly above* the Millennium target: the user only had to discharge
the Clay-Prop atoms and one structural lemma to harvest both `proves_target`
and the clustering estimate.
-/
theorem ClayMillenniumReverseChain.yields_clustering
    {G : Type} [CompactGaugeGroup G]
    (C : ClayMillenniumReverseChain G)
    (h_implies : MassGapImpliesClustering G C.qft) :
    ClusteringProperty G C.qft
      C.reconstruction.lift.uniform_spectral_bound.inherited_gap :=
  h_implies _ C.spectral_exclusion.to_hasMassGapSpectrum

/--
**Magnified swing.** The strongest reverse-entry currently available:
build a Millennium proof from
* a discharged continuum lift (`lift`, `h_os`, `h_w`),
* a Mathlib-spectrum exclusion certificate on the chosen QFT,
* a quadratic alignment between the lift bundle and the QFT,
* two distinct states witnessing nontriviality,
* a positive global upper bound on every spectral gap.

Each premise is a **named Clay-statement Prop** or a structurally minimal
Hilbert-space witness — no forward bridge plumbing leaks into the user's
obligation. The result is a forward Lean proof of `YangMillsExistenceAndMassGap G`.
-/
theorem clayMillennium_target_from_reverseAtoms
    {G : Type} [CompactSimpleGaugeGroup G]
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (exclusion : HamiltonianSpectralExclusionCertificate G qft
      lift.uniform_spectral_bound.inherited_gap)
    (ψ₁ ψ₂ : qft.hilbertSpace) (h_ne : ψ₁ ≠ ψ₂)
    (mass_bound : ℝ) (h_bound_pos : 0 < mass_bound)
    (h_bound : ∀ Δ : ℝ, HasMassGapSpectrum G qft Δ → Δ ≤ mass_bound) :
    YangMillsExistenceAndMassGap G :=
  let chain : ClayMillenniumReverseChain G :=
    { reconstruction :=
        { lift := lift
          os_discharged := h_os
          w_discharged := h_w }
      qft := qft
      alignment := alignment
      spectral_exclusion := exclusion
      existence_atom := BackwardClayExistenceAtom.ofDistinctStates qft ψ₁ ψ₂ h_ne
      finite_mass_atom :=
        { bound := mass_bound
          bound_pos := h_bound_pos
          bound_dominates := h_bound } }
  chain.proves_target

/--
**Magnified swing, with clustering.** Same premises as
`clayMillennium_target_from_reverseAtoms`, plus a Clay structural lemma
`MassGapImpliesClustering`. Returns both the Millennium target and the
clustering estimate at the inherited continuum gap, in a single call.
-/
theorem clayMillennium_target_and_clustering_from_reverseAtoms
    {G : Type} [CompactSimpleGaugeGroup G]
    (lift : ContinuumLiftObligations)
    (h_os : lift.osterwalder_schrader.allObligations)
    (h_w : lift.wightman_limit.allObligations)
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G lift qft)
    (exclusion : HamiltonianSpectralExclusionCertificate G qft
      lift.uniform_spectral_bound.inherited_gap)
    (ψ₁ ψ₂ : qft.hilbertSpace) (h_ne : ψ₁ ≠ ψ₂)
    (mass_bound : ℝ) (h_bound_pos : 0 < mass_bound)
    (h_bound : ∀ Δ : ℝ, HasMassGapSpectrum G qft Δ → Δ ≤ mass_bound)
    (h_implies : MassGapImpliesClustering G qft) :
    YangMillsExistenceAndMassGap G ∧
      ClusteringProperty G qft lift.uniform_spectral_bound.inherited_gap := by
  let chain : ClayMillenniumReverseChain G :=
    { reconstruction :=
        { lift := lift
          os_discharged := h_os
          w_discharged := h_w }
      qft := qft
      alignment := alignment
      spectral_exclusion := exclusion
      existence_atom := BackwardClayExistenceAtom.ofDistinctStates qft ψ₁ ψ₂ h_ne
      finite_mass_atom :=
        { bound := mass_bound
          bound_pos := h_bound_pos
          bound_dominates := h_bound } }
  exact ⟨chain.proves_target, chain.yields_clustering h_implies⟩

/--
Continuum program shape that keeps the active-sector equivalence attached to
the finite certificate. This is the proof-export object for the period-33 path.
The legacy `ContinuumMassGapProgramWithFStop` name remains available as a
compatibility alias; here `FStop` tracks the archive's tri-state F-selector.
-/
structure ContinuumMassGapProgramWithActiveSectorEquivalence where
  finite_bundle : FiniteProjectedGapWithActiveSectorEquivalenceCertificate
  finite_bundle_gap_eq_current : finite_bundle.projected_gap.gap = finiteProjectedGapCertificate.gap
  lift_obligations : ContinuumLiftObligations

def ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) : ContinuumMassGapProgram where
  finite_certificate := P.finite_bundle.projected_gap
  lift_obligations := P.lift_obligations

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.yields_clay_level_mass_gap_package
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = P.lift_obligations.uniform_spectral_bound.inherited_gap ∧
        C.gap = P.finite_bundle.projected_gap.gap := by
  refine ⟨P.lift_obligations.toClayLevelContinuumMassGap, rfl, ?_⟩
  change P.lift_obligations.uniform_spectral_bound.inherited_gap = P.finite_bundle.projected_gap.gap
  rw [P.lift_obligations.uniform_spectral_bound.inherited_gap_eq_finite_gap]
  exact P.finite_bundle_gap_eq_current.symm

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.rank_weight_equivalence
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (k : ActiveSectorEquivalence.ActiveRank) :
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) =
        sector_energy (SubspaceReindexing.contiguousIndexOfRank k) :=
  P.finite_bundle.fstop_equivalence.diagonal_weights_match k

def ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) :
    ActiveSectorEquivalence.ContiguousRestrictedHilbert ≃ₗᵢ[ℝ]
      ActiveSectorEquivalence.FStopRestrictedHilbert :=
  P.finite_bundle.fstop_equivalence.restricted_unitary

def ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence) :
    activePhysicalSubspace ≃ₗᵢ[ℝ]
      ActiveSectorHamiltonian.vacuumExcludedFStopSubspace :=
  P.finite_bundle.fstop_equivalence.physical_subspace_unitary

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_norm_map
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψ : ActiveSectorEquivalence.ContiguousRestrictedHilbert) :
    ‖P.restricted_unitary ψ‖ = ‖ψ‖ :=
  P.restricted_unitary.norm_map ψ

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_norm_map
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψ : activePhysicalSubspace) :
    ‖P.physical_subspace_unitary ψ‖ = ‖ψ‖ :=
  P.physical_subspace_unitary.norm_map ψ

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_restricts
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψ : activePhysicalSubspace) :
    P.finite_bundle.fstop_equivalence.fstop_restriction
        (P.physical_subspace_unitary ψ) =
      P.restricted_unitary
        (P.finite_bundle.fstop_equivalence.contiguous_restriction ψ) :=
  P.finite_bundle.fstop_equivalence.physical_subspace_unitary_restricts ψ

theorem ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_matches_restrictions
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (ψc : activePhysicalSubspace)
    (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace)
    (hcoord : ∀ k : ActiveSectorEquivalence.ActiveRank,
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k)) :
    P.restricted_unitary (P.finite_bundle.fstop_equivalence.contiguous_restriction ψc) =
      P.finite_bundle.fstop_equivalence.fstop_restriction ψf :=
  P.finite_bundle.fstop_equivalence.restriction_intertwining ψc ψf hcoord

/-- Legacy compatibility alias for the earlier F-stop-facing export name. -/
abbrev ContinuumMassGapProgramWithFStop := ContinuumMassGapProgramWithActiveSectorEquivalence

namespace ContinuumMassGapProgramWithFStop

def toContinuumMassGapProgram
    (P : ContinuumMassGapProgramWithFStop) : ContinuumMassGapProgram :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram P

theorem yields_clay_level_mass_gap_package
    (P : ContinuumMassGapProgramWithFStop) :
    ∃ C : ClayLevelContinuumMassGap,
      C.gap = P.lift_obligations.uniform_spectral_bound.inherited_gap ∧
        C.gap = P.finite_bundle.projected_gap.gap :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.yields_clay_level_mass_gap_package P

theorem rank_weight_equivalence
    (P : ContinuumMassGapProgramWithFStop)
    (k : ActiveSectorEquivalence.ActiveRank) :
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) =
        sector_energy (SubspaceReindexing.contiguousIndexOfRank k) :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.rank_weight_equivalence P k

def restricted_unitary
    (P : ContinuumMassGapProgramWithFStop) :
    ActiveSectorEquivalence.ContiguousRestrictedHilbert ≃ₗᵢ[ℝ]
      ActiveSectorEquivalence.FStopRestrictedHilbert :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary P

def physical_subspace_unitary
    (P : ContinuumMassGapProgramWithFStop) :
    activePhysicalSubspace ≃ₗᵢ[ℝ]
      ActiveSectorHamiltonian.vacuumExcludedFStopSubspace :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary P

theorem restricted_unitary_norm_map
    (P : ContinuumMassGapProgramWithFStop)
    (ψ : ActiveSectorEquivalence.ContiguousRestrictedHilbert) :
    ‖P.restricted_unitary ψ‖ = ‖ψ‖ :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_norm_map P ψ

theorem physical_subspace_unitary_norm_map
    (P : ContinuumMassGapProgramWithFStop)
    (ψ : activePhysicalSubspace) :
    ‖P.physical_subspace_unitary ψ‖ = ‖ψ‖ :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_norm_map P ψ

theorem physical_subspace_unitary_restricts
    (P : ContinuumMassGapProgramWithFStop)
    (ψ : activePhysicalSubspace) :
    P.finite_bundle.fstop_equivalence.fstop_restriction
        (P.physical_subspace_unitary ψ) =
      P.restricted_unitary
        (P.finite_bundle.fstop_equivalence.contiguous_restriction ψ) :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.physical_subspace_unitary_restricts P ψ

theorem restricted_unitary_matches_restrictions
    (P : ContinuumMassGapProgramWithFStop)
    (ψc : activePhysicalSubspace)
    (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace)
    (hcoord : ∀ k : ActiveSectorEquivalence.ActiveRank,
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k)) :
    P.restricted_unitary (P.finite_bundle.fstop_equivalence.contiguous_restriction ψc) =
      P.finite_bundle.fstop_equivalence.fstop_restriction ψf :=
  ContinuumMassGapProgramWithActiveSectorEquivalence.restricted_unitary_matches_restrictions P ψc ψf hcoord

end ContinuumMassGapProgramWithFStop
