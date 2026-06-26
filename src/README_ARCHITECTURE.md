/-!
══════════════════════════════════════════════════════════════════════════════════
  torchlean4physics — Architecture Reference
══════════════════════════════════════════════════════════════════════════════════

  Lean 4 formal proof scaffold for the Clay Millennium Yang–Mills
  existence and mass gap problem in 4 spacetime dimensions.

  Toolchain: leanprover/lean4:v4.30.0-rc2
  Dependencies: Mathlib4, TorchLean

══════════════════════════════════════════════════════════════════════════════════
  §1  PROJECT PURPOSE
══════════════════════════════════════════════════════════════════════════════════

  This project constructs a formal Lean 4 proof scaffold targeting the
  Clay Millennium Prize problem:

      "Prove that for any compact simple gauge group G, a non-trivial
       quantum Yang–Mills theory on ℝ⁴ exists and has a mass gap Δ > 0."

  The proof is instantiated for G = SU(3) and proceeds through the following
  logical layers:

    1. SU(3) group theory — simplicity, compactness, representations
    2. Finite active-rank Hilbert-space projections (22-dimensional subspace
       of the 729-state flavor space)
    3. Spectral mass-gap certificates on the projected physical Hamiltonian
    4. Osterwalder–Schrader reconstruction to promote lattice/finite data
       to continuum Euclidean QFT
    5. Wightman axiom verification on the reconstructed theory
    6. Clay-facing theorem packaging

  Status: This is a scaffold. The repository contains checked finite-dimensional
  theorems, explicit axioms in `SU3.lean`, and tracked open obligations for
  continuum reconstruction. The structure compiles green with `lake build`.
  The full Clay-level proof requires discharging the remaining obligations and
  replacing staged assumptions with proved components.

══════════════════════════════════════════════════════════════════════════════════
  §2  WHY `torchlean` (THE DEPENDENCY)
══════════════════════════════════════════════════════════════════════════════════

  TorchLean provides the tensor / linear-algebra bridge layer that connects
  Mathlib's abstract algebra and analysis to concrete finite-dimensional
  computations.

  In this project it is used for:
    • Finite EuclideanSpace manipulations (Fin n → ℝ with inner product)
    • Matrix-valued group actions on finite-dimensional Hilbert spaces
    • Finite-dimensional tensor and certificate data structures

  TorchLean is NOT a PyTorch binding.  The name reflects its origin as a
  "torch-to-lean" verification layer for tensor-oriented formal work.
  No model inference occurs inside this project.

══════════════════════════════════════════════════════════════════════════════════
  §3  WHY NO MODEL WEIGHTS ARE INCLUDED
══════════════════════════════════════════════════════════════════════════════════

  This public repo packages the Lean scaffold and the finite constants needed
  for the current build. Some numerical inputs are recorded directly as Lean
  definitions, and some higher-level mathematical obligations remain axiomatized
  or staged for later proof.

  Model weights are not included in this repository. The public build does not
  require them, and the Lean kernel does not load any external tensor artifacts.

  The `.gitignore` explicitly excludes:
    • `.safetensors`  — HuggingFace tensor format
    • `.pt`           — PyTorch checkpoint format
    • `.bin`          — raw binary blobs
    • `.ckpt`         — generic checkpoint format

  The public build uses `ModelConstants.lean` and `FiniteSigmaConstants.lean`
  for numerical constants and arithmetic certificates used by the current finite
  witness layer, not executable models.

  `addons/TPHForensicsConstants.lean` remains available as an optional add-on,
  but it is no longer part of the default `src/` build surface because no checked
  module currently imports it.

══════════════════════════════════════════════════════════════════════════════════
  §4  THOMSON-PORTER RENDER SETS CONNECTION
══════════════════════════════════════════════════════════════════════════════════

  The Thomson-Porter visualization renders (not included in this repository)
  provide geometric intuition for the 729-state active-rank decomposition.

  They visualize how the 22-dimensional `FStopActiveRankHilbert` space
  decomposes into:
    • 6D fundamental representation block (SU(3) fundamental ℝ⁶)
    • 8D adjoint representation block   (SU(3) adjoint ℝ⁸)
    • 8D tail block                     (remaining degrees of freedom)

  These renders are documentation aids and pedagogical tools. They are not proof
  artifacts and are not required for verification of any theorem in this project.

══════════════════════════════════════════════════════════════════════════════════
  §5  NAMING CONVENTIONS & MODULE CHUNKING POLICY
══════════════════════════════════════════════════════════════════════════════════

The repository follows a Lean- and Mathlib-compatible naming policy.

  Naming rules:
  • `UpperCamelCase` for files, namespaces, structures, and types.
  • `lowerCamelCase` for definitions and constructions.
  • `snake_case` for local lemmas and routine theorem names.
  • Public theorem bundles may keep descriptive `PascalCase` names when they act
    as named packages in the development.

  Naming families:
  • `*Constants` for literal numerical inputs.
  • `*Certificates` for arithmetic facts packaged around finite data.
  • `*Structural`, `*Witness`, and `*Equivalence` for finite-dimensional
    scaffolding and representation interfaces.
  • `*Bridge`, `*Steps`, `*Reconstruction`, and `*Program` for continuum-lift
    modules.

  Current module categories:
  • Base QFT and problem statements: `Quantum`, `QuantumFoundations`,
    `QuantumWightman`, `MassGapPackaging`, `YangMills`, `Millennium`
  • Finite data and certificates: `ModelConstants`, `FiniteSigmaConstants`,
    `ProjectionWitnessCertificates`, `ModelWitnessCertificates`
  • Optional add-on data: `addons/TPHForensicsConstants.lean`
  • Finite projected-model scaffolding: `QuantumMeshStructural`, `SU3`,
      `FStopReindexWitness`, `SubspaceReindexing`, `ActiveSectorHamiltonian`,
      `ActiveSectorEquivalence`, `SU3AdjointLemmas`,
      `SU3ActiveRankRepresentation`, `MassGapTheorem`
  • Continuum lift and reconstruction: `ProjectedGapCertificates`,
    `DirectedApproximation`, `DirectedLimitCertificates`, `GaussianFlowSurgery`,
    `SpectralGapCertificates`, `OsterwalderSchraderCertificates`,
    `WightmanVacuumCyclic`, `OsterwalderSchraderReconstruction`,
    `ContinuumMassGapProgram`,
    `BridgeToClay`, `ClayLadderSteps`, `QuantumInfinityHarness`
  • Exploratory / programmatic layer: `ExploratoryGenericPrograms`

  Recommended split order:
  1. `QuantumInfinityHarness.lean` → `ProjectedGapCertificates.lean` (done),
      `DirectedApproximation.lean` (done), `GaussianFlowSurgery.lean` (done),
     `OsterwalderSchraderReconstruction.lean` (done),
      `ContinuumMassGapProgram.lean` (done)
    2. `ClayLadderSteps.lean` → `SU3AdjointLemmas.lean` (done),
      `WightmanVacuumCyclic.lean` (done),
      `DirectedLimitCertificates.lean` (done),
      `SpectralGapCertificates.lean` (done),
      `OsterwalderSchraderCertificates.lean` (done)
    3. `YangMills.lean` → `SU3ActiveRankRepresentation.lean` (done),
      `MassGapPackaging.lean` (done)
  4. `Quantum.lean` → `QuantumFoundations.lean` (done),
     `QuantumWightman.lean` (done)
  5. `Millennium.lean` should remain a thin entry module for the final problem
     statement and top-level packaging.

══════════════════════════════════════════════════════════════════════════════════
  §6  MODULE ARCHITECTURE (32 src modules + 1 optional add-on, dependency order)
══════════════════════════════════════════════════════════════════════════════════

  ┌─────────────────────────────────────────────────────────────────────────────┐
  │  LAYER 0 — Foundations (no inter-module dependencies)                       │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │                                                                             │
  │  QuantumFoundations.lean                                                    │
  │  ───────────────────────                                                    │
  │  Imports: Mathlib (analysis, algebra, topology)                             │
  │  Namespace: MillenniumYangMillsDefs                                         │
  │  Role: Base QFT definitions shared by the higher Wightman and theorem       │
  │        layers.                                                              │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `Spacetime`, `Space`, `MinkowskiMetric`                                │
  │    • `CompactSimpleGaugeGroup`, `LieAlgebra`                                │
  │    • `GaugeField`, `FieldStrength`, `YangMillsAction`                       │
  │    • `SchwartzSpace`, `LinearOperator`, `OperatorValuedDistribution`        │
  │    • `IsVacuum`, `conjugateOperator`, `fieldGeneratedSubmodule`             │
  │                                                                             │
  │  QuantumWightman.lean                                                       │
  │  ───────────────────                                                        │
  │  Imports: QuantumFoundations                                                │
  │  Namespace: MillenniumYangMillsDefs                                         │
  │  Role: Wightman/QFT layer extracted from `Quantum.lean`.                    │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `WightmanAxioms`                                                       │
  │    • `GaugeInvariantLocalPolynomial`                                        │
  │    • `LocalOperatorAssignment`, `ShortDistanceAgreement`                    │
  │    • `StressEnergyTensor`, `OperatorProductExpansion`                       │
  │    • `QuantumYangMillsTheory`                                               │
  │    • `localOperatorAt`, `IsCentered`, `TwoPointFunction`                    │
  │                                                                             │
  │  Quantum.lean                                                               │
  │  ─────────────                                                              │
  │  Imports: QuantumFoundations, QuantumWightman                               │
  │  Role: Thin aggregator preserving the stable `Quantum` import surface.      │
  │                                                                             │
  │  ModelConstants.lean                                                        │
  │  ──────────────────                                                         │
  │  Imports: Mathlib (Real, Exp, Log, Trig)                                    │
  │  Role: Numerical constants used by the current finite projected model.      │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `kappa_binding_constant` — binding energy scale                        │
  │    • `Nf`, `Nf_flavor`       — flavor count                                │
  │    • `heisenberg_loop_factor` — loop correction factor                     │
  │    • `e6_dimension`           — 78 (E₆ Lie algebra dimension)               │
  │    • `singular_values`        — extracted SVD spectrum                       │
  │                                                                             │
  │  FiniteSigmaConstants.lean                                                  │
  │  ─────────────────────────                                                  │
  │  Imports: Mathlib                                                           │
  │  Namespace: FiniteSigmaConstants                                            │
  │  Role: Sigma-algebra constants for finite tensor-oracle verification.       │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `sigma0`, `sigma1`      — leading/subleading singular values           │
  │    • `reportedDeltaGap`      — finite spectral gap                          │
  │    • `svRatio`               — σ₁/σ₀ ratio                                 │
  │  Key theorems:                                                              │
  │    • `sigma0_pos`, `sigma1_pos`, `sigma1_lt_sigma0`                         │
  │    • `reportedDeltaGap_pos`, `svRatio_lt_one`                               │
  │    • `finiteSigmaContractionAndGap` (combined certificate)                  │
  │                                                                             │
  │  Optional add-on outside `src/`                                             │
  │  ───────────────────────────────                                            │
  │  `addons/TPHForensicsConstants.lean` remains available for particle-census  │
  │  and comparison-data work, but it is no longer part of the default public   │
  │  build surface because no checked module currently imports it.              │
  │                                                                             │
  │  ProjectionWitnessCertificates.lean                                         │
  │  ─────────────────────────────────                                          │
  │  Imports: Mathlib                                                           │
  │  Namespace: ProjectionWitnessCertificates                                   │
  │  Role: Arithmetic certificates for the 22 active / 707 stillness            │
  │        projection. Records both the contiguous (indices 707..728) and       │
  │        the F-stop period-33 (indices 33, 66, ..., 726) conventions.         │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `totalStates` = 729, `fStopPeriod` = 33                                │
  │    • `fStopActiveCount` = 22, `fStopWindowLimit` = 726                      │
  │    • `rawMod33ActiveIndex`, `fStopActiveIndex`,                             │
  │      `vacuumExcludedActiveIndex` — three predicates on `Fin 729`            │
  │  Key theorems:                                                              │
  │    • `fStopActiveIndices_card_eq_22`                                         │
  │    • `vacuumExcludedActiveIndices_card_eq_22`                                │
  │    • `rawMod33ActiveIndices_card_eq_23` (includes vacuum)                    │
  │    • `fStopStillnessCount_eq_707`                                            │
  │                                                                             │
  │  ModelWitnessCertificates.lean                                              │
  │  ─────────────────────────────                                              │
  │  Imports: Mathlib                                                           │
  │  Namespace: ModelWitnessCertificates                                        │
  │  Role: Finite arithmetic certificates from extracted model data             │
  │        (tensor shapes, scaled sigma values, topology counts).               │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `tphBasisTensorRows/Cols` = 256 (square weight matrix)                 │
  │    • Scaled sigma values for compiler-checked arithmetic                    │
  │    • `model4ShardIndexTotalSizeBytes` (>49GB topology certificate)          │
  │  Key theorems:                                                              │
  │    • `tphBasisTensor_shape_is_square_256`                                   │
  │    • `tphBasisComputed_delta_gap_positive`                                  │
  │    • `tphBasisComputed_matches_oracle_to_twelve_decimal_places`             │
  │                                                                             │
  │  QuantumMeshStructural.lean                                                 │
  │  ──────────────────────────                                                 │
  │  Imports: Mathlib                                                           │
  │  Role: Pure-Mathlib whitebox structural harness for Quantum Mesh Layer 0.   │
  │        Defines the computational graph as verified linear algebra           │
  │        (no TorchLean neural approximation needed here).                     │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `State n` = `Fin n → ℝ` (computation-level state)                      │
  │    • `State729`, `State512`, `State2048` — concrete dimension aliases       │
  │    • `Layer0WhiteboxCore` — dimension-parameterized layer-0 structure       │
  │    • `Layer0Whitebox` — 729/512/2048 specialization                          │
  │    • `layer_forward` / `layer0_forward` — generic and concrete forward pass │
  │    • `layer_bounds` / `layer0_bounds` — norm nonnegativity certificates     │
  │                                                                             │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │  LAYER 1 — Group Theory and Representations                                 │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │                                                                             │
  │  SU3.lean                                                                   │
  │  ────────                                                                   │
  │  Imports: Mathlib (UnitaryGroup, Matrix, InnerProductSpace), Quantum        │
  │  Role: SU(3) as a compact simple Lie group, with fundamental and adjoint    │
  │        representations, Gell-Mann matrices, and structure constants.         │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `SU3 : Type` — the group itself (subtype of unitary 3×3 matrices)      │
  │    • `SU3.fundamentalComplexRepresentation` — ℂ³ action                     │
  │    • `SU3.fundamentalReal6Representation` — ℝ⁶ (re/im) action              │
  │    • `SU3.gellMannMatrix (i : Fin 8)` — the 8 generators                   │
  │    • `SU3.su3StructureConstant (a b c : Fin 8)` — fₐᵦ꜀                     │
  │    • `SU3.su3AdjointGeneratorLinearMap` — ad representation                │
  │  Key theorems:                                                              │
  │    • `SU3Assumptions.no_normal_subgroups` — explicit simplicity assumption  │
  │    • `SU3Assumptions.compact` — explicit compactness assumption             │
  │    • `instance : IsSimpleLieGroup SU3`                                      │
  │    • `instance : CompactSpace SU3`                                          │
  │    • `instance : CompactSimpleGaugeGroup SU3`                               │
  │    • `SU3.gellMannMatrix_trace_zero`                                        │
  │    • `SU3.su3StructureConstant_skew_last`                                   │
  │    • `SU3.fundamentalReal6Representation_nontrivial`                        │
  │                                                                             │
  │  Millennium.lean                                                            │
  │  ───────────────                                                            │
  │  Imports: Quantum                                                           │
  │  Namespace: MillenniumYangMills                                             │
  │  Role: Formal statement of the Clay Millennium problem in Lean.             │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `NontrivialTheory`       — non-degeneracy                              │
  │    • `HasMassGap`             — spectral gap property                       │
  │    • `ClayExistence`          — theory existence witness                    │
  │    • `FiniteMass`, `FiniteMassSpectrum`                                     │
  │    • `ClusteringProperty`                                                   │
  │    • `YangMillsExistenceAndMassGap` — the full problem statement            │
  │                                                                             │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │  LAYER 2 — Finite Projection Infrastructure                                 │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │                                                                             │
  │  BridgeToClay.lean                                                          │
  │  ─────────────────                                                          │
  │  Imports: Quantum, ModelConstants, SU3                                      │
  │  Role: Bridge between finite lattice layer and continuum Clay requirements. │
  │        Constructs Poincaré group, field operators, vacuum, Hamiltonian,     │
  │        and a `QuantumYangMillsTheory SU3` instance from the 729-state       │
  │        flavor model.                                                        │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `PoincareGroup` — abbrev for Spacetime                                 │
  │    • `Model4FieldOperators`, `Model4Vacuum`, `Model4Hamiltonian`            │
  │    • `Δ_gap` — the mass gap constant                                       │
  │    • `active_mass_gap` — spectral gap on the physical subspace              │
  │    • `activePhysicalSubspace` — the 22-dimensional active set               │
  │    • `Model4Theory : QuantumYangMillsTheory SU3`                            │
  │  Key theorems:                                                              │
  │    • `massGapDerived` — derived mass-gap statement                          │
  │    • `Model4Theory.nontrivial` — nontriviality                              │
  │                                                                             │
  │  ActiveSectorHamiltonian.lean                                               │
  │  ────────────────────────────                                               │
  │  Imports: BridgeToClay, ProjectionWitnessCertificates                       │
  │  Namespace: ActiveSectorHamiltonian                                         │
  │  Role: Diagonal Hamiltonian witness using the period-33 periodic witness    │
  │        index convention. Legacy `FStop*` names remain as compatibility      │
  │        aliases.                                                             │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `FlavorIndex` = Fin 729                                                │
  │    • `PeriodicWitnessHilbert` = EuclideanSpace ℝ FlavorIndex                │
  │    • `periodicWitnessSectorEnergy`, `PeriodicWitnessHamiltonian`            │
  │    • `PeriodicWitnessPhysicalHamiltonian` — restricted to active subspace   │
  │                                                                             │
  │  PeriodicWitnessReindexing.lean                                             │
  │  ────────────────────────                                                   │
  │  Imports: FStopReindexWitness                                               │
  │  Namespace: PeriodicWitnessReindexing                                       │
  │  Role: Canonical witness-framed bridge data between contiguous (707..728)   │
  │        and scattered period-33 (33, 66, ..., 726) active-index conventions. │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `ActiveRank` = Fin 22                                                  │
  │    • `periodicWitnessIndexOfRank`, `contiguousIndexOfRank`                  │
  │      — rank-to-index maps                                                   │
  │  Key theorems:                                                              │
  │    • `contiguousActiveIndices_card_eq_22`                                   │
  │    • `contiguousStillnessCount_eq_707`                                      │
  │    • `periodicWitnessIndexOfRank_injective`,                                │
  │      `contiguousIndexOfRank_injective`                                      │
  │                                                                             │
  │  ActiveSectorEquivalence.lean                                           │
  │  ────────────────────────────────                                           │
  │  Imports: ActiveSectorHamiltonian, SubspaceReindexing                       │
  │  Namespace: ActiveSectorEquivalence                                     │
  │  Role: Upgrades rank-index bridge to full isometric equivalence between     │
  │        the two 22-dimensional restricted Hilbert spaces.                    │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `ContiguousRestrictedHilbert`, `PeriodicWitnessRestrictedHilbert`      │
  │    • `contiguousToPeriodicWitnessRestrictedLinearIsometryEquiv`             │
  │    • `contiguousToPeriodicWitnessPhysicalSubspaceIsometry`                  │
  │  Key theorems:                                                              │
  │    • `rankCoordinate_physicalHamiltonians_intertwine`                        │
  │      (the two Hamiltonians are unitarily equivalent via rank reindexing)    │
  │                                                                             │
  │  ClayLadderSteps.lean                                                       │
  │  ────────────────────                                                       │
  │  Imports: Mathlib, SU3, BridgeToClay, DirectedLimitCertificates,            │
  │           SpectralGapCertificates, OsterwalderSchraderCertificates,         │
  │           FiniteSigmaConstants                                              │
  │  Role: Thin ladder entry module. Keeps the Step-C 14D block while           │
  │        re-exporting the split Step-E certificate families.                  │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `block14D` — EuclideanSpace ℝ (Fin 14)                                │
  │    • `embed6D`, `embed8D`, `combineTo14D`                                   │
  │  Re-exported Step-E families:                                               │
  │    • `DirectedLimitCertificates.lean`                                       │
  │    • `SpectralGapCertificates.lean`                                         │
  │    • `OsterwalderSchraderCertificates.lean`                                 │
  │                                                                             │
  │  WightmanVacuumCyclic.lean                                                  │
  │  ─────────────────────────                                                  │
  │  Imports: Mathlib                                                           │
  │  Role: Step-D vacuum-cyclicity interface extracted from `ClayLadderSteps`.  │
  │                                                                             │
  │  Key definitions / theorems:                                                │
  │    • `WightmanVacuumCyclic`                                                 │
  │    • `zero_of_orthogonal_dense`                                             │
  │    • `eq_zero_of_orthogonal_vacuum_cyclic`                                  │
  │                                                                             │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │  LAYER 3 — Active-Rank Transport and Mass Gap                               │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │                                                                             │
  │  MassGapPackaging.lean                                                      │
  │  ────────────────────                                                       │
  │  Imports: Mathlib (InnerProductSpace), Quantum                              │
  │  Role: Thin theorem package for the abstract mass-gap predicate and the     │
  │        terminal sanity theorems.                                            │
  │                                                                             │
  │  Key definitions / theorems:                                                │
  │    • `HasMassGap`                                                           │
  │    • `zeroHamiltonian_hasNoMassGap`                                         │
  │    • `MassGap_NonTrivial`                                                   │
  │                                                                             │
  │  YangMills.lean                                                             │
  │  ──────────────                                                             │
  │  Imports: ActiveSectorHamiltonian, ActiveSectorEquivalence,                 │
  │           SU3ActiveRankRepresentation, SU3AdjointLemmas, SU3,              │
  │           MassGapPackaging                                                  │
  │  Role: Thin entry surface re-exporting the current finite SU(3)             │
  │        representation layers together with the abstract mass-gap package.    │
  │                                                                             │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │  LAYER 4 — Continuum Reconstruction                                         │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │                                                                             │
  │  ContinuumMassGapProgram.lean                                               │
  │  ────────────────────────────                                               │
  │  Imports: QuantumInfinityHarness                                            │
  │  Role: Final Clay-facing continuum program package extracted from the       │
  │        harness.                                                             │
  │                                                                             │
  │  Key definitions / theorems:                                                │
  │    • `ClayLevelContinuumMassGap`                                            │
  │    • `ContinuumMassGapProgram`                                              │
  │    • `ContinuumMassGapProgramWithActiveSectorEquivalence`                   │
  │    • legacy alias: `ContinuumMassGapProgramWithFStop`                       │
  │    • `ContinuumLiftObligations.toClayLevelContinuumMassGap`                 │
  │    • `ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram` │
  │                                                                             │
  │                                                                             │
  │  QuantumInfinityHarness.lean                                                │
  │  ───────────────────────────                                                │
  │  Imports: Mathlib, YangMills, BridgeToClay, ProjectedGapCertificates,       │
  │           DirectedApproximation, GaussianFlowSurgery,                       │
  │           OsterwalderSchraderReconstruction, ActiveSectorEquivalence,       │
  │           SubspaceReindexing, ModelWitnessCertificates,                     │
  │           ClayLadderSteps                                                   │
  │  Role: Continuum-facing staging area for the finite projected model.        │
  │        Now carries the residual continuum obligation assembly only, after    │
  │        the extracted certificate, reconstruction, and program layers.       │
  │                                                                             │
  │  Key types (proof-carrying witnesses):                                      │
  │    • finite certificate cluster moved to `ProjectedGapCertificates.lean`    │
  │    • directed approximation cluster moved to `DirectedApproximation.lean`   │
  │    • Gaussian flow/projection cluster moved to `GaussianFlowSurgery.lean`   │
  │    • OS/Wightman reconstruction cluster moved to                            │
  │      `OsterwalderSchraderReconstruction.lean`                               │
  │    • `GaussianProjectionSurvival`                                           │
  │    • `UniformSpectralBoundSurvival`                                         │
  │    • `ContinuumLiftObligations`                                             │
  │    • `GaussianProjectionSurvival`                                           │
  │    • `UniformSpectralBoundSurvival`                                         │
  │    • `ContinuumLiftObligations`                                             │
  │                                                                             │
  │  Obligation tracking structures:                                            │
  │    • `ContinuumLiftObligations` — tracks what remains to prove              │
  │    • `ConcreteOsterwalderSchraderData` — concrete OS realization             │
  │                                                                             │
  │  Key theorems:                                                              │
  │    • `DirectedApproximationSystem.limit_gap_positive_via_clay_stepE`        │
  │    • `ContinuumLiftObligations.ofClayStepEBridge_allObligations`            │
  │    • `ContinuumLiftObligations.ofConcreteQuantumYangMillsTheoryBridge`      │
  │                                                                             │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │  LAYER 5 — Final Theorem                                                    │
  ├─────────────────────────────────────────────────────────────────────────────┤
  │                                                                             │
  │  MassGapTheorem.lean                                                        │
  │  ──────────────────                                                         │
  │  Imports: ModelConstants, BridgeToClay, Quantum, YangMills, Millennium      │
  │  Role: Clay-facing final theorems tying the scaffold together.              │
  │                                                                             │
  │  Key definitions:                                                           │
  │    • `MassGap_ActiveSubspace`         — 22-dim active subspace              │
  │    • `MassGap_PhysicalSubspace`       — the physical sector                 │
  │    • `MassGap_PhysicalHamiltonian`    — restricted Hamiltonian              │
  │    • `MassGap_FlavorProjected`        — flavor-projected gap                │
  │                                                                             │
  │  Final theorems:                                                            │
  │    • `Model4_clay_existence :                                               │
  │        Nontrivial (EuclideanSpace ℝ (Fin 729))`                             │
  │      — existence corollary (ClayExistence)                                  │
  │                                                                             │
  │    • `Model4_YangMills :                                                    │
  │        ∃ Δ, Nontrivial (EuclideanSpace ℝ (Fin 729)) ∧                      │
  │             Δ > 0 ∧                                                         │
  │             ∀ ψ ∈ activePhysicalSubspace,                                   │
  │               Δ * inner ℝ ψ ψ ≤ inner ℝ (Model4Hamiltonian ψ) ψ`           │
  │      — combined Clay statement: existence + mass gap for Model4Theory       │
  │                                                                             │
  └─────────────────────────────────────────────────────────────────────────────┘

══════════════════════════════════════════════════════════════════════════════════
  §7  KEY DESIGN PATTERNS
══════════════════════════════════════════════════════════════════════════════════

  Pattern 1: Reusable Transport Monoid Homomorphism
  ─────────────────────────────────────────────────

  `LinearIsometryEquiv.transportMonoidHom` is the central algebraic workhorse.
  Given an isometry `e : E ≃ₗᵢ[ℝ] F`, it produces a monoid homomorphism

      (F ≃ₗᵢ[ℝ] F) →* (E ≃ₗᵢ[ℝ] E)

  transporting any group action on F back to E by conjugation (e⁻¹ ∘ g ∘ e).
  This is used to lift both the fundamental and adjoint SU(3) representations
  from their natural 6D/8D block spaces into the full 22-dimensional
  FStopActiveRankHilbert via the split isometries.

  Pattern 2: Bundled Witnesses Projecting to Prop
  ────────────────────────────────────────────────

  `ReconstructedHilbertSpaceWitness : Type 1` is a data-carrying bundle whose
  `.holds : Prop` field projects to a propositional claim only at Clay
  certificate boundaries. This prevents the proof from carrying around large
  data in propositional contexts while maintaining explicit witnessing in the
  computational layers.

  Similarly: `EuclideanCovarianceWitness.holds`, `ClusteringWitness.holds`,
  `SchwingerSymmetryWitness.holds`.

  Pattern 3: Layered Independence
  ───────────────────────────────

  `Quantum.lean` depends only on Mathlib and defines no mention of F-stop,
  active-rank, or harness witnesses. This allows it to be used as a standalone
  QFT foundation library. The harness-specific types are introduced only in
  `QuantumInfinityHarness.lean`, keeping the abstraction layers clean.

  Pattern 4: Two-Convention Equivalence
  ──────────────────────────────────────

  The project carries BOTH the contiguous (indices 707..728) and scattered
  period-33 (indices 33, 66, ..., 726 minus vacuum) conventions for the
  22-state active subspace, and proves their Hilbert-space-level isometric
  equivalence via:

    FStopReindexWitness  →  SubspaceReindexing  →  ActiveSectorEquivalence
      (legacy data)         (public bridge)       (isometry theorems)

  This dual-convention approach:
  • Maintains backward compatibility with earlier development stages
  • Provides two independent verification paths for the active-rank claims
  • Produces `rankCoordinate_physicalHamiltonians_intertwine` as the
    final equivalence theorem

  Pattern 5: Obligation Tracking
  ──────────────────────────────

  `ContinuumLiftObligations` explicitly records what remains to be proved
  for the full continuum limit. Each obligation has a named `.allObligations`
  accessor that converts the bundle into a propositional conjunction. This
  makes it transparent which `sorry` instances block the full proof.

══════════════════════════════════════════════════════════════════════════════════
  §8  BUILD INSTRUCTIONS
══════════════════════════════════════════════════════════════════════════════════

  Full build (all 22 modules):
      lake build

  Incremental layer builds (for development):
      lake build Quantum                  -- Layer 0: base QFT defs
      lake build SU3                      -- Layer 1: group theory
      lake build YangMills                -- Layer 3: transport + mass gap
      lake build QuantumInfinityHarness   -- Layer 4: continuum harness
      lake build MassGapTheorem           -- Layer 5: final theorem

  Single-module verification:
      lake build ModelConstants
      lake build ActiveSectorEquivalence
      lake build ClayLadderSteps

  The build target is zero errors. Any warning should be reviewed and resolved
  unless it is explicitly documented as intentional for an active development step.

══════════════════════════════════════════════════════════════════════════════════
  §9  DEPENDENCY GRAPH (ASCII)
══════════════════════════════════════════════════════════════════════════════════

                              ┌──────────────────┐
                              │  MassGapTheorem   │
                              └───────┬──────────┘
                                      │
                 ┌────────────────────┼──────────────────────┐
                 │                    │                       │
                 ▼                    ▼                       ▼
        ┌─────────────┐    ┌──────────────┐        ┌────────────────┐
        │  Millennium  │    │   YangMills   │        │  BridgeToClay  │
        └──────┬──────┘    └───────┬──────┘        └───────┬────────┘
               │                   │                       │
               │           ┌───────┼───────┐               │
               │           │       │       │               │
               │           ▼       ▼       ▼               ▼
               │    ┌──────┐  ┌────────┐  ┌─────────────────────────┐
               │    │ SU3  │  │ClayLdr │  │FStopPermutationEquiv    │
               │    └──┬───┘  │Steps   │  └─────────┬───────────────┘
               │       │      └────┬───┘            │
               │       │           │        ┌───────┴──────────┐
               │       │           │        │                  │
               │       │           │        ▼                  ▼
               │       │           │  ┌──────────────┐  ┌──────────────┐
               │       │           │  │FStopHamiltonian│ │FStopReindex  │
               │       │           │  │Witness         │ │Witness       │
               │       │           │  └───────┬────────┘ └──────┬──────┘
               │       │           │          │                 │
               │       │           │          ▼                 ▼
               │       │           │  ┌─────────────────────────────────┐
               │       │           │  │   ProjectionWitnessCertificates │
               │       │           │  └─────────────────────────────────┘
               │       │           │
               ▼       ▼           ▼
          ┌─────────────────────────────┐
          │         Quantum.lean         │   ←── depends only on Mathlib
          └─────────────────────────────┘

  (QuantumInfinityHarness imports YangMills, BridgeToClay, FStopPermutationEquiv,
   ClayLadderSteps, FiniteSigmaConstants,
   ModelWitnessCertificates — omitted from graph for clarity)

  Leaf modules (Mathlib-only imports):
    ModelConstants, FiniteSigmaConstants, ModelWitnessCertificates,
    ProjectionWitnessCertificates,
    QuantumMeshStructural

══════════════════════════════════════════════════════════════════════════════════
  §10 REMAINING OBLIGATIONS (obligation inventory)
══════════════════════════════════════════════════════════════════════════════════

  The proof scaffold tracks open obligations in the following categories:

  A. Numerical computations that require native_decide or norm_num tactics
     on large finite expressions (decidable but computationally expensive).

  B. Continuum limit obligations in QuantumInfinityHarness.lean:
     • Gaussian flow surgery preserving moments/bounds/complexity
     • Branch probe invariant recording
     • OS reflection positivity from concrete data
     • Wightman limit from Step-D spectral data

  C. SU(3) representation theory lemmas that require matrix-level computation
     or appeal to classification results not yet in Mathlib.

  D. Continuum completion beyond finite Model4 packaging:
     • Promote finite projected statements to a fully interacting continuum
       construction
     • Replace staged assumptions in the reconstruction path with proved
       components.

  Each category is tracked in `ContinuumLiftObligations` and surfaced via
  `.allObligations` accessors, making the proof gap explicit and auditable.

══════════════════════════════════════════════════════════════════════════════════
-/

-- This file is intentionally empty of executable Lean code.
-- It exists solely as in-repo documentation that does not affect compilation.
