# torchlean4physics

Lean 4 scaffold for the Yang-Mills existence and mass gap problem, centered on a
checked finite-dimensional projected model and a staged continuum-lift program.

## Current status

- `lake build` is green.
- The repository contains checked finite-dimensional mass-gap certificates.
- The continuum step is represented by explicit Lean obligation structures rather
  than a completed Clay-level proof.
- The SU(3) representation layers now live in topic-first leaf modules:
   `src/SU3AdjointLemmas.lean` and `src/SU3ActiveRankRepresentation.lean`.
- The residual harness program package now lives in
   `src/ContinuumMassGapProgram.lean`.
- Its canonical continuum bridge bundle is
  `ContinuumMassGapProgramWithActiveSectorEquivalence`; the earlier
  `ContinuumMassGapProgramWithFStop` name remains only as a legacy
  compatibility alias.
- The canonical non-camera-jargon name for the scattered period-33 side is now
   `PeriodicWitness*`; legacy `FStop*` names remain as compatibility aliases
   while the cleanup migrates downstream modules.
- `src/Quantum.lean` is now a thin entry surface over
  `src/QuantumFoundations.lean` and `src/QuantumWightman.lean`.
- `src/WightmanVacuumCyclic.lean` now owns the Step-D vacuum-cyclicity interface
  used by reconstruction and harness code.
- The remaining Step-E ladder certificates now live in
   `src/DirectedLimitCertificates.lean`, `src/SpectralGapCertificates.lean`, and
   `src/OsterwalderSchraderCertificates.lean`.
- `src/MassGapPackaging.lean` now owns the abstract mass-gap predicate and the
   small terminal theorem bundle, leaving `src/YangMills.lean` as a thin entry surface.
- `src/ExploratoryGenericPrograms.lean` is the explicit programmatic / exploratory
  layer for generic-in-`G` interface tests; it is not final theorem content.
- `addons/TPHForensicsConstants.lean` is now an optional add-on and no longer
   part of the default public `src/` build surface.
- Proof-irrelevant provenance trackers, archive ledgers, and path/hash strings
  have been removed from the active proof files.

## Naming policy

- Files, namespaces, structures, and types use `UpperCamelCase`.
- Definitions and constructions use `lowerCamelCase`.
- Local lemmas and routine theorems prefer `snake_case`.
- Public theorem bundles may use `PascalCase` block names when they act as named
  statements in the development, for example `MassGap_ActiveSubspace`.
- `*Constants` is reserved for literal numerical inputs.
- `*Certificates` is reserved for arithmetic facts packaged around finite data.
- `*Structural`, `*Witness`, and `*Equivalence` are reserved for finite-dimensional
  scaffolding and representation-specific interfaces.
- `*Bridge`, `*Steps`, `*Reconstruction`, and `*Program` are reserved for
  continuum-lift modules.

## Module categories

1. Base QFT and problem statements
   - `src/Quantum.lean`
   - `src/QuantumFoundations.lean`
   - `src/QuantumWightman.lean`
   - `src/MassGapPackaging.lean`
   - `src/YangMills.lean`
   - `src/Millennium.lean`
2. Finite data and arithmetic certificates
   - `src/ModelConstants.lean`
   - `src/FiniteSigmaConstants.lean`
   - `src/ProjectionWitnessCertificates.lean`
   - `src/ModelWitnessCertificates.lean`
   - `addons/TPHForensicsConstants.lean` (optional add-on, not on the default build path)
3. Finite projected-model scaffolding
   - `src/QuantumMeshStructural.lean`
   - `src/PeriodicWitnessReindexing.lean`
   - `src/FStopReindexWitness.lean` (legacy compatibility data; canonical witness framing now lives in `src/PeriodicWitnessReindexing.lean`)
   - `src/SubspaceReindexing.lean`
   - `src/ActiveSectorHamiltonian.lean`
   - `src/ActiveSectorEquivalence.lean`
   - `src/SU3.lean`
   - `src/SU3AdjointLemmas.lean`
   - `src/SU3ActiveRankRepresentation.lean`
   - `src/MassGapTheorem.lean`
4. Continuum lift and reconstruction
   - `src/ProjectedGapCertificates.lean`
   - `src/DirectedApproximation.lean`
   - `src/DirectedLimitCertificates.lean`
   - `src/GaussianFlowSurgery.lean`
   - `src/SpectralGapCertificates.lean`
   - `src/OsterwalderSchraderCertificates.lean`
   - `src/WightmanVacuumCyclic.lean`
   - `src/OsterwalderSchraderReconstruction.lean`
   - `src/ContinuumMassGapProgram.lean`
   - `src/BridgeToClay.lean`
   - `src/ClayLadderSteps.lean`
   - `src/QuantumInfinityHarness.lean`
5. Exploratory program layer
   - `src/ExploratoryGenericPrograms.lean`

## Recommended split order

1. `src/QuantumInfinityHarness.lean`
   - `ProjectedGapCertificates.lean`
   - `DirectedApproximation.lean`
   - `GaussianFlowSurgery.lean`
   - `OsterwalderSchraderReconstruction.lean`
   - `ContinuumMassGapProgram.lean`
2. `src/ClayLadderSteps.lean`
   - `SU3AdjointLemmas.lean`
   - `WightmanVacuumCyclic.lean`
   - `DirectedLimitCertificates.lean`
   - `SpectralGapCertificates.lean`
   - `OsterwalderSchraderCertificates.lean`
3. `src/YangMills.lean`
   - `SU3ActiveRankRepresentation.lean`
   - `MassGapPackaging.lean`
4. `src/Quantum.lean`
   - `QuantumFoundations.lean`
   - `QuantumWightman.lean`
5. `src/Millennium.lean`
   - keep as a thin entry module stating the final problem package and referring
     to lower layers instead of carrying additional scaffolding.

## Detailed architecture

For the detailed dependency map and the layer-by-layer module inventory, see
`src/README_ARCHITECTURE.md`.

For the current module-name target, proof-status chart, and completion criteria,
see `PROOF_STATUS_CHART.md`.

## Build

```bash
lake build
```