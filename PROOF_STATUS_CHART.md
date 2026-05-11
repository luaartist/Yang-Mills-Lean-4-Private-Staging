# Proof Status Chart

This document is the navigation chart for the torchlean4physics project.
It provides an overview of the active refactoring and module structure.

It answers four practical questions.

1. What the current Lean file tree looks like.
2. Which file names should survive in the time-tested version.
3. Why a green Lean build can still mean either "real proof" or "clean scaffold".
4. What objective sign marks the transition to an actual final proof.

## 1. Current File Tree

The active repo currently has 32 top-level Lean modules under `src/`, plus one
optional Lean add-on under `addons/`:

- `BridgeToClay.lean`
- `ClayLadderSteps.lean`
- `ContinuumMassGapProgram.lean`
- `DirectedApproximation.lean`
- `DirectedLimitCertificates.lean`
- `ExploratoryGenericPrograms.lean`
- `FiniteSigmaConstants.lean`
- `GaussianFlowSurgery.lean`
- `ActiveSectorHamiltonian.lean`
- `ActiveSectorEquivalence.lean`
- `FStopReindexWitness.lean`
- `MassGapPackaging.lean`
- `MassGapTheorem.lean`
- `Millennium.lean`
- `ModelConstants.lean`
- `ModelWitnessCertificates.lean`
- `OsterwalderSchraderReconstruction.lean`
- `OsterwalderSchraderCertificates.lean`
- `ProjectedGapCertificates.lean`
- `ProjectionWitnessCertificates.lean`
- `QuantumInfinityHarness.lean`
- `Quantum.lean`
- `QuantumFoundations.lean`
- `QuantumMeshStructural.lean`
- `QuantumWightman.lean`
- `SpectralGapCertificates.lean`
- `SU3.lean`
- `SU3AdjointLemmas.lean`
- `SU3ActiveRankRepresentation.lean`
- `SubspaceReindexing.lean`
- `WightmanVacuumCyclic.lean`
- `YangMills.lean`

Optional add-on outside the default build path:

- `addons/TPHForensicsConstants.lean`

Current size markers:

- `QuantumInfinityHarness.lean`: 551 lines
- `ContinuumMassGapProgram.lean`: 137 lines
- `QuantumFoundations.lean`: 136 lines
- `QuantumWightman.lean`: 170 lines
- `WightmanVacuumCyclic.lean`: 32 lines
- `ExploratoryGenericPrograms.lean`: 74 lines
- `OsterwalderSchraderReconstruction.lean`: 873 lines
- `ProjectedGapCertificates.lean`: 179 lines
- `DirectedApproximation.lean`: 149 lines
- `DirectedLimitCertificates.lean`: 74 lines
- `GaussianFlowSurgery.lean`: 77 lines
- `SpectralGapCertificates.lean`: 93 lines
- `OsterwalderSchraderCertificates.lean`: 76 lines
- `SU3AdjointLemmas.lean`: 464 lines
- `SU3ActiveRankRepresentation.lean`: 883 lines
- `MassGapPackaging.lean`: 29 lines
- `YangMills.lean`: 13 lines
- `ClayLadderSteps.lean`: 58 lines
- `ActiveSectorEquivalence.lean`: 536 lines
- `SU3.lean`: 772 lines
- `Quantum.lean`: 2 lines

These numbers explain the current navigability problem. The repository is no
longer provenance-slop heavy, and the main remaining concentration points are now
`OsterwalderSchraderReconstruction.lean` and `SU3ActiveRankRepresentation.lean`.

## 2. Stable File Names

The current tree compiles, but it is not yet the tree that should stand the test
of time. The stable target is a topic-first module tree where each file name says
exactly what proof responsibility it owns.

### Base Layer

- Keep `Quantum.lean` as the thin root aggregator over:
  - `QuantumFoundations.lean`
  - `QuantumWightman.lean`
- Keep `MassGapPackaging.lean` as the thin abstract mass-gap theorem bundle.
- Keep `YangMills.lean` as the import-only entry surface over the finite SU(3)
  representation and mass-gap packaging layers.
- Keep `Millennium.lean` as the final thin statement layer.

### Finite Data Layer

- Keep `ModelConstants.lean`
- Keep `FiniteSigmaConstants.lean`
- Keep `ProjectionWitnessCertificates.lean`
- Keep `ModelWitnessCertificates.lean`
- Keep `TPHForensicsConstants.lean` only as an optional add-on outside the
  default `src/` build surface unless a checked import path actually needs it
  again.

These names are already stable because they describe data or arithmetic witness
roles rather than transient workflow history.

### Finite Projected-Model Layer

- Keep `QuantumMeshStructural.lean`
- Keep `SubspaceReindexing.lean` as the stable public name
- Demote `FStopReindexWitness.lean` to a temporary legacy shim, then remove it
  after downstream migration
- Keep `ActiveSectorHamiltonian.lean` as the stable public name
- Keep `ActiveSectorEquivalence.lean` as the stable public name
- Keep `MassGapTheorem.lean` only if it remains the finite projected-model mass-gap
  theorem package; otherwise rename to `ProjectedMassGapTheorem.lean`

### Continuum Lift Layer

- Split `ClayLadderSteps.lean` into:
  - `SU3AdjointLemmas.lean`
  - `WightmanVacuumCyclic.lean`
  - `DirectedLimitCertificates.lean`
  - `SpectralGapCertificates.lean`
  - `OsterwalderSchraderCertificates.lean`
- Split `YangMills.lean` into:
  - `SU3ActiveRankRepresentation.lean`
  - `MassGapPackaging.lean`
- Split `QuantumInfinityHarness.lean` into:
  - `ProjectedGapCertificates.lean`
  - `DirectedApproximation.lean`
  - `GaussianFlowSurgery.lean`
  - `OsterwalderSchraderReconstruction.lean`
  - `ContinuumMassGapProgram.lean`

## 3. Why A Green Build Can Turn Either Way

Lean only checks whether every declaration is well-typed relative to the inputs
it was given. That means a green build can represent two very different states.

### Good Meaning

Theorems are proved from earlier theorems, definitions are fully discharged, and
the final statement depends only on proved material.

### Dangerous Meaning

The repo still builds because the main claim is only packaged as:

- a `def` of a proposition instead of a proved theorem
- a `structure` of obligations or certificates
- an `axiom`
- a bridge from assumptions into a final package

All of those still compile. They are legal Lean, but they do not mean the Clay
problem is solved.

That is exactly where the active repo still sits.

Current hard markers:

- [Millennium.lean](src/Millennium.lean#L124) defines
  `YangMillsExistenceAndMassGap` as a `Prop`. It is not yet a theorem with a
  proof term. [Millennium.lean](src/Millennium.lean#L129) now provides only the
  introduction theorem from an already-supplied witness; it does not construct
  that witness.
- [QuantumInfinityHarness.lean](src/QuantumInfinityHarness.lean#L27) contains
  `ContinuumLiftObligations`, which is a structure recording what must be shown.
- [ContinuumMassGapProgram.lean](src/ContinuumMassGapProgram.lean#L77) contains
  `ContinuumMassGapProgram`, which is packaging, not the final Millennium theorem.
  [ContinuumMassGapProgram.lean](src/ContinuumMassGapProgram.lean#L141) now also
  exposes the generic `ContinuumQFTQuadraticAlignment`,
  `ContinuumQFTSpectralUpgrade`, and `ContinuumQFTEndpointFeed` bridge. This is
  the checked seam from a completed continuum/QFT feed into
  `CoreYangMillsExistenceAndMassGap`, but it still requires the concrete QFT
  existence, spectral gap, finite-mass, and quadratic-to-spectral data.
- [MassGapPackaging.lean](src/MassGapPackaging.lean#L11) defines the abstract
  `HasMassGap` predicate, but does not supply the final Clay-level proof.
- [ExploratoryGenericPrograms.lean](src/ExploratoryGenericPrograms.lean) is an
  explicitly exploratory program layer for generic-in-`G` interface tests, not
  final theorem content.
- [SU3.lean](src/SU3.lean#L571) still contains
  `SU3Assumptions.no_normal_subgroups` as the remaining local structural axiom.
  [SU3.lean](src/SU3.lean#L543) proves simplicity transport across a `LieEquiv`.
  [SU3.lean](src/SU3.lean#L636) now fixes the target Lie algebra as the concrete
  matrix model `su3LieSubalgebra`, [SU3.lean](src/SU3.lean#L680) proves this
  concrete model is non-Abelian, and [SU3.lean](src/SU3.lean#L701) introduces
  the real-scalars traceless matrix Lie algebra `slComplexLieSubalgebra`.
  [SU3.lean](src/SU3.lean#L719) gives an injective Lie hom from
  `SU3LieAlgebraModel` into that traceless model, [SU3.lean](src/SU3.lean#L734)
  names its image as `su3ImageInSl`, and [SU3.lean](src/SU3.lean#L756) gives the
  Lie equivalence from `SU3LieAlgebraModel` onto that image. [SU3.lean](src/SU3.lean#L739)
  specializes the bridge reduction to `SU3LieAlgebraModel`. The remaining
  Lie-algebra work is therefore the ideal classification side for this image,
  or a Lie equivalence from a proved simple presentation into `su3ImageInSl`,
  plus the connected normal subgroup to Lie ideal reflection bridge.

So the repo is currently a checked scaffold with some finite-dimensional
proof content, not a finished Clay-level proof.

## 4. The Famous Sign Of A Real Final Proof

The practical Lean sign is not "the build is green".

The sign is this:

1. The final declaration in `Millennium.lean` is a `theorem`, not a `def`.
2. That theorem is proved by a proof term, not by passing through an obligation
   structure that merely stores assumptions.
3. `#print axioms <final theorem name>` reports no project-local axioms.
4. The dependency chain of the final theorem no longer runs through open
   obligation records such as `ContinuumLiftObligations`.
5. Repo-wide searches for `axiom` and scaffold-only obligation structures do not
   hit anything on the final dependency path.

In plain terms: the final signal is when `Millennium.lean` stops being a clean
problem statement and becomes a proved endpoint whose proof uses only earlier
proved files.

## 5. What The Repo Needs Before That Signal Is Honest

The active repo has three different notions mixed together:

- genuine finite-dimensional proof steps
- certified finite data packaging
- continuum and Clay-facing scaffolding

That mixture is why the repo can feel strong and weak at the same time.

It is strong because parts of it are checked.

It is weak because the top endpoint still depends on packaging and assumptions.

## 6. Module Organization Guidelines

This repository follows topic-first module organization where file names directly
indicate proof responsibilities. The core principle is that each module should
have a clear, self-contained role in the Yang-Mills proof structure.

## 7. Citation Boundary

The point where citation or attribution becomes relevant is when we start porting
over concrete material such as:

- theorem statements
- proof skeletons
- definitions with the same mathematical packaging
- distinctive helper lemmas or implementation patterns copied line-for-line or
  near line-for-line

So the safe operating rule is:

- use that repo as a structure benchmark
- do not copy code or proof content without an explicit decision
- if a future change would reuse concrete material, stop and document the exact
  dependency before doing it

## 8. Bottom Line

Right now this repo is no longer a messy archive, but it is still a large-file
Lean scaffold.

The real milestone is not just that `lake build` stays green.

The real milestone is that the final declaration in `Millennium.lean` becomes a
proved theorem whose dependency chain contains:

- no project axioms
- no open obligation structures
- no certificate wrappers standing in for missing arguments
- only modular lower-layer proofs

That is the point where the scaffold becomes the proof.