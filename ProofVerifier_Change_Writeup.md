# Proof Verifier Change Write-Up

This write-up converts the formal-proof-verifier audit into a concrete change plan for the current Lean repository.

The goal is not to cosmetically improve the map. The goal is to restore a proof architecture that a strict formal library reviewer would recognize as layered, auditable, and honest about axioms and exploratory surfaces.

## Core Standard

The repository should satisfy these conditions.

- Foundational files must not import theorem-packaging or bridge layers.
- Geometry and group-theory primitives must sit below proof-harness and methodology layers.
- Summit files must be imported by lower layers never the other way around.
- Axiom-bearing or sorry-bearing files must be quarantined and not silently treated as canonical proof nodes.
- Aggregator files must either be split or explicitly named as aggregators so they are not mistaken for narrow theorem steps.

## Immediate Structural Problems

These are the highest-priority violations because they break the intended proof layering even if Lean still compiles.

### 1. Summit Contamination

The summit theorem layer is being imported downward by intermediate files.

Files to change:

- `src/DouglasTier1Bridge.lean`
- `src/ContinuumMassGapProgram.lean`
- `src/MassGapTheorem.lean`
- `src/ExploratoryGenericPrograms.lean`

What should change:

- Remove direct imports of `Millennium.lean` from bridge, program, and exploratory files.
- Keep `Millennium.lean` as the summit statement surface.
- If a lower file needs a definition currently housed in `Millennium.lean`, move that definition into a lower neutral interface file and import that instead.

Why this matters:

- A bridge file importing the summit theorem destroys clean encapsulation.
- It makes the top theorem part of the dependency substrate instead of the endpoint.
- It prevents stable proof packaging because changing the summit propagates into intermediate theory layers.

Target state:

- `Millennium.lean` imports lower theorem/program packaging files.
- No intermediate bridge file imports `Millennium.lean`.

### 2. Reverse Imports in the Torus Branch

Core torus and diagonal-SU(3) files import `MassGapB4DVortexBridge.lean`, which is structurally backward.

Files to change:

- `src/TorusChart4D.lean`
- `src/SU3DiagonalTorus.lean`
- likely `src/TorusAddCircleBridge.lean`
- likely `src/TorusBranchInvariant.lean`
- `src/MassGapB4DVortexBridge.lean`

What should change:

- Extract torus-angle and related low-level primitives out of `MassGapB4DVortexBridge.lean`.
- Put those primitives into a lower file that belongs with the torus or SU(3)-diagonal layer.
- Make `MassGapB4DVortexBridge.lean` depend on the torus files, not the other way around.

Likely extracted surfaces:

- `TorusAngle`
- any hypercube-vertex or shell types used only as geometry primitives
- any small cardinality or coordinate wrappers reused by torus geometry and diagonal torus construction

Why this matters:

- Maximal torus definitions and torus charts are geometric foundations.
- They must not depend on high-level methodology or packaging files.
- This is the cleanest place to start because the torus branch already contains good mathematical content; the issue is dependency direction.

Target state:

- `TorusChart4D.lean` depends only on mathlib plus lower torus/SU(3) primitives.
- `SU3DiagonalTorus.lean` depends on `SU3.lean` and lower torus-angle primitives only.
- `MassGapB4DVortexBridge.lean` imports the torus branch as a consumer.

### 3. Bridge Vocabulary Leaking Downward

Several mid-level files import Clay-facing bridge vocabulary or broad packaging layers.

Files to change:

- `src/ActiveSectorHamiltonian.lean`
- `src/ProjectedGapCertificates.lean`
- `src/DirectedApproximation.lean`
- `src/YangMills.lean`

What should change:

- Audit which symbols from the higher layer are actually being used.
- Move those symbols into lower neutral interface files if they are genuinely foundational.
- Otherwise move the dependent theorem/code upward into the bridge layer.

Specific risks:

- `ActiveSectorHamiltonian.lean` importing `BridgeToClay.lean` means Hamiltonian theory is coupled to final packaging vocabulary.
- `ProjectedGapCertificates.lean` importing `BridgeToClay.lean` means the spectral certificate layer is not self-contained.
- `DirectedApproximation.lean` importing `ClayLadderSteps.lean` means a lattice/approximation file depends on a later assembly layer.
- `YangMills.lean` importing `MassGapPackaging.lean` means the theory file is polluted by a later theorem package.

Target state:

- Hamiltonian, certificate, approximation, and Yang-Mills theory files depend only on lower mathematical surfaces.
- Bridge and packaging files consume those theory files.

## Axiom and Sorry Quarantine

The repository is allowed to contain explicit assumptions and work-in-progress zones, but they must be visibly quarantined.

Files to quarantine or relabel:

- `src/SU3.lean`
- `src/KappaWeaveTopology.lean`
- `src/OrthodoxBlowupFailure.lean`
- `src/PointCloudBlowup.lean`
- `src/SU3CompassAxiomHarness.lean`

Current issues:

- `SU3.lean` contains `axiom no_normal_subgroups`, which is too foundational a file to silently carry unless that is explicitly accepted as trusted surface.
- `KappaWeaveTopology.lean` contains `axiom ungated_simultaneous_application_blowup`.
- `OrthodoxBlowupFailure.lean` contains axioms for blowup behavior.
- `PointCloudBlowup.lean` still contains `sorry`.
- `SU3CompassAxiomHarness.lean` is already an axiom harness in spirit and should remain visibly non-canonical.

What should change:

- Either prove the foundational axiom in `SU3.lean` or move it into an explicit axiom-support file.
- Mark exploratory files in the proof map and in file headers as non-canonical.
- Keep these files out of the canonical path used to describe a completed proof architecture.

Target state:

- Trusted assumptions are centralized and explicit.
- Exploratory files are clearly labeled as such.
- The canonical theorem path does not silently pass through unresolved sorries or informal axioms.

## Aggregator Decomposition

Some files now function as wide harnesses rather than narrow mathematical steps. That is not automatically wrong, but it must be acknowledged and usually split.

Files to review for split or rename:

- `src/QuantumInfinityHarness.lean`
- `src/OsterwalderSchraderReconstruction.lean`
- `src/ClayLadderSteps.lean`
- `src/GaussianFreeSupportProbe.lean`
- `src/ExploratoryGenericPrograms.lean`

What should change:

- Split files that mix unrelated obligations into smaller units.
- If a file remains broad by design, rename it to reflect that it is an assembly or harness node.

Per-file guidance:

### `QuantumInfinityHarness.lean`

Should be:

- a focused spectral or infinity harness.

Is:

- a wide cross-layer aggregator importing theory, certificates, reconstruction, reindexing, and ladder steps.

Change:

- split into a focused infinity-harness file plus smaller witness or assembly files.

### `OsterwalderSchraderReconstruction.lean`

Should be:

- a lower OS reconstruction or axiom layer.

Is:

- a high-level bridge/aggregator importing Yang-Mills, BridgeToClay, ProjectedGapCertificates, DirectedApproximation, GaussianFlowSurgery, WightmanVacuumCyclic, and ClayLadderSteps.

Change:

- separate a true OS core from the later bridge assembly.

### `ClayLadderSteps.lean`

Should be:

- sequentially layered bridge obligations.

Is:

- a multi-certificate aggregator with broad imports.

Change:

- either split into narrower ladder-step files or rename to make its assembly role explicit.

### `GaussianFreeSupportProbe.lean`

Should be:

- a Gaussian support probe near flow-surgery or support analysis.

Is:

- a cross-layer harness importing `SU3CompassAxiomHarness`, `DouglasTier3Bridge`, `MassGapB4DVortexBridge`, and `GaussianFlowSurgery`.

Change:

- keep a true Gaussian-support core separate from later bridge-facing uses.

### `ExploratoryGenericPrograms.lean`

Should be:

- explicitly exploratory scaffolding, not canonical proof spine.

Is:

- a large exploratory aggregator, correctly named but too broad to appear unqualified in the canonical DAG.

Change:

- keep it as research scaffolding, not as part of the formal completed path.

## Torus-First Concrete Rewrite Plan

Because the torus branch is already mathematically coherent, it should be the first place to restore layering.

### Files to stabilize first

- `src/TorusChart4D.lean`
- `src/TorusAddCircleBridge.lean`
- `src/TorusBranchInvariant.lean`
- `src/SU3DiagonalTorus.lean`
- `src/SU3DiagonalTorusWeyl.lean`
- `src/BranchToSU3DiagonalCompat.lean`

### Desired torus-branch architecture

1. A low torus primitive file containing angles and basic coordinate wrappers.
2. `SU3DiagonalTorus.lean` consuming those primitives and `SU3.lean` only.
3. `TorusChart4D.lean` consuming those primitives and mathlib only.
4. `TorusAddCircleBridge.lean` handling quotient descent.
5. `SU3DiagonalTorusWeyl.lean` expressing Weyl actions over the cleaned diagonal torus interface.
6. `TorusBranchInvariant.lean` and `BranchToSU3DiagonalCompat.lean` sitting as compatibility layers above the cleaned torus core.
7. `MassGapB4DVortexBridge.lean` importing the torus branch rather than supplying its primitives.

### Why torus first

- The content is already relatively trustworthy.
- The violations are structural rather than conceptual.
- Cleaning this branch will give a reusable pattern for fixing the rest of the DAG.

## File-by-File Change Targets

### `src/TorusChart4D.lean`

- remove `import MassGapB4DVortexBridge`
- replace with a lower torus-primitive import
- keep only torus chart and shell geometry content

### `src/SU3DiagonalTorus.lean`

- remove `import MassGapB4DVortexBridge`
- depend only on `SU3.lean` plus lower torus-angle primitives

### `src/TorusAddCircleBridge.lean`

- review whether it should import `TorusChart4D` directly or a slimmer torus core file
- keep quotient descent and periodicity only

### `src/TorusBranchInvariant.lean`

- review whether the dependency on `Z3TernaryInvariant.lean` is mathematically necessary or is a historical splice
- if not necessary split the branch logic free from Z3 obligations

### `src/ActiveSectorHamiltonian.lean`

- remove bridge-layer dependency if possible
- extract any shared vocabulary downward

### `src/ProjectedGapCertificates.lean`

- keep as a spectral certificate file
- remove dependence on `BridgeToClay.lean` unless the imported symbols are truly certificate-level and can be moved down

### `src/DirectedApproximation.lean`

- remove dependence on `ClayLadderSteps.lean`
- if the file is actually a ladder-aware approximation harness rename it accordingly

### `src/YangMills.lean`

- split into lower theory and higher packaging if needed
- do not let the core theory file depend on `MassGapPackaging.lean`

### `src/DouglasTier1Bridge.lean`

- remove `import Millennium`
- if it needs summit-facing names create a lower neutral interface file instead

### `src/ContinuumMassGapProgram.lean`

- remove `import Millennium`
- keep it as a program assembly file consumed by later theorem packaging

### `src/MassGapTheorem.lean`

- remove `import Millennium`
- keep it as the theorem assembly just below the summit

## Recommended Execution Order

1. Remove all downward imports of `Millennium.lean`.
2. Extract torus and angle primitives out of `MassGapB4DVortexBridge.lean` consumers.
3. Remove bridge vocabulary from `ActiveSectorHamiltonian.lean`, `ProjectedGapCertificates.lean`, and `DirectedApproximation.lean`.
4. Split or relabel the aggregator files.
5. Quarantine all axiom and sorry surfaces explicitly.
6. Update `Lean_Proof_Map.txt` again after code changes so the map reflects the repaired graph rather than just documenting drift.

## Non-Goals

This write-up does not recommend fake cleanup.

- Do not replace structural debt with renamed placeholders.
- Do not hide axioms by moving them without documenting them.
- Do not add new `sorry` to force a cleaner-looking dependency tree.
- Do not promote exploratory files into the canonical theorem path just because they are large or sophisticated.

## Final Recommendation

The repository is recoverable. The main issue is not that the mathematics is obviously wrong; the main issue is that the dependency discipline no longer matches the claimed proof architecture.

The first concrete repair should be the torus branch plus removal of downward `Millennium` imports. Those two changes will restore the most important proof-architecture invariants without pretending that the exploratory or axiom-backed zones are finished.