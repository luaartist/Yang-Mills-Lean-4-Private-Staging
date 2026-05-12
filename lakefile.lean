import Lake
open Lake DSL

package «torchlean4physics» {
}

require mathlib from "./lake-packages/mathlib4"
require torchlean from "./lake-packages/torchlean"

@[default_target]
lean_lib «YangMills» {
  srcDir := "src"
  roots := #[`YangMills, `ModelConstants,
    `FiniteSigmaConstants, `BridgeToClay, `Quantum, `QuantumFoundations,
    `QuantumWightman, `Millennium, `SU3,
    `SU3AdjointLemmas, `SU3ActiveRankRepresentation,
    `MassGapPackaging,
    `MassGapTheorem, `QuantumMeshStructural, `QuantumInfinityHarness,
    `ContinuumMassGapProgram,
    `ExploratoryGenericPrograms,
    `ProjectedGapCertificates, `DirectedApproximation, `GaussianFlowSurgery,
    `OsterwalderSchraderReconstruction,
    `WightmanVacuumCyclic,
    `DirectedLimitCertificates, `SpectralGapCertificates,
    `OsterwalderSchraderCertificates,
    `ModelWitnessCertificates, `ProjectionWitnessCertificates,
    `ActiveSectorHamiltonian, `PeriodicWitnessReindexing, `FStopReindexWitness,
    `SubspaceReindexing,
    `ActiveSectorEquivalence, `ClayLadderSteps,
    `Z3TernaryInvariant]
}
