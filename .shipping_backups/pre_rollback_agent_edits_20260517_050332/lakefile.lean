import Lake
open Lake DSL

package «torchlean4physics» {
}

require mathlib from "./lake-packages/mathlib4"
require torchlean from "./lake-packages/torchlean"

@[default_target]
lean_lib «YangMills» {
  srcDir := "src"
  roots := #[`ModelHamiltonian, `SU3Simplicity, `YangMills, `ModelConstants, `TorusPrimitives,
    `FiniteSigmaConstants, `BridgeToClay, `Quantum, `QuantumFoundations,
    `QuantumWightman, `MillenniumCore, `Millennium, `SU3, `SU3Weights, `SU3Bias,
    `SU3WeightBiasCompass,
    `SU3QuantumMeshBiasProbe,
    `SU3FlavorLatticeMap,
    `SU3CompassAxiomHarness,
    `GaussianFreeSupportProbe,
    `SU3AdjointLemmas, `SU3ActiveRankRepresentation,
    `MassGapPackaging,
    `MassGapTheorem, `QuantumMeshStructural, `QuantumInfinityHarness,
    `ContinuumMassGapProgram,
    `ExploratoryGenericPrograms,
    `ProjectedGapCertificates, `DirectedApproximation, `GaussianFlowSurgery,
    `OsterwalderSchraderReconstruction,
    `WightmanVacuumCyclic,
    `DirectedLimitCertificates, `SpectralGapCertificates,
    `DouglasTier1Bridge,
    `DouglasTier3Bridge,
    `MassGapBMethodologyBridge,
    `MassGapBForwardChain,
    `Tier2HardenedBridge,
    `MassGapB4DVortexBridge,
    `TorusChart4D,
    `TorusAddCircleBridge,
    `TorusBranchInvariant,
    `SU3DiagonalTorus,
    `SU3DiagonalTorusWeyl,
    `BranchToSU3DiagonalCompat,
    `ClayStandardRouteBridge,
    `VortexTheoryConnector,
    `ThreeComponentGaugeExtension,
    `GaugeCovariance,
    `LGTBridge,
    `DouglasTheoremTransport,
    `OsterwalderSchraderCertificates,
    `ModelWitnessCertificates, `ProjectionWitnessCertificates,
    `ActiveSectorHamiltonian, `PeriodicWitnessReindexing, `FStopReindexWitness,
    `SubspaceReindexing,
    `ActiveSectorEquivalence, `ClayLadderSteps,
    `Z3TernaryInvariant]
}
