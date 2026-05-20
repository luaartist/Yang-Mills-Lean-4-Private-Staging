import Lake
open Lake DSL

package «torchlean4physics» {
}

require mathlib from "./lake-packages/mathlib4"
require torchlean from "./lake-packages/torchlean"

@[default_target]
lean_lib «YangMills» {
  srcDir := "src/YangMills"
  roots := #[`ModelHamiltonian, `SU3Simplicity, `YangMills, `ModelConstants, `TorusPrimitives,
    `FiniteSigmaConstants, `BridgeToClay, `Quantum, `QuantumFoundations,
    `QuantumWightman, `MillenniumCore, `Millennium, `SU3, `SU3TopologicalGroup,
    `SU3Weights, `SU3Bias,
    `SU3WeightBiasCompass,
    `DynamicFluxSeed,
    `PointCloudBlowup,
    `FiniteTorusReflection,
    `PositiveTimeRegion,
    `FiniteLatticeLinks,
    `WilsonBridgeSet,
    `WilsonThetaLift,
    `FiniteTorusCanonical,
    `PureYangMillsConstructionObligations,
    `DynamicFluxClayBridge,
    `SU3QuantumMeshBiasProbe,
    `SU3FlavorLatticeMap,
    `SU3CompassAxiomHarness,
    `SU3AdjointLemmas, `SU3ActiveRankRepresentation,
    `MassGapPackaging,
    `MassGapTheorem, `QuantumMeshStructural, `QuantumInfinityHarness,
    `ContinuumMassGapProgram,
    `ExploratoryGenericPrograms,
    `ProjectedGapCertificates, `DirectedApproximation, `GaussianFlowSurgery,
    `OsterwalderSchraderReconstruction,
    `WightmanVacuumCyclic,
    `DirectedLimitCertificates, `SpectralGapCertificates,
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
    `WarningExchangeConnector,
    `PointCloudBlowupWarningConnector,
    `SU3TorusConnector,
    `SU3SimplicityWarningConnector,
    `WarningWorkbench,
    `WarningPuzzleBench,
    `SU3WarningLieIdealBridge,
    `ConnectorInteroperabilityContract,
    `Phase3ScaffoldCertificate,
    `SpectralExclusionPort,
    `OsterwalderSchraderCertificates,
    `ModelWitnessCertificates, `ProjectionWitnessCertificates,
    `ActiveSectorHamiltonian, `PeriodicWitnessReindexing, `FStopReindexWitness,
    `SubspaceReindexing,
    `ActiveSectorEquivalence, `ClayLadderSteps,
    `Z3TernaryInvariant,
    `SU3ExponentialMap,
    `SU3Connected,
    `SU3NormalSubgroupLieIdeal,
    `SU3LieTrotter]
}
