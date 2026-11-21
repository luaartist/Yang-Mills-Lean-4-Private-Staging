import Lake
open Lake DSL

package «torchlean4physics» {
  leanOptions := #[
    ⟨`maxHeartbeats, .ofNat 0⟩,
    ⟨`maxRecDepth, .ofNat 4096⟩
  ]
}

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

@[default_target]
lean_lib «YangMills» {
  srcDir := "src/YangMills"
  roots := #[`ModelHamiltonian, `SU3Simplicity, `YangMills, `ModelConstants, `TorusPrimitives,
    `FiniteSigmaConstants, `A1RecoveredNumericalEvidenceBridge, `BridgeToClay, `Quantum, `QuantumFoundations,
    `QuantumWightman, `MillenniumCore, `Millennium, `SU3, `SU3TopologicalGroup,
    `SU3Weights, `SU3Bias,
    `SU3WeightBiasCompass,
    `DynamicFluxSeed,
    `FiniteTorusReflection,
    `PositiveTimeRegion,
    `FiniteLatticeLinks,
    `WilsonBridgeSet,
    `WilsonThetaLift,
    `FiniteTorusCanonical,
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
    `SU3TorusConnector,
    `SU3SimplicityWarningConnector,
    `WarningWorkbench,
    `ConnectorInteroperabilityContract,
    `Phase3ScaffoldCertificate,
    `Phase3UniformSpectralBoundScaffold,
    `Phase3OsterwalderSchraderScaffold,
    `Phase3WightmanLimitScaffold,
    `Phase4RunSeedReconstructionScaffold,
    `Phase4bZ3ScaffoldCertificate,
    `A1UniformBoundSurface,
    `A1FinitarySpectralOptions,
    `A1ProjectedGapEndpointBridge,
    `A1PhysicsDerivedQBridge,
    `A1WilsonActionWitnesses,
    `Phase4dProjectedGapQScaffold,
    `Phase4cA1CanonicalScaffold,
    `Phase5QFTAxiomStub,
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
    `SU3LieTrotter,
    `Flavor15RegimeCMultiscaleBridge,
    `DouglasTier1Bridge,
    `DouglasTier3Bridge,
    `DouglasTheoremTransport,
    `WilsonLoopGramFormGapBridge]
}

/-- Off-path exploratory point-cloud blowup modules excluded from `@[default_target]`
    until a theorem on the main Yang–Mills spine requires blowup definitions. -/
lean_lib «YangMillsBlowupExploratory» {
  srcDir := "src/YangMills"
  roots := #[`PointCloudBlowup,
    `PureYangMillsConstructionObligations,
    `DynamicFluxClayBridge,
    `PointCloudBlowupWarningConnector,
    `WarningPuzzleBench,
    `SU3WarningLieIdealBridge]
}
