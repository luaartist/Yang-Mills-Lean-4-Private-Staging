# Lean Proof Map Audit

Refresh date: 2026-05-14

This audit compares the checked-in Lean source import graph against the documented `Imports:` entries in `Lean_Proof_Map.txt`. It is a documentation/refactoring alignment audit, not a proof-completeness certificate.

## Build Status

- `lake build`: succeeded
- Jobs processed: 8427
- Import cycles: none reported
- Theorem/type errors: none reported
- Remaining noise: linter warnings in `src/SU3Simplicity.lean` about unused `simp` arguments, redundant tactics, and unreachable tactics

## Summary

- Actual src files: 66
- Documented entries parsed: 63
- Common files compared: 63
- Missing in src: none
- Missing in doc: ['MillenniumCore.lean', 'ModelHamiltonian.lean', 'TorusPrimitives.lean']
- Import mismatches: 55

## Acceptability Verdict

Acceptable for continuing the refactor: yes, with caution. The current Lean build is green, so the refactor has not broken the compiler-facing graph. The proof map is not yet acceptable as an architectural source of truth because it omits three current modules and still documents an older idealized import tree for 55 common modules.

Recommended next steps:

1. Add `MillenniumCore.lean`, `ModelHamiltonian.lean`, and `TorusPrimitives.lean` to `Lean_Proof_Map.txt`.
2. Treat the mismatch list below as a documentation/architecture worklist, not as a build failure list.
3. Keep the next code refactor focused on the known high-value seams: summit imports through `MillenniumCore`, torus primitives, and broad aggregator files.
4. Re-run `lake build` after every import-moving change.

## Missing Documented Modules

### MillenniumCore.lean
- actual imports: ['Quantum.lean']
- doc imports: missing entry

### ModelHamiltonian.lean
- actual imports: ['ModelConstants.lean', 'Quantum.lean']
- doc imports: missing entry

### TorusPrimitives.lean
- actual imports: []
- doc imports: missing entry

## Import Mismatches

### ActiveSectorEquivalence.lean
- actual: ['ActiveSectorHamiltonian.lean', 'ModelHamiltonian.lean', 'SubspaceReindexing.lean']
- doc: ['ActiveSectorHamiltonian.lean', 'GaugeCovariance.lean']
- only in actual: ['ModelHamiltonian.lean', 'SubspaceReindexing.lean']
- only in doc: ['GaugeCovariance.lean']

### ActiveSectorHamiltonian.lean
- actual: ['ModelHamiltonian.lean', 'ProjectionWitnessCertificates.lean']
- doc: ['LGTBridge.lean', 'SU3ActiveRankRepresentation.lean']
- only in actual: ['ModelHamiltonian.lean', 'ProjectionWitnessCertificates.lean']
- only in doc: ['LGTBridge.lean', 'SU3ActiveRankRepresentation.lean']

### BranchToSU3DiagonalCompat.lean
- actual: ['SU3DiagonalTorusWeyl.lean', 'TorusBranchInvariant.lean']
- doc: ['SU3ActiveRankRepresentation.lean']
- only in actual: ['SU3DiagonalTorusWeyl.lean', 'TorusBranchInvariant.lean']
- only in doc: ['SU3ActiveRankRepresentation.lean']

### BridgeToClay.lean
- actual: ['ModelConstants.lean', 'ModelHamiltonian.lean', 'Quantum.lean', 'SU3.lean']
- doc: ['ClayStandardRouteBridge.lean']
- only in actual: ['ModelConstants.lean', 'ModelHamiltonian.lean', 'Quantum.lean', 'SU3.lean']
- only in doc: ['ClayStandardRouteBridge.lean']

### ClayLadderSteps.lean
- actual: ['BridgeToClay.lean', 'DirectedLimitCertificates.lean', 'FiniteSigmaConstants.lean', 'OsterwalderSchraderCertificates.lean', 'SU3.lean', 'SpectralGapCertificates.lean']
- doc: ['DouglasTheoremTransport.lean']
- only in actual: ['BridgeToClay.lean', 'DirectedLimitCertificates.lean', 'FiniteSigmaConstants.lean', 'OsterwalderSchraderCertificates.lean', 'SU3.lean', 'SpectralGapCertificates.lean']
- only in doc: ['DouglasTheoremTransport.lean']

### ClayStandardRouteBridge.lean
- actual: ['Tier2HardenedBridge.lean']
- doc: ['ClayLadderSteps.lean', 'GaussianFreeSupportProbe.lean']
- only in actual: ['Tier2HardenedBridge.lean']
- only in doc: ['ClayLadderSteps.lean', 'GaussianFreeSupportProbe.lean']

### ContinuumMassGapProgram.lean
- actual: ['MillenniumCore.lean', 'QuantumInfinityHarness.lean']
- doc: ['ExploratoryGenericPrograms.lean']
- only in actual: ['MillenniumCore.lean', 'QuantumInfinityHarness.lean']
- only in doc: ['ExploratoryGenericPrograms.lean']

### DirectedApproximation.lean
- actual: ['DirectedLimitCertificates.lean']
- doc: ['LGTBridge.lean']
- only in actual: ['DirectedLimitCertificates.lean']
- only in doc: ['LGTBridge.lean']

### DirectedLimitCertificates.lean
- actual: []
- doc: ['DirectedApproximation.lean']
- only in actual: []
- only in doc: ['DirectedApproximation.lean']

### DouglasTier1Bridge.lean
- actual: ['MillenniumCore.lean', 'OsterwalderSchraderReconstruction.lean']
- doc: ['MassGapBForwardChain.lean']
- only in actual: ['MillenniumCore.lean', 'OsterwalderSchraderReconstruction.lean']
- only in doc: ['MassGapBForwardChain.lean']

### DouglasTier3Bridge.lean
- actual: ['ClayStandardRouteBridge.lean']
- doc: ['SU3CompassAxiomHarness.lean', 'Tier2HardenedBridge.lean']
- only in actual: ['ClayStandardRouteBridge.lean']
- only in doc: ['SU3CompassAxiomHarness.lean', 'Tier2HardenedBridge.lean']

### ExploratoryGenericPrograms.lean
- actual: ['BridgeToClay.lean', 'ContinuumMassGapProgram.lean', 'DirectedLimitCertificates.lean', 'MillenniumCore.lean', 'ModelWitnessCertificates.lean', 'ProjectedGapCertificates.lean', 'QuantumMeshStructural.lean', 'SU3.lean']
- doc: ['ModelWitnessCertificates.lean']
- only in actual: ['BridgeToClay.lean', 'ContinuumMassGapProgram.lean', 'DirectedLimitCertificates.lean', 'MillenniumCore.lean', 'ProjectedGapCertificates.lean', 'QuantumMeshStructural.lean', 'SU3.lean']
- only in doc: []

### FStopReindexWitness.lean
- actual: ['ProjectionWitnessCertificates.lean']
- doc: ['SubspaceReindexing.lean']
- only in actual: ['ProjectionWitnessCertificates.lean']
- only in doc: ['SubspaceReindexing.lean']

### GaugeCovariance.lean
- actual: ['SU3ActiveRankRepresentation.lean', 'SU3AdjointLemmas.lean', 'ThreeComponentGaugeExtension.lean']
- doc: ['SU3AdjointLemmas.lean', 'ThreeComponentGaugeExtension.lean']
- only in actual: ['SU3ActiveRankRepresentation.lean']
- only in doc: []

### GaussianFlowSurgery.lean
- actual: ['DirectedApproximation.lean', 'ProjectedGapCertificates.lean']
- doc: ['ActiveSectorHamiltonian.lean', 'Z3TernaryInvariant.lean']
- only in actual: ['DirectedApproximation.lean', 'ProjectedGapCertificates.lean']
- only in doc: ['ActiveSectorHamiltonian.lean', 'Z3TernaryInvariant.lean']

### GaussianFreeSupportProbe.lean
- actual: ['DouglasTier3Bridge.lean', 'GaussianFlowSurgery.lean', 'MassGapB4DVortexBridge.lean', 'SU3CompassAxiomHarness.lean']
- doc: ['GaussianFlowSurgery.lean', 'WightmanVacuumCyclic.lean']
- only in actual: ['DouglasTier3Bridge.lean', 'MassGapB4DVortexBridge.lean', 'SU3CompassAxiomHarness.lean']
- only in doc: ['WightmanVacuumCyclic.lean']

### KappaWeaveTopology.lean
- actual: []
- doc: ['TorusChart4D.lean']
- only in actual: []
- only in doc: ['TorusChart4D.lean']

### LGTBridge.lean
- actual: ['GaugeCovariance.lean', 'SU3AdjointLemmas.lean', 'ThreeComponentGaugeExtension.lean']
- doc: ['SU3FlavorLatticeMap.lean', 'YangMills.lean']
- only in actual: ['GaugeCovariance.lean', 'SU3AdjointLemmas.lean', 'ThreeComponentGaugeExtension.lean']
- only in doc: ['SU3FlavorLatticeMap.lean', 'YangMills.lean']

### MassGapB4DVortexBridge.lean
- actual: ['BridgeToClay.lean', 'Tier2HardenedBridge.lean', 'TorusPrimitives.lean']
- doc: ['MassGapBMethodologyBridge.lean', 'VortexTheoryConnector.lean']
- only in actual: ['BridgeToClay.lean', 'Tier2HardenedBridge.lean', 'TorusPrimitives.lean']
- only in doc: ['MassGapBMethodologyBridge.lean', 'VortexTheoryConnector.lean']

### MassGapBForwardChain.lean
- actual: ['ContinuumMassGapProgram.lean', 'MassGapBMethodologyBridge.lean']
- doc: ['MassGapB4DVortexBridge.lean']
- only in actual: ['ContinuumMassGapProgram.lean', 'MassGapBMethodologyBridge.lean']
- only in doc: ['MassGapB4DVortexBridge.lean']

### MassGapBMethodologyBridge.lean
- actual: ['DouglasTier1Bridge.lean', 'SpectralGapCertificates.lean', 'Z3TernaryInvariant.lean']
- doc: ['FStopReindexWitness.lean', 'OsterwalderSchraderCertificates.lean']
- only in actual: ['DouglasTier1Bridge.lean', 'SpectralGapCertificates.lean', 'Z3TernaryInvariant.lean']
- only in doc: ['FStopReindexWitness.lean', 'OsterwalderSchraderCertificates.lean']

### MassGapPackaging.lean
- actual: ['Quantum.lean']
- doc: ['ContinuumMassGapProgram.lean', 'SU3QuantumMeshBiasProbe.lean']
- only in actual: ['Quantum.lean']
- only in doc: ['ContinuumMassGapProgram.lean', 'SU3QuantumMeshBiasProbe.lean']

### MassGapTheorem.lean
- actual: ['Millennium.lean', 'ModelConstants.lean', 'ModelHamiltonian.lean', 'Quantum.lean', 'YangMills.lean']
- doc: ['MassGapPackaging.lean']
- only in actual: ['Millennium.lean', 'ModelConstants.lean', 'ModelHamiltonian.lean', 'Quantum.lean', 'YangMills.lean']
- only in doc: ['MassGapPackaging.lean']

### Millennium.lean
- actual: ['MillenniumCore.lean']
- doc: ['MassGapTheorem.lean']
- only in actual: ['MillenniumCore.lean']
- only in doc: ['MassGapTheorem.lean']

### ModelWitnessCertificates.lean
- actual: []
- doc: ['BridgeToClay.lean', 'FiniteSigmaConstants.lean']
- only in actual: []
- only in doc: ['BridgeToClay.lean', 'FiniteSigmaConstants.lean']

### OrthodoxBlowupFailure.lean
- actual: []
- doc: ['PointCloudBlowup.lean']
- only in actual: []
- only in doc: ['PointCloudBlowup.lean']

### OsterwalderSchraderCertificates.lean
- actual: ['DirectedLimitCertificates.lean']
- doc: ['OsterwalderSchraderReconstruction.lean']
- only in actual: ['DirectedLimitCertificates.lean']
- only in doc: ['OsterwalderSchraderReconstruction.lean']

### OsterwalderSchraderReconstruction.lean
- actual: ['BridgeToClay.lean', 'ClayLadderSteps.lean', 'DirectedApproximation.lean', 'GaussianFlowSurgery.lean', 'ProjectedGapCertificates.lean', 'WightmanVacuumCyclic.lean', 'YangMills.lean']
- doc: ['QuantumFoundations.lean']
- only in actual: ['BridgeToClay.lean', 'ClayLadderSteps.lean', 'DirectedApproximation.lean', 'GaussianFlowSurgery.lean', 'ProjectedGapCertificates.lean', 'WightmanVacuumCyclic.lean', 'YangMills.lean']
- only in doc: ['QuantumFoundations.lean']

### PeriodicWitnessReindexing.lean
- actual: ['FStopReindexWitness.lean']
- doc: ['SpectralGapCertificates.lean', 'TorusAddCircleBridge.lean']
- only in actual: ['FStopReindexWitness.lean']
- only in doc: ['SpectralGapCertificates.lean', 'TorusAddCircleBridge.lean']

### PointCloudBlowup.lean
- actual: ['ActiveSectorEquivalence.lean', 'DirectedApproximation.lean', 'PeriodicWitnessReindexing.lean']
- doc: ['DirectedApproximation.lean', 'TorusChart4D.lean']
- only in actual: ['ActiveSectorEquivalence.lean', 'PeriodicWitnessReindexing.lean']
- only in doc: ['TorusChart4D.lean']

### ProjectedGapCertificates.lean
- actual: ['ActiveSectorEquivalence.lean', 'ModelHamiltonian.lean', 'ModelWitnessCertificates.lean', 'SubspaceReindexing.lean']
- doc: ['ActiveSectorEquivalence.lean']
- only in actual: ['ModelHamiltonian.lean', 'ModelWitnessCertificates.lean', 'SubspaceReindexing.lean']
- only in doc: []

### ProjectionWitnessCertificates.lean
- actual: []
- doc: ['ProjectedGapCertificates.lean']
- only in actual: []
- only in doc: ['ProjectedGapCertificates.lean']

### Quantum.lean
- actual: ['QuantumFoundations.lean', 'QuantumWightman.lean']
- doc: ['QuantumFoundations.lean']
- only in actual: ['QuantumWightman.lean']
- only in doc: []

### QuantumInfinityHarness.lean
- actual: ['ActiveSectorEquivalence.lean', 'BridgeToClay.lean', 'ClayLadderSteps.lean', 'DirectedApproximation.lean', 'GaussianFlowSurgery.lean', 'ModelWitnessCertificates.lean', 'OsterwalderSchraderReconstruction.lean', 'ProjectedGapCertificates.lean', 'SubspaceReindexing.lean', 'WightmanVacuumCyclic.lean', 'YangMills.lean', 'Z3TernaryInvariant.lean']
- doc: ['QuantumWightman.lean', 'SpectralGapCertificates.lean']
- only in actual: ['ActiveSectorEquivalence.lean', 'BridgeToClay.lean', 'ClayLadderSteps.lean', 'DirectedApproximation.lean', 'GaussianFlowSurgery.lean', 'ModelWitnessCertificates.lean', 'OsterwalderSchraderReconstruction.lean', 'ProjectedGapCertificates.lean', 'SubspaceReindexing.lean', 'WightmanVacuumCyclic.lean', 'YangMills.lean', 'Z3TernaryInvariant.lean']
- only in doc: ['QuantumWightman.lean', 'SpectralGapCertificates.lean']

### QuantumMeshStructural.lean
- actual: []
- doc: ['ModelConstants.lean', 'Quantum.lean']
- only in actual: []
- only in doc: ['ModelConstants.lean', 'Quantum.lean']

### QuantumWightman.lean
- actual: ['QuantumFoundations.lean']
- doc: ['WightmanVacuumCyclic.lean']
- only in actual: ['QuantumFoundations.lean']
- only in doc: ['WightmanVacuumCyclic.lean']

### SU3.lean
- actual: []
- doc: ['ModelConstants.lean']
- only in actual: []
- only in doc: ['ModelConstants.lean']

### SU3ActiveRankRepresentation.lean
- actual: ['ActiveSectorEquivalence.lean', 'ActiveSectorHamiltonian.lean', 'Quantum.lean', 'SU3.lean', 'SU3AdjointLemmas.lean']
- doc: ['SU3AdjointLemmas.lean', 'SU3DiagonalTorusWeyl.lean']
- only in actual: ['ActiveSectorEquivalence.lean', 'ActiveSectorHamiltonian.lean', 'Quantum.lean', 'SU3.lean']
- only in doc: ['SU3DiagonalTorusWeyl.lean']

### SU3Bias.lean
- actual: ['ModelConstants.lean', 'QuantumMeshStructural.lean', 'SU3.lean']
- doc: ['SU3WeightBiasCompass.lean']
- only in actual: ['ModelConstants.lean', 'QuantumMeshStructural.lean', 'SU3.lean']
- only in doc: ['SU3WeightBiasCompass.lean']

### SU3DiagonalTorus.lean
- actual: ['SU3.lean', 'TorusPrimitives.lean']
- doc: ['SU3.lean']
- only in actual: ['TorusPrimitives.lean']
- only in doc: []

### SU3DiagonalTorusWeyl.lean
- actual: ['SU3DiagonalTorus.lean', 'TorusAddCircleBridge.lean']
- doc: ['SU3DiagonalTorus.lean']
- only in actual: ['TorusAddCircleBridge.lean']
- only in doc: []

### SU3FlavorLatticeMap.lean
- actual: ['SU3QuantumMeshBiasProbe.lean']
- doc: ['QuantumMeshStructural.lean', 'SU3.lean']
- only in actual: ['SU3QuantumMeshBiasProbe.lean']
- only in doc: ['QuantumMeshStructural.lean', 'SU3.lean']

### SU3QuantumMeshBiasProbe.lean
- actual: ['SU3WeightBiasCompass.lean']
- doc: ['LGTBridge.lean', 'SU3Bias.lean']
- only in actual: ['SU3WeightBiasCompass.lean']
- only in doc: ['LGTBridge.lean', 'SU3Bias.lean']

### SU3Simplicity.lean
- actual: ['SU3.lean', 'SU3AdjointLemmas.lean']
- doc: ['SU3.lean']
- only in actual: ['SU3AdjointLemmas.lean']
- only in doc: []

### SU3WeightBiasCompass.lean
- actual: ['SU3Bias.lean', 'SU3Weights.lean']
- doc: ['SU3Weights.lean']
- only in actual: ['SU3Bias.lean']
- only in doc: []

### SpectralGapCertificates.lean
- actual: ['DirectedLimitCertificates.lean']
- doc: ['DirectedLimitCertificates.lean', 'ProjectionWitnessCertificates.lean']
- only in actual: []
- only in doc: ['ProjectionWitnessCertificates.lean']

### ThreeComponentGaugeExtension.lean
- actual: ['SU3.lean', 'SU3AdjointLemmas.lean']
- doc: ['YangMills.lean']
- only in actual: ['SU3.lean', 'SU3AdjointLemmas.lean']
- only in doc: ['YangMills.lean']

### Tier2HardenedBridge.lean
- actual: ['MassGapBForwardChain.lean']
- doc: ['DouglasTier1Bridge.lean', 'OrthodoxBlowupFailure.lean']
- only in actual: ['MassGapBForwardChain.lean']
- only in doc: ['DouglasTier1Bridge.lean', 'OrthodoxBlowupFailure.lean']

### TorusAddCircleBridge.lean
- actual: ['TorusChart4D.lean']
- doc: ['TorusBranchInvariant.lean']
- only in actual: ['TorusChart4D.lean']
- only in doc: ['TorusBranchInvariant.lean']

### TorusBranchInvariant.lean
- actual: ['TorusChart4D.lean', 'Z3TernaryInvariant.lean']
- doc: ['BranchToSU3DiagonalCompat.lean', 'TorusChart4D.lean']
- only in actual: ['Z3TernaryInvariant.lean']
- only in doc: ['BranchToSU3DiagonalCompat.lean']

### TorusChart4D.lean
- actual: ['TorusPrimitives.lean']
- doc: ['YangMills.lean']
- only in actual: ['TorusPrimitives.lean']
- only in doc: ['YangMills.lean']

### VortexTheoryConnector.lean
- actual: ['ClayStandardRouteBridge.lean', 'MassGapB4DVortexBridge.lean', 'ProjectedGapCertificates.lean']
- doc: ['GaussianFlowSurgery.lean', 'KappaWeaveTopology.lean']
- only in actual: ['ClayStandardRouteBridge.lean', 'MassGapB4DVortexBridge.lean', 'ProjectedGapCertificates.lean']
- only in doc: ['GaussianFlowSurgery.lean', 'KappaWeaveTopology.lean']

### WightmanVacuumCyclic.lean
- actual: []
- doc: ['Quantum.lean']
- only in actual: []
- only in doc: ['Quantum.lean']

### YangMills.lean
- actual: ['ActiveSectorEquivalence.lean', 'ActiveSectorHamiltonian.lean', 'SU3.lean', 'SU3ActiveRankRepresentation.lean', 'SU3AdjointLemmas.lean']
- doc: ['QuantumWightman.lean', 'SU3.lean']
- only in actual: ['ActiveSectorEquivalence.lean', 'ActiveSectorHamiltonian.lean', 'SU3ActiveRankRepresentation.lean', 'SU3AdjointLemmas.lean']
- only in doc: ['QuantumWightman.lean']

### Z3TernaryInvariant.lean
- actual: ['DirectedApproximation.lean', 'OsterwalderSchraderReconstruction.lean']
- doc: ['KappaWeaveTopology.lean', 'SU3Simplicity.lean']
- only in actual: ['DirectedApproximation.lean', 'OsterwalderSchraderReconstruction.lean']
- only in doc: ['KappaWeaveTopology.lean', 'SU3Simplicity.lean']
