# Lean Connector Dual Tracking Report

## Summary
- Total files: 66
- Source candidates: 28
- Connector candidates: 14
- Sources with any chain: 14
- Sources missing some targets: 27
- Targets: Millennium.lean, MillenniumCore.lean, Quantum.lean

## Dual Tracking Rows
- BranchToSU3DiagonalCompat.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- BridgeToClay.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- ClayLadderSteps.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- ClayStandardRouteBridge.lean: has_chain=True, reachable=['MillenniumCore.lean', 'Quantum.lean'], missing=['Millennium.lean'], next=promote_bridge
- ContinuumMassGapProgram.lean: has_chain=True, reachable=['MillenniumCore.lean', 'Quantum.lean'], missing=['Millennium.lean'], next=promote_bridge
- GaugeCovariance.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- MassGapB4DVortexBridge.lean: has_chain=True, reachable=['MillenniumCore.lean', 'Quantum.lean'], missing=['Millennium.lean'], next=promote_bridge
- MassGapBForwardChain.lean: has_chain=True, reachable=['MillenniumCore.lean', 'Quantum.lean'], missing=['Millennium.lean'], next=promote_bridge
- MassGapBMethodologyBridge.lean: has_chain=True, reachable=['MillenniumCore.lean', 'Quantum.lean'], missing=['Millennium.lean'], next=promote_bridge
- MassGapPackaging.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- MassGapTheorem.lean: has_chain=True, reachable=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], missing=[], next=stabilize_api
- SU3.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3ActiveRankRepresentation.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- SU3AdjointLemmas.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3Bias.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3CompassAxiomHarness.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- SU3DiagonalTorus.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3DiagonalTorusWeyl.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3FlavorLatticeMap.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3QuantumMeshBiasProbe.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3Simplicity.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3WeightBiasCompass.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- SU3Weights.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- ThreeComponentGaugeExtension.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- TorusAddCircleBridge.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- TorusBranchInvariant.lean: has_chain=True, reachable=['Quantum.lean'], missing=['Millennium.lean', 'MillenniumCore.lean'], next=promote_bridge
- TorusChart4D.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge
- TorusPrimitives.lean: has_chain=False, reachable=[], missing=['Millennium.lean', 'MillenniumCore.lean', 'Quantum.lean'], next=promote_bridge

## Connector Rank (Top 15)
- BridgeToClay.lean: path_frequency=5, named_connector=True
- ContinuumMassGapProgram.lean: path_frequency=5, named_connector=True
- MillenniumCore.lean: path_frequency=4, named_connector=True
- MassGapBForwardChain.lean: path_frequency=3, named_connector=False
- Tier2HardenedBridge.lean: path_frequency=3, named_connector=True
- DouglasTier1Bridge.lean: path_frequency=2, named_connector=True
- OsterwalderSchraderReconstruction.lean: path_frequency=2, named_connector=False
- Z3TernaryInvariant.lean: path_frequency=2, named_connector=False
- Millennium.lean: path_frequency=1, named_connector=False
- QuantumInfinityHarness.lean: path_frequency=1, named_connector=False
- SU3ActiveRankRepresentation.lean: path_frequency=1, named_connector=False
- TorusBranchInvariant.lean: path_frequency=1, named_connector=False
