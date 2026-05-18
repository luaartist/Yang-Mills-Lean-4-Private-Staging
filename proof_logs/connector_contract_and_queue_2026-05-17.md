# Connector Contract And Queue (2026-05-17)

## Interpretation
- Not every Lean file must import Millennium or Quantum directly.
- Every theorem intended for final Clay endpoint must lie on at least one proven dependency chain into the endpoint modules.
- Exploratory/probe modules may remain off-path if explicitly labeled non-endpoint.

## Endpoint Targets
- Millennium.lean
- MillenniumCore.lean
- Quantum.lean

## Current Totals
- total_files: 66
- source_candidates: 28
- sources_with_any_chain: 14
- sources_missing_some_targets: 27

## Triage Queue (missing targets)
1. SU3.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
2. SU3AdjointLemmas.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
3. SU3Bias.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
4. SU3DiagonalTorus.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
5. SU3DiagonalTorusWeyl.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
6. SU3FlavorLatticeMap.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
7. SU3QuantumMeshBiasProbe.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
8. SU3Simplicity.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
9. SU3WeightBiasCompass.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
10. SU3Weights.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
11. ThreeComponentGaugeExtension.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
12. TorusAddCircleBridge.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
13. TorusChart4D.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
14. TorusPrimitives.lean: missing [Millennium.lean, MillenniumCore.lean, Quantum.lean] | reachable [(none)] | next=promote_bridge
15. BranchToSU3DiagonalCompat.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
16. BridgeToClay.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
17. ClayLadderSteps.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
18. GaugeCovariance.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
19. MassGapPackaging.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
20. SU3ActiveRankRepresentation.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
21. SU3CompassAxiomHarness.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
22. TorusBranchInvariant.lean: missing [Millennium.lean, MillenniumCore.lean] | reachable [Quantum.lean] | next=promote_bridge
23. ClayStandardRouteBridge.lean: missing [Millennium.lean] | reachable [MillenniumCore.lean, Quantum.lean] | next=promote_bridge
24. ContinuumMassGapProgram.lean: missing [Millennium.lean] | reachable [MillenniumCore.lean, Quantum.lean] | next=promote_bridge
25. MassGapB4DVortexBridge.lean: missing [Millennium.lean] | reachable [MillenniumCore.lean, Quantum.lean] | next=promote_bridge
26. MassGapBForwardChain.lean: missing [Millennium.lean] | reachable [MillenniumCore.lean, Quantum.lean] | next=promote_bridge
27. MassGapBMethodologyBridge.lean: missing [Millennium.lean] | reachable [MillenniumCore.lean, Quantum.lean] | next=promote_bridge

## Connection Policy
1. Core theorem providers (SU3, Torus, Gauge, MassGap) need at least one bridge into target closure.
2. Bridge files should expose compact interface lemmas, not tactic-heavy proofs.
3. Do not add imports just to force graph connectivity; add semantically justified bridge statements.
4. Keep dual tracking per file: intended endpoint role + actual reachable targets.

## Next Three Bridge Candidates
- SU3.lean -> add/extend bridge module with endpoint-facing lemmas and import path to MillenniumCore/Quantum
- SU3AdjointLemmas.lean -> add/extend bridge module with endpoint-facing lemmas and import path to MillenniumCore/Quantum
- SU3Bias.lean -> add/extend bridge module with endpoint-facing lemmas and import path to MillenniumCore/Quantum
