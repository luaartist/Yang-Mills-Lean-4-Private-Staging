# Endpoint Recipe Matrix (2026-05-17)

## Why This Exists
Unknown warning-connector count is expected. We treat connector creation as a bounded synthesis problem with explicit acceptance criteria, not trial-and-error expansion.

## Endpoint Contracts (Ground Truth)
- Millennium endpoint contract in [src/MillenniumCore.lean](src/MillenniumCore.lean#L172)
- Quantum theory bundle contract in [src/QuantumWightman.lean](src/QuantumWightman.lean#L132)
- Gauge-group class contract in [src/QuantumFoundations.lean](src/QuantumFoundations.lean#L89)

## Top-Down Recipe Slots (Must Be Filled)
1. Gauge-group witness slot
- Need: CompactSimpleGaugeGroup G instance + non-abelian/simple bridge usage
- Sources: [src/SU3.lean](src/SU3.lean#L829), [src/SU3Simplicity.lean](src/SU3Simplicity.lean#L771)
- Status: partial (proof exists; endpoint bridge not yet explicit)

2. Quantum witness slot
- Need: concrete QuantumYangMillsTheory G witness
- Source contract: [src/QuantumWightman.lean](src/QuantumWightman.lean#L132)
- Status: open

3. Mass-gap spectral slot
- Need: HasMassGapSpectrum witness + finite-mass spectrum bound
- Endpoint usage: [src/MillenniumCore.lean](src/MillenniumCore.lean#L48), [src/MillenniumCore.lean](src/MillenniumCore.lean#L108)
- Status: partial via finite-model route; continuum bridge open

4. Endpoint assembly slot
- Need: witness introduction theorem application
- Target theorem: [src/MillenniumCore.lean](src/MillenniumCore.lean#L198)
- Status: open

## Bottom-Up Recipe Inventory (Current)
- SU3 simplicity proof payload
  - theorem: [src/SU3Simplicity.lean](src/SU3Simplicity.lean#L670)
  - instance: [src/SU3Simplicity.lean](src/SU3Simplicity.lean#L771)
- SU3 model bridge points requiring simplicity assumptions
  - [src/SU3.lean](src/SU3.lean#L796)
  - [src/SU3.lean](src/SU3.lean#L813)
- Warning-to-coherence scaffolding (non-endpoint by itself)
  - [src/SU3SimplicityWarningConnector.lean](src/SU3SimplicityWarningConnector.lean)

## Connector Stop Rule (Non-Imaginary Criterion)
Add connectors only while one of these remains false:
1. Every endpoint contract slot has at least one typed witness candidate.
2. Every candidate witness has a checked path to Millennium assembly theorem.
3. Every warning connector maps to a concrete theorem edit candidate, not only metadata.

When all three are true, connector creation stops and proof assembly/refinement begins.

## Next Three Concrete Recipes
1. SU3 simplicity to SU3 bridge recipe
- Create explicit theorem bundle importing [src/SU3Simplicity.lean](src/SU3Simplicity.lean) and discharging one SU3 simplicity-dependent bridge in [src/SU3.lean](src/SU3.lean#L796).

2. SU3 bridge to Quantum witness recipe
- Define a minimal QuantumYangMillsTheory witness stub shape in a dedicated bridge file, backed by already-typed fields from [src/QuantumWightman.lean](src/QuantumWightman.lean#L132).

3. Quantum witness to Millennium assembly recipe
- Prove a local theorem that applies [src/MillenniumCore.lean](src/MillenniumCore.lean#L198) from the witness package, even if some fields remain marked as pending obligations.

## Local-First Policy
External repositories remain conversation/reference only unless promoted under local governance policy in [src/ConnectorInteroperabilityContract.lean](src/ConnectorInteroperabilityContract.lean).
