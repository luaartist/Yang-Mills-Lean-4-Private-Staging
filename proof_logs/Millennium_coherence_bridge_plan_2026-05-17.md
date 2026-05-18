# Millennium Coherence Bridge Plan (2026-05-17)

## Current Fact Pattern

- `lake build` is green.
- `src/SU3Simplicity.lean` has warnings but no errors.
- Millennium dependency closure is currently:
  - `Millennium.lean`
  - `MillenniumCore.lean`
  - `Quantum.lean`
  - `QuantumFoundations.lean`
  - `QuantumWightman.lean`
- `src/SU3Simplicity.lean` is not in the Millennium closure.

## Important Distinction

- Tactics such as `simp`, `ring`, `field_simp` are local proof scripts.
- They do not become reusable cross-file objects.
- Reusable cross-file coherence comes from theorem/lemma statements and imports.

## How Warnings Can Be Used as Fuel (Without Breaking)

1. Use warning hotspots to identify unstable proof blocks in `src/SU3Simplicity.lean`.
2. Extract stable, named lemmas from those blocks with domain meaning.
3. Export those lemmas through bridge modules that are imported by Millennium/Quantum path files.
4. Keep each micro-change validated by immediate `lake build`.

## Proposed Bridge Layers

1. `src/SU3ToMillenniumBridge.lean`
- Imports `SU3Simplicity` and `MillenniumCore`.
- Re-exports minimal theorem interfaces needed by Millennium-side assumptions.

2. `src/SU3ToQuantumBridge.lean`
- Imports `SU3Simplicity` and `Quantum` stack.
- Adds theorem aliases/interfaces to avoid direct dependence on tactic-heavy proofs.

3. `src/CoherenceIndex.lean`
- Central index of bridge imports to make dependency intent explicit.

## Acceptance Criteria

- Every bridge file compiles with zero errors.
- Millennium closure includes at least one SU3 bridge module.
- No bulk warning deletions; only micro-edits with immediate rebuild.
- Existing theorem names in `SU3Simplicity` remain stable unless replaced by explicit aliases.

## Next Micro-Step

- Keep warning cleanup local and minimal.
- Start bridge-first integration by adding `src/SU3ToMillenniumBridge.lean` skeleton with imports and TODO theorem signatures.
