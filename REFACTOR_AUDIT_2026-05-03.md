# Refactor Audit (2026-05-03)

## Scope
This audit records local-only refactoring in the `torchlean4physics` clone. No repository push/recreation workflow is assumed.

## Completed Work
- Removed nonessential provenance/noise wording and path-heavy hints from the harness evidence layer in `src/QuantumInfinityHarness.lean` by redacting path fields to neutral references.
- Removed unused decorative constants from `src/QuantumInfinityHarness.lean`:
  - `QuantumShotBound`
  - `Frame152_Deviation`
- Neutralized one branding-style constant description in `src/ModelConstants.lean`.
- Tightened build-guidance language in `src/README_ARCHITECTURE.lean` to avoid implying expected `sorry` usage.

## Public Naming Cleanup
- Renamed 729-branded top-level theorem names in `src/MassGapTheorem.lean`:
  - `MassGap_729_ActiveSubspace` -> `MassGap_ActiveSubspace`
  - `MassGap_729_PhysicalSubspace` -> `MassGap_PhysicalSubspace`
  - `MassGap_729_PhysicalHamiltonian` -> `MassGap_PhysicalHamiltonian`
  - `MassGap_729_Flavor` -> `MassGap_FlavorProjected`

## Staged Dimension Abstraction (Low-Risk)
- Added generic state alias in `src/QuantumMeshStructural.lean`:
  - `State (n : Nat) := Fin n -> Real`
- Kept concrete aliases and specialization for existing proofs (`State729`, `Layer0Whitebox`) to avoid destabilizing the witness core.
- Added `heisenberg_loop_factor_for` in `src/ModelConstants.lean`, with `heisenberg_loop_factor` specialized to current finite dimension.

## Intentional Non-Changes
- Kept concrete `729` where it is structurally part of checked finite witnesses and theorem signatures.
- Did not execute high-risk Phase D generalization of the projection witness core.

## Deferred (Phase D Gate)
Still deferred for explicit approval:
- `src/ProjectionWitnessCertificates.lean`
- `src/FStopReindexWitness.lean`
- `src/FStopHamiltonianWitness.lean`
- `src/FStopPermutationEquivalence.lean`

Reason: these files rely heavily on concrete arithmetic/cardinality proofs (`native_decide`/`norm_num`) tied to dimension 729.

## Validation Plan
- Module-level Lean checks on touched files.
- Full `lake build`.
- Final whitespace/diff hygiene check (`git diff --check`).
