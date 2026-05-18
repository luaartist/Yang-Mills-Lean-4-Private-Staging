# SU3Simplicity Warning Interconnect Ledger - 2026-05-18

This folder holds two non-destructive clones of the protected warning document:

- `SU3Simplicity.lean.DONOTDELETE.baseline`: exact baseline clone. Do not edit.
- `SU3Simplicity.lean.DONOTDELETE.interconnect`: working clone for theorem slots,
  failed attempts, concessions, and endpoint discoveries.

The protected source remains untouched:

- `SU3Simplicity.lean.DONOTDELETE`

## Diff Commands

Use this to see only the theorem/rack insertions added to the working copy:

```bash
diff -u \
  .worktree-dirties/warning_interconnect_clones_2026-05-18/SU3Simplicity.lean.DONOTDELETE.baseline \
  .worktree-dirties/warning_interconnect_clones_2026-05-18/SU3Simplicity.lean.DONOTDELETE.interconnect
```

Use this to find all rack handles:

```bash
rg -n 'RACK-[A-Z]+-[0-9]{4}' .worktree-dirties/warning_interconnect_clones_2026-05-18
```

## Rack Status Vocabulary

- `connected`: verified and already attached to a concrete local artifact.
- `mapped`: classified and assigned to a Clay-facing route, but not yet a Lean theorem edge.
- `attempt`: a theorem/formulation is being tested.
- `conceded`: an attempted formulation was useful but failed and should stay as evidence.
- `endpoint-found`: the warning branch has a named downstream theorem target.
- `blocked`: the route needs a missing structure or theorem before continuing.

## Current Numbered Interconnection List

1. `RACK-BASELINE-0001` status `connected`:
   baseline clone was copied from `SU3Simplicity.lean.DONOTDELETE` and verified
   with `cmp -s` before any scaffold edits.

2. `RACK-INTERCONNECT-0001` status `connected`:
   working clone was copied from `SU3Simplicity.lean.DONOTDELETE` and verified
   with `cmp -s` before receiving rack scaffold text.

3. `RACK-SU3-0001` status `mapped`:
   Gell-Mann bracket warning family maps to the route
   `bracket table -> ideal propagation -> su(3) simplicity -> pure YM endpoint`.

4. `RACK-SU3-0002` status `mapped`:
   Cartan/root-plane projector warning family maps to the no-hidden-ideal-sector
   route through `ad2Vec`, `ad7Vec`, and projection lemmas.

5. `RACK-PCB-0001` status `mapped`:
   `PointCloudBlowup` warnings are fallback-sieve obligations only, not a main
   blowup proof claim.

6. `RACK-TORUS-0001` status `connected`:
   finite-torus boundary handling is connected to `FiniteTorusCanonical` through
   the explicit `0 < L` side condition and canonical site finset.

7. `RACK-MEASURE-0001` status `blocked`:
   product Haar measure over finite SU3 link fields remains an open structure-use
   obligation.

8. `RACK-PUZZLE-SU3-0001` status `connected`:
   `WarningPuzzleBench.bridge592PuzzleAttempt_connects_warning_branch` compiles
   a concrete path from the selected `SU3Simplicity` warning branch to its
   warning artifact and root-plane/ideal-propagation endpoint node.

9. `RACK-PUZZLE-PCB-0001` status `blocked-but-callable`:
   `WarningPuzzleBench.blowupScaleFallbackAttempt_is_blocked_but_callable`
   compiles the point-cloud fallback theorem surface while keeping the
   scale-dependence gap blocked instead of pretending it is solved.

10. `RACK-PUZZLE-FTL-0001` status `connected`:
   `WarningPuzzleBench.wilsonReceiverPuzzleAttempt_connects_bridge_import_surface`
   compiles the finite-lattice `WilsonActionReceiver` seam into the same
   `bridge-import-surface` obligation language as the warning bench, and proves
   the receiver exposes callable positive-time plaquette observables.  This is
   not Wilson reflection positivity; it is the receiver plug-in point.

## In-Line Theorem Slot Template

Insert blocks like this directly into the `.interconnect` clone between warning
lines when a formulation, attempt, concession, or endpoint should be tracked:

```text
[RACK-SU3-0001]
status: attempt
source-warning: src/YangMills/SU3Simplicity.lean:<line>:<col>
candidate-theorem:
  theorem name_or_statement_here
interconnects:
  local warning -> local lemma -> connector -> Clay-facing endpoint
endpoint:
  theorem_or_structure_target_here
result:
  connected | endpoint-found | conceded | blocked
notes:
  short reason this attempt is kept
[/RACK-SU3-0001]
```

The baseline clone should stay exact. The interconnect clone is the editable
artifact that carries these inserted theorem slots and can be diffed against the
baseline.