# After Task Completion

- When a task is completed, especially if it affects structural imports or architectural layers:
  1. Ensure you run `lake build` to verify there are no import cycles or broken proofs.
  2. Update `Lean_Proof_Map.txt` to reflect the new dependency structure.
  3. Validate that axiom/sorry surfaces remain quarantined and do not leak into canonical paths.
