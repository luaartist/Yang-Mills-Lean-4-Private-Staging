# Wolfram Lean Chart

This is the Wolfram-side workbench for reasoning about the Lean module graph without pretending the final Clay path is already coherent.

Files:

- `LeanImportGraphLib.wl`: shared parser and graph utilities for `src/*.lean` imports and `Lean_Proof_Map.txt` drift.
- `LeanProofMapAudit.wl`: prints the machine-generated audit summary as JSON.
- `LeanMillenniumPathChart.wl`: prints the actual dependency closure of `Millennium.lean` and lists modules off that path.
- `LeanCohesionSeams.wl`: ranks broad or high-drift modules so refactor work can be staged instead of hand-waved.

Suggested commands:

```bash
wolframscript -file LeanProofMapAudit.wl
wolframscript -file LeanMillenniumPathChart.wl
wolframscript -file LeanCohesionSeams.wl
```

Interpretation:

- A green Lean build means the current roots compile.
- It does not mean every Lean file lies on the dependency path to `Millennium.lean`.
- `LeanMillenniumPathChart.wl` is the explicit check for that question.
- `LeanCohesionSeams.wl` is the prioritization tool for where to reconnect or split modules next.