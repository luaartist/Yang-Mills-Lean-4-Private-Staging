# torchlean4physics_REPO_PREP

## Project Purpose
torchlean4physics is a Lean 4 scaffold for solving the Yang-Mills existence and mass gap problem. It uses a checked finite-dimensional projected model and a staged continuum-lift program. Current status: `lake build` passes with finite-dimensional mass-gap certificates verified; continuum step is an explicit challenge obligation.

## Tech Stack
- **Language:** Lean 4
- **Build System:** Lake (Lean's package manager and build system)
- **Dependencies:** mathlib4, torchlean

## Code Style and Conventions
- Naming: UpperCamelCase for files and namespaces; lowerCamelCase for definitions; snake_case for local lemmas.
- Reserved suffixes: `*Constants`, `*Certificates`, `*Structural`, `*Witness`, `*Bridge`, `*Program`, `*Reconstruction`.
- See `PROOF_STATUS_CHART.md` for proof status and completion criteria.

## Rough Structure
- `src/`: Contains ~40+ modules (Base QFT, Finite data & certificates, projected-model scaffolding, Continuum lift & reconstruction, Exploratory program layer).
- `external_repos/`: Contains related math and physics projects.
- `lake-packages/`: Downloaded dependencies.

## Important Guidelines
- The continuum step is represented as explicit Lean obligation structures rather than completed Clay-level proofs.
- Make sure to review `ProofVerifier_Change_Writeup.md` before addressing outstanding architectural refactors (like removing downward Millennium imports or fixing torus-branch reverse imports).
