# Warning-To-Clay Obligation Map - 2026-05-18

Purpose: preserve build warnings as non-destructive proof-navigation handles,
not as a cleanup queue.  The goal is to map each warning family to the theorem
surfaces and Mathlib structures it should eventually connect to on the route to
a Clay-level Yang-Mills proof.

Current build state recorded from the user-ran validation:

```text
lake build
Build completed successfully (8439 jobs).
```

Remaining warning families in the successful build:

- `PointCloudBlowup.lean`: two unused-variable warnings and two known `sorry`
  declarations in the point-cloud fallback sieve.
- `SU3Simplicity.lean`: local linter warnings from concrete matrix/bracket
  proof scripts, mostly unused simp arguments, no-op tactics, unreachable
  tactics, and sequencing-style warnings.

## Core Rule

Do not erase or silence a warning merely because it is noisy.  First classify
what it means for the proof route:

1. **Bridge handle**: a warning site points to a theorem surface that should
   connect to the Clay chain.
2. **Structure-use deficit**: the proof compiles by brute force, but it should
   eventually call a higher-level Mathlib or local structure.
3. **Fallback-sieve debt**: the warning belongs to a diagnostic route that is
   not the main proof path but can detect hidden drift.
4. **Local proof-script surplus**: the warning is tactical residue.  It may be
   cleaned only after the corresponding bridge handle has been recorded and a
   targeted build stays green.

This keeps the warnings as a map of deadspots and dormant arms without forcing
fake coupling into the theorem graph.

## Existing Connector Anchors

The repository already contains the first formal warning connector surfaces:

- `src/YangMills/WarningExchangeConnector.lean`
  - `WarningClass`
  - `ProofObligation`
  - `exchange`
  - `WarningExchangeArtifact`
  - `MixtureExpertCompatibilityDerivation`
  - `EndpointWarningExchangeConnector`
- `src/YangMills/SU3SimplicityWarningConnector.lean`
  - warning-site descriptors for selected `SU3Simplicity` warnings;
  - bridge objects from warning sites to proof-obligation artifacts;
  - coherence theorems proving those warning sites are connected to local
    stabilization and bridge/import-surface obligations.

These are the right shape.  The next work should extend them by adding more
warning sites and stronger downstream destinations, not by deleting warnings
from the source file.

## Warning Family Map

### W2C-SU3-001: Gell-Mann Matrix Local Computation Warnings

Representative sites:

- `SU3Simplicity.lean`, `gellMannMatrix_conjTranspose`
- bracket lemmas such as `bracket_iGellMann_5_0`,
  `bracket_iGellMann_3_0`, `bracket_iGellMann_6_0`,
  `bracket_iGellMann_4_0`, `bracket_iGellMann_5_3`,
  `bracket_iGellMann_1_0`

Observed warning classes:

- unused simp arguments such as `Matrix.mul_apply`, `Fin.sum_univ_three`,
  `Submodule.coe_smul_of_tower`;
- no-op or unreachable `ring` tails;
- occasional sequencing-style warnings.

Interpretation:

- These are mostly local proof-script surplus, not mathematical falsehoods.
- They mark where the current proof uses brute-force matrix arithmetic instead
  of a higher-level structural route.

Clay-facing bridge target:

```text
concrete SU3 matrix bracket table
  -> ideal propagation in su(3)
  -> LieAlgebra.IsSimple for SU3LieAlgebraModel
  -> CompactSimpleGaugeGroup SU3 / pure gauge group endpoint
  -> YangMillsExistenceAndMassGap SU3 target surface
```

Mathlib/local structures that should be explicitly called downstream:

- `Matrix.specialUnitaryGroup`
- `LieIdeal`
- `LieSubalgebra`
- `LieAlgebra.IsSimple`
- `Submodule`
- `FiniteDimensional`
- local `SU3LieAlgebraModel`
- local `SU3.adjointAction` and `SU3AdjointLemmas`

Action rule:

- Do not remove the warning branch wholesale.
- Add connector records for warning hotspots before any cleanup.
- If a proof is later refactored, replace brute-force closers with named
  structural lemmas only one hotspot at a time.

### W2C-SU3-002: Cartan/Root-Plane Projection Warnings

Representative sites:

- `ad2_sum`
- `ad7_sum`
- `ad2_project_01`
- `project_34_from_vec`
- `project_56_from_vec`
- `ideal_contains_nonzero_01_combo`
- `ideal_contains_nonzero_34_combo`
- `ideal_contains_nonzero_56_combo`
- `ideal_contains_nonzero_27_combo`

Interpretation:

- These warnings are more valuable than ordinary tactic noise because the
  anchor lemmas are the local replacement for a root-decomposition proof.
- They expose the intended decomposition into the `i lambda_0/i lambda_1`,
  `i lambda_3/i lambda_4`, `i lambda_5/i lambda_6`, and Cartan planes.

Clay-facing bridge target:

```text
Cartan/root-plane projector lemmas
  -> every nonzero ideal reaches i lambda_0
  -> full Gell-Mann basis propagation
  -> su(3) simplicity
  -> no hidden gauge-ideal sector in the pure YM endpoint
```

Mathlib/local structures that should be explicitly called downstream:

- `LieModule` / bracket action where available;
- `LieIdeal.lie_mem`;
- `Submodule.smul_mem`, `Submodule.add_mem`;
- `Basis` or a future local Gell-Mann basis record;
- `LinearMap` or local coordinate-projection maps for `ad2Vec` and `ad7Vec`.

Action rule:

- Treat the warnings as render handles for the root-plane story.
- Do not collapse them into anonymous `simp` cleanup until the root-plane
  connector is explicit.

### W2C-PCB-001: Point-Cloud Blowup Fallback Warnings

Representative sites:

- `PointCloudBlowup.lean`, unused variable `scale` in `nonCollapse`
- `PointCloudBlowup.lean`, unused variable `seq` in `blowupLimit`
- `PointCloudBlowup.lean`, two known `sorry` declarations

Interpretation:

- This is not the main Clay proof path.
- It is a fallback sieve for hidden perturbation, residue, or gap-scale drift.
- The unused variables identify missing semantic dependence in the fallback
  model: the current placeholder does not really use scale or limiting sequence
  data.

Clay-facing bridge target:

```text
point-cloud diagnostic / perturbation sieve
  -> gap-residue or drift detector
  -> fallback audit record
  -> protects the main torus/OS route from untracked perturbative leakage
```

Mathlib/local structures that should be explicitly called downstream:

- `Finset`
- finite sums over diagnostics;
- local `PerturbationSieveInput` and fallback audit structures;
- eventual measure/entropy structures only after the discrete operator is
  actually defined.

Action rule:

- Do not promote this path into a blowup proof claim.
- Preserve it as a diagnostic branch.
- Any future fix must make `scale` and `seq` semantically active or explicitly
  move the placeholder into a named obligation record.

## Mathlib Structure-Use Map

The concern is valid: green builds alone do not prove that the proof is using
the right structures.  The route should track not only imports, but actual
structure calls.

Current finite-torus seam already uses these structures as carriers:

- `ZMod` for periodic coordinates;
- `Finset` for explicit finite site sets;
- `Fintype` under the explicit `0 < L` side condition;
- `MeasureTheory.MeasureSpace` as a named product-Haar obligation field;
- `InnerProductSpace` in the OS reflection-positivity adapter;
- local `ReflectionPositivityAxiom` from the OS certificate layer.

Still-open structure calls that must become real, not decorative:

- product Haar measure over finite SU3 link fields;
- finite-volume Wilson Gibbs measure or action-weighted expectation;
- positive-time observable algebra;
- reflection operator on link-field observables;
- transfer operator and `T = K* K` factorization;
- positivity-improving/Jentzsch hypotheses;
- OS reconstruction data attached to a concrete pure Yang-Mills theory;
- Wightman fields attached to the same pure-gauge construction.

## Render-Proof Handles

For an eventual rendered proof explanation, each handle should answer four
questions:

1. What local warning/deadspot did it come from?
2. Which theorem or structure does it anchor?
3. Which Clay-level obligation does it feed?
4. Is it load-bearing, fallback-only, or local proof-script residue?

Initial handles:

| Handle | Source | Anchor | Clay-facing role | Load status |
| --- | --- | --- | --- | --- |
| `W2C-SU3-001` | Gell-Mann bracket warnings | bracket table | SU3 simplicity/group endpoint | load-bearing algebra support |
| `W2C-SU3-002` | Cartan/root projector warnings | `ad2Vec`, `ad7Vec`, projector lemmas | no hidden ideal sector | load-bearing algebra support |
| `W2C-PCB-001` | point-cloud fallback warnings | perturbation sieve placeholders | drift detector | fallback-only |
| `W2C-TORUS-001` | `ZMod 0` Fintype boundary | `FiniteTorusCanonical` | finite-volume Wilson action domain | load-bearing lattice support |
| `W2C-MEASURE-001` | product Haar obligation | `LinkFieldMeasureData` | lattice path measure/expectation | load-bearing, still open |

## Next Non-Destructive Steps

1. Extend `SU3SimplicityWarningConnector.lean` with site descriptors for the
   major hotspot families from the baseline log, not just one line cluster.
2. Add a small connector for `PointCloudBlowup` warnings that classifies them as
   fallback-sieve obligations rather than main-route theorem claims.
3. Add a structure-use audit table for the finite-torus seam:
   import used, structure called, theorem target, remaining obligation.
4. Only after a connector exists for a warning hotspot, consider local proof
   simplification.  If simplification reduces warnings and `lake build` stays
   green, record it as a stabilization step.  If it does not feed a connector,
   leave it alone.

## Answer To The Design Question

Yes: the warning branch can be preserved and extended into the Clay proof route
without erasing it.  The safe way is to treat warnings as typed provenance:
they become handles, obligation records, and connector edges.  Some will become
load-bearing bridge handles; some will remain fallback-only; some will be local
proof-script residue.  What we must not do is silently delete all warnings and
call the build cleaner.  That would remove the map of where the proof is still
depending on brittle local arithmetic or placeholder diagnostics.