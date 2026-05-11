# Research Artifact To Lean Obligation Map

This note maps the actual `Yang-Mills-Mass-Gap-B` research archive under
`/mnt/doscratch` onto the active Lean proof surface in this repo.

Source archive inspected:

- `/mnt/doscratch/Work/AMD_COMPETITION_MVP/vessel-production/Prologue/007_bridge_builder/Yang-Mills-Mass-Gap-B`
- Identical backup copy: `/mnt/doscratch/AMD_MI300_Drive_stored/workspace/vessel-production/Prologue/007_bridge_builder/Yang-Mills-Mass-Gap-B`

Inventory result: both copies contain 2,383 files, about 769 MB total. Extension
counts include 400 PDFs, 310 Markdown files, 202 JSON files, 141 TeX files,
140 Isabelle/HOL `.thy` files, 165 Wolfram `.wl` files, 148 PNG images, 36
Python scripts, 12 `.wls` scripts, 5 CSV files, and 4 Mathematica notebooks.

## Executive Summary

The archive is not empty. It contains several useful proof inputs:

- finite 729-state Hamiltonian/spectrum computations;
- finite H(Z/9Z) sector classification scripts;
- finite 22/707 active-sector arithmetic;
- prose and TeX outlining the continuum, Wightman, OS, clustering, and
  fiber-to-spacetime obligations;
- Isabelle/HOL skeletons and reconstructions that are useful as roadmap
  material.

But the archive is not already a completed formal proof. The strongest formal
artifacts are finite certificates and arithmetic/enumeration checks. The
continuum/QFT layer remains a set of obligations: construct the actual continuum
Yang-Mills QFT, prove reflection positivity and Wightman/OS hypotheses from
the construction, prove uniform spectral-gap survival through the continuum
limit, and connect the finite 729-state certificate to that continuum
Hamiltonian without assuming the conclusion.

This matches the active Lean repo state: finite-dimensional pieces are checked,
while the final Clay-facing endpoint is still a scaffold of named obligations
and bridge structures.

## Artifact Strength Levels

| Level | Meaning | Examples in archive | Lean treatment |
|---|---|---|---|
| Formal finite data | Explicit finite constants, enumerations, matrices, JSON outputs, scripts with deterministic calculations | `HAMILTONIAN_SPECTRUM.json`, `729_heisenberg_mapping_clean.py`, `z_sector_exclusion_theorem.tex` | Can be converted into Lean constants and finite theorems with `norm_num`/`native_decide` or imported generated certificates |
| Formal roadmap | Isabelle/HOL/TeX theorem skeletons, but with axioms, `sorry`, or assumed physical premises | `ISABELLE_FORMAL_SUBMISSION/Clay_Yang_Mills_Rigorous.thy`, `ISABELLE_RECONSTRUCTION/Layer_10_Millennium_Resolution.thy` | Useful for theorem names and proof decomposition, not a source of Lean proof terms |
| Analytic outline | Prose/TeX arguments citing Balaban, OS, Wightman, clustering, transfer matrix, continuum limits | `constructive_limits.tex`, `rigorous_continuum_limit.tex`, `exponential_clustering.tex`, `wightman_axioms.tex` | Translate into precise definitions and theorem statements, then prove or keep as explicit assumptions |
| Computational exploration | Wolfram/Python visualizations or numerical probes | `CMI_STANDARD_CONSTRUCTION.wl`, `CLUSTER_DECOMPOSITION_DEFENSE.wl`, figures | Useful evidence; formal only after exact outputs and hypotheses are captured in Lean |
| Presentation evidence | PDFs, figures, diagrams, screenshots, submission bundles | PNG/PDF artifacts, `main.pdf`, manuscript bundles | Communication material, not proof-bearing unless backed by scripts/data and formal statements |

## Key Findings From Actual Files

### 1. The main manuscript is explicitly scoped as a candidate mechanism

`main.tex` is important because it does not merely claim victory. Its abstract
states that the work should not be read as a rigorous constructive-QFT Clay
solution, but as a candidate mechanism linking discrete vacuum structure,
exceptional gauge symmetry, and QCD mass scales. That honesty should remain the
boundary unless the Lean endpoint is discharged without local axioms or open
obligation structures.

Lean landing zone:

- `src/Millennium.lean`
- `src/ContinuumMassGapProgram.lean`
- `src/MassGapPackaging.lean`

Required next theorem shape:

```lean
theorem clayMillennium_target_from_completed_construction
    {G : Type} [CompactSimpleGaugeGroup G] :
    YangMillsExistenceAndMassGap G := by
  -- no project axioms, no open obligation records, no placeholder witnesses
```

The repo does not have this theorem yet.

### 2. Finite spectral evidence is the strongest archive content

`CMI_STANDARD_CONSTRUCTION.wl` constructs a 729 by 729 Hamiltonian as a grid
Laplacian plus a constant diagonal potential. Its exported result is:

```json
{
  "Min_Bound": 2.5361333333333334e2,
  "Matrix_Trace": 1.887721200000006e5
}
```

This is strong finite evidence for a strictly positive finite lower bound,
but it is a finite Hamiltonian certificate, not a continuum QFT mass-gap proof.

Current Lean landing zone:

- `src/ProjectedGapCertificates.lean`
- `src/ActiveSectorHamiltonian.lean`
- `src/ModelWitnessCertificates.lean`
- `src/FiniteSigmaConstants.lean`

Important mismatch to resolve:

- The external Wolfram bound is about `253.613333...`.
- The current Lean finite projected Hamiltonian uses `active_mass_gap = 2.7`.
- The `tphBasisComputedGapWitness` is about `0.399178...`.

These may be different unit systems or different finite witnesses, but Lean
needs an explicit scale map before they can be treated as the same certificate.

Required next theorem shape:

```lean
structure ExternalHamiltonianSpectrumCertificate where
  minBound : Rat
  matrixTrace : Rat
  minBound_pos : 0 < minBound
  scale_to_active_mass_gap : -- explicit unit/normalization relation
    True
```

The placeholder above should be replaced by the actual rational normalization
statement after deciding the unit convention.

### 3. H(Z/9Z) sector classification maps cleanly to finite Lean work

`729_heisenberg_mapping_clean.py` and `z_sector_exclusion_theorem.tex` classify
the 729 Heisenberg elements into X-Y, Z, and balanced sectors, with a Z-sector
stability ceiling of `125/192 * 100% = 65.104%`. The script-level classification
is finite and should be recoverable in Lean by exhaustive enumeration over
`Fin 9 x Fin 9 x Fin 9`.

Current Lean landing zone:

- `src/ProjectionWitnessCertificates.lean`
- `src/SubspaceReindexing.lean`
- `src/ActiveSectorEquivalence.lean`
- `src/ActiveSectorHamiltonian.lean`

Existing Lean already proves useful finite facts such as:

- total states = 729;
- period-33 active/vacuum-excluded active count = 22;
- stillness count = 707;
- raw mod-33 active count = 23, preventing an accidental off-by-one collapse.

Required next theorem shapes:

```lean
def HZ9ZElement := Fin 9 x Fin 9 x Fin 9

def zSector (p : HZ9ZElement) : Prop :=
  -- exact integer version of |z| > sqrt (x^2 + y^2), avoiding floats
  True

theorem zSector_card_eq_183 :
    (Finset.univ.filter zSector).card = 183 := by
  native_decide

theorem zSector_stability_ceiling :
    forall p, zSector p -> stabilityNumerator p <= 125 := by
  native_decide
```

This is one of the most realistic near-term proof conversions from the archive.

### 4. Isabelle/HOL files are roadmaps, not final formal evidence

The `.thy` corpus is useful, but a scan found the following formal-strength
markers across Isabelle files:

- `axiomatization`: 51 occurrences;
- `sorry`/`SORRY`: 24 occurrences;
- `oops`: 3 occurrences;
- `theorem`: 174 occurrences;
- `lemma`: 912 occurrences;
- `assumes`: 704 occurrences.

Example: `ISABELLE_FORMAL_SUBMISSION/Clay_Yang_Mills_Rigorous.thy` declares
Hilbert positivity, vacuum energy, OS positivity, and the topological rigidity
bound as axioms. Its main theorem then uses those axioms and still contains
two `sorry` arithmetic steps.

Example: `ISABELLE_RECONSTRUCTION/Layer_10_Millennium_Resolution.thy` proves a
boolean `clay_institute_criteria_satisfied`, but it depends on earlier layer
definitions and axiomatized empirical/alignment data. It is not the same as a
constructive QFT existence proof on R^4.

Lean landing zone:

- Use these files to design theorem names and decomposition.
- Do not import their claims as trusted facts.

Required next action:

- For each Isabelle theorem that matters, classify it as one of:
  finite arithmetic, finite enumeration, analytic theorem, physical assumption,
  or endpoint packaging.
- Only port finite arithmetic/enumeration first.

### 5. Wightman and OS files identify the right obligations but do not discharge them

`wightman_axioms.tex`, `constructive_limits.tex`, `exponential_clustering.tex`,
and `four_necessary_conditions.tex` identify the right QFT obligations:

- Hilbert space with Poincare representation;
- positive energy;
- vacuum uniqueness/cyclicity;
- locality/microcausality;
- clustering;
- OS reflection positivity;
- continuum limit;
- Gauss-law projection from fiber to physical states.

Current Lean landing zone:

- `src/QuantumWightman.lean`
- `src/OsterwalderSchraderReconstruction.lean`
- `src/QuantumInfinityHarness.lean`
- `src/DirectedApproximation.lean`
- `src/GaussianFlowSurgery.lean`

Important active-state warning:

- `src/QuantumWightman.lean` defines a serious `WightmanAxioms` class requiring
  real data: Poincare group/action, Hamiltonian positivity, vacuum cyclicity,
  locality, and spectrum properties.
- Some current reconstruction witnesses still have parity predicates like
  `.holds : Prop := True`. Those are scaffolding markers. They prove that a
  witness was supplied, not the analytic theorem itself.

Required next theorem shapes:

```lean
structure ReflectionPositivityWitness where
  theta : TestFunctional -> TestFunctional
  form : TestFunctional -> Real
  reflection_positive : forall f, supportedPositiveTime f -> 0 <= form (theta f)

structure ContinuumYangMillsConstruction (G : Type) [CompactGaugeGroup G] where
  qft : QuantumYangMillsTheory G
  os_reconstruction : -- actual OS reconstruction data, not True
    True
```

The `True` placeholders above mark where the actual definitions must be chosen.

### 6. Continuum limit files are outlines, not enough for the endpoint

`rigorous_continuum_limit.tex` and `constructive_limits.tex` cite standard
ideas: Wilson action, Balaban RG bounds, Symanzik expansion, transfer matrix
positivity, and volume/infinite-volume limits. These are the correct topics.

However, the TeX files mostly state proof strategies or proof sketches. In one
place, `sobolev_controls.tex` explicitly says a fully rigorous implementation
of the 4D Yang-Mills bounds remains outside the scope of the work.

Current Lean landing zone:

- `src/DirectedApproximation.lean`
- `src/SpectralGapCertificates.lean`
- `src/DirectedLimitCertificates.lean`
- `src/ContinuumMassGapProgram.lean`

Existing Lean state:

- `natDirectedApproximationSystem` has real theorems that spacing tends to zero
  and volume tends to infinity.
- But its state spaces are still `EuclideanSpace R (Fin 729)`, not a genuine
  lattice gauge field family over R^4.
- `ClayStepECompatibility` has booleans for `gauge_fixed`,
  `reflection_positive`, `euclidean_invariant`, etc.; this is useful as a
  checklist, but it is not a derived continuum construction.

Required next theorem shapes:

```lean
structure LatticeYangMillsApproximation (G : Type) where
  index : Type
  lattice : index -> Type
  linkVariableSpace : index -> Type
  wilsonAction : forall n, linkVariableSpace n -> Real
  transferMatrix : forall n, -- operator on gauge-invariant finite-volume space
    True
  reflection_positive : forall n, -- Wilson action reflection positivity
    True
  spacing_tends_to_zero : True
  volume_tends_to_infinity : True

structure UniformGapSurvival where
  gap_n : Nat -> Real
  gap_pos : forall n, 0 < gap_n n
  uniform_lower_bound : exists delta, 0 < delta /\ forall n, delta <= gap_n n
  continuum_limit_gap : True
```

Again, `True` marks places where exact mathlib-compatible definitions are still
needed, not intended proof content.

### 7. SU(3) proof route is separate from the 729 finite archive

The archive contains SU(3), SU(2), E6, and H(Z/9Z) language. The active Lean
SU(3) blocker is narrower and more classical:

- prove `LieAlgebra.IsSimple R su3ImageInSl`, or identify `su3ImageInSl` with
  a standard simple real form;
- construct the bridge from connected normal subgroups of SU(3) to Lie ideals;
- reflect Lie ideal bottom/top back to subgroup bottom/top;
- eliminate the local axiom `SU3Assumptions.no_normal_subgroups`.

Current Lean landing zone:

- `src/SU3.lean`
- `src/SU3AdjointLemmas.lean`
- `src/SU3ActiveRankRepresentation.lean`

Recent Lean progress already provides:

- concrete `su3LieSubalgebra`;
- `slComplexLieSubalgebra`;
- `su3ImageInSl`;
- `antiHermitianRealFormInSl` alias;
- Lie equivalence between the concrete model and its image;
- two-way simplicity transport between model and image.

Required next theorem shapes:

```lean
theorem isSimple_su3ImageInSl :
    LieAlgebra.IsSimple R su3ImageInSl := by
  -- classify Lie ideals of the anti-Hermitian real form directly,
  -- or transport from a standard simple presentation.

def su3ConnectedNormalSubgroupBridge :
    SU3Assumptions.ConnectedNormalSubgroupSimpleLieAlgebraBridge
      SU3LieAlgebraModel :=
  -- construct lieIdealOf and reflection lemmas
  sorry
```

No artifact in `Yang-Mills-Mass-Gap-B` directly discharges this classical Lean
SU(3) blocker yet.

## Prioritized Conversion Plan

### P0: Preserve the current repo state

There are active uncommitted edits in the Lean repo, including continuum endpoint
interfaces, reconstruction witness changes, the SU3 real-form bridge, and the
status chart. Before large conversions, make a local checkpoint so the current
state remains inspectable.

Suggested checkpoint message:

```text
Checkpoint continuum endpoint and SU3 real-form bridge
```

### P1: Convert finite H(Z/9Z) enumerations first

This is the cleanest path from the archive to Lean.

Targets:

- Z-sector count = 183;
- X-Y sector count = 242;
- balanced sector count = 304;
- Z-sector stability ceiling = 125/192;
- threshold exclusion at 68.47% in rational/integer form;
- relation to existing 22/707 active-sector theorem surface.

These can likely be proved by `native_decide` over finite types.

### P2: Import the finite Hamiltonian spectrum as an audited certificate

Convert `HAMILTONIAN_SPECTRUM.json` into exact rational constants. Do not identify
it with `active_mass_gap` until the unit/scale bridge is explicit.

Targets:

- `wolframMinBound = 25361333333333334 / 100000000000000` or another exact
  chosen rational representation;
- positivity theorem;
- trace theorem;
- scale relation theorem after unit convention is fixed.

### P3: Make the continuum obligations less forgiving

Do not let `.holds := True` stand as final proof predicates for Wightman or OS
claims. Replace them gradually with data-bearing predicates, or mark them as
parity/scaffold only in names.

Targets:

- reflection positivity predicate with a real form;
- clustering predicate with constants `C > 0`, `m > 0`;
- covariance predicate against an actual group action;
- microcausality predicate tied to operator supports;
- vacuum cyclicity proof for the actual local algebra, not a universal endomorph
  shortcut.

### P4: Build the real continuum/lattice family

The current `natDirectedApproximationSystem` proves spacing and volume behavior,
but not for Wilson lattice gauge fields. The archive points to Wilson action,
transfer matrix, and Balaban bounds. The Lean route needs those as structures
with exact theorem premises.

Targets:

- lattice index and spacing/volume system;
- finite-volume gauge-invariant Hilbert/state space;
- Wilson action and transfer matrix;
- reflection positivity for the Wilson action;
- uniform lower bound that survives `a -> 0`, `L -> infinity`.

### P5: Finish the SU(3) local axiom independently

This is a classical Lie theory task and should proceed independently of the
mass-gap numerics.

Target:

- eliminate `SU3Assumptions.no_normal_subgroups` by proving the connected-normal
  subgroup theorem from the concrete `su(3)` Lie algebra route.

## Bottom Line

The archive gives a meaningful evidence stack and several conversion targets.
The best immediate use is not to claim the proof is done, but to mine the archive
for finite certificates and explicit obligation statements, then move those into
Lean in strength order:

1. finite enumeration theorems;
2. finite matrix/spectral certificates;
3. exact scale/unit bridges;
4. data-bearing OS/Wightman predicates;
5. real lattice/continuum construction;
6. final endpoint proof with no project-local axioms or open obligation records.

That path uses the research folder seriously while keeping the formal boundary
honest.