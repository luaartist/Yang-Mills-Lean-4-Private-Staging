# Torus Reflection Positivity Audit - 2026-05-18

Purpose: record the read-only proof-verifier pass for the next Clay-facing seam:

```text
finite torus lattice -> lattice reflection positivity -> transfer positivity
  -> OS reconstruction -> Wightman QFT -> spectral gap endpoint
```

No Lean source files were edited for this audit.

## Current Status

The project is not at a Clay proof claim.  It is at a checked scaffold with
real anchors and now-sharp missing witnesses.

Checked anchors:

- `src/YangMills/SU3Simplicity.lean` proves `su3_is_simple` and installs the
  `LieAlgebra.IsSimple` instance for `SU3LieAlgebraModel`.
- `src/YangMills/ContinuumMassGapProgram.lean` exposes the backward endpoint
  checklist through `BackwardEndpointObligations`.
- `src/YangMills/DynamicFluxClayBridge.lean` exposes the preferred
  `DynamicFluxToPureClayProofVessel`.
- `src/YangMills/PureYangMillsConstructionObligations.lean` exposes pure-YM
  construction obligations and a point-cloud fallback audit.

Current open load-bearing witnesses:

- construction of a concrete `QuantumYangMillsTheory`;
- OS and Wightman obligations for that QFT;
- spectral upgrade from transported quadratic gap to `HasMassGapSpectrum`;
- finite mass-spectrum bound;
- pure-YM semantics: no matter representations, pure gauge action source,
  local curvature operator semantics, short-distance prediction pinned to pure
  YM, and reflection-positive OS construction.

## Reflection Positivity Seam

The torus/reflection-positivity seam is the strongest next route because it
matches the image-level proof story and the current endpoint architecture.

Required theorem chain:

1. finite torus lattice `T^4(L)` with periodic boundary conditions;
2. Euclidean time reflection and positive-time half-space observables;
3. lattice reflection positivity for the Wilson action;
4. transfer matrix factorization `T = K^* K`;
5. OS reconstruction handoff;
6. Wightman QFT witness;
7. spectral gap and finite mass-spectrum endpoint witnesses.

## What Exists

Local repository:

- `src/YangMills/OsterwalderSchraderCertificates.lean` has a
  `ReflectionPositivityAxiom` with fields for `theta`, positive-time subspace,
  and the inequality `0 <= inner R (theta F) F`.  The operator is currently
  carried as data, not constructed from a lattice reflection.
- `src/YangMills/DirectedLimitCertificates.lean` has Boolean/propositional
  reflection-positivity stability surfaces across folds.
- `src/YangMills/DouglasTheoremTransport.lean` has Jentzsch/transfer-spectral
  transport surfaces, including a `T_positivity_improving` hypothesis.
- `src/YangMills/Z3TernaryInvariant.lean` and `src/YangMills/LGTBridge.lean`
  build successfully and provide existing discrete lattice/action surfaces.

External repository reference:

- `external_repos/OSreconstruction-1-main/OSReconstruction/Wightman/Reconstruction/SchwingerOS.lean`
  contains an honest positive-time Borchers-sequence layer,
  `PositiveTimeBorchersSequence`, OS tensor admissibility, and time-reflection
  lemmas.

Mathlib measure support:

- `MeasureTheory.Measure.prod` exists for binary product measures.
- `MeasureTheory.FiniteMeasure.prod` and `MeasureTheory.ProbabilityMeasure.prod`
  exist for finite/probability measure products.
- A finite four-torus product type such as
  `Fin 10 × Fin 10 × Fin 10 × Fin 10` checks directly.

## Non-Destructive Checks Run

```text
lake build Z3TernaryInvariant LGTBridge
```

Result: pass.

```text
grep -n "T_positivity_improving\|positivity.improving\|Jentzsch\|transfer" \
  src/YangMills/DouglasTheoremTransport.lean \
  src/YangMills/ClayStandardRouteBridge.lean \
  src/YangMills/ContinuumMassGapProgram.lean
```

Result: `JentzschApplicationData.T_positivity_improving` and related transfer
surfaces exist, but the positivity-improving property is still a carried input.

```text
grep -A 18 -n "structure ReflectionPositivityAxiom" \
  src/YangMills/OsterwalderSchraderCertificates.lean
```

Result: reflection positivity is represented by a `theta` operator and a
positive-time subspace with the positivity inequality, but `theta` is not yet
constructed from Euclidean time reflection.

```text
find external_repos/OSreconstruction-1-main -name "*.lean" \
  -exec grep -Hn "reflection\|theta\|Reflection\|OS" {} \;
```

Result: external OS reconstruction code contains `timeReflectionN`,
`PositiveTimeBorchersSequence`, and OS reflection-positivity infrastructure.

Lean stdin probe:

```lean
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
#check MeasureTheory.Measure.prod
#check MeasureTheory.Measure.prod_prod
#check MeasureTheory.FiniteMeasure.prod
#check MeasureTheory.ProbabilityMeasure.prod
#check Fin 10 × Fin 10 × Fin 10 × Fin 10
```

Result: all checks passed.  The initially guessed name
`MeasureTheory.Measure.pi` is not available in this Mathlib snapshot; use
binary product-measure APIs or existing volume/product-measure lemmas instead.

## Blockers To Make Explicit

Do not gloss over these as "standard":

- construct Euclidean time reflection on the chosen finite torus lattice;
- lift reflection to test functions or lattice observables;
- define the positive-time half-space algebra and closure under required
  operations;
- define the Wilson lattice action on periodic links;
- prove lattice reflection positivity for that action;
- construct the transfer matrix and prove `T = K^* K`;
- prove positivity improving or isolate the exact stronger assumption needed by
  Jentzsch;
- prove a uniform lower bound on finite-volume gaps before taking any continuum
  limit;
- connect the OS reconstruction result to the concrete `QuantumYangMillsTheory`
  fields, not merely to a generic Wightman record.

## Proposed Next Lean Test Shapes

These are theorem-shape tests, not claims that the physics is solved.

```lean
structure FiniteTorus4 (L : Nat) where
  vertex : Type := Fin L × Fin L × Fin L × Fin L

structure TimeReflectionData (L : Nat) where
  thetaVertex : (Fin L × Fin L × Fin L × Fin L) ->
    (Fin L × Fin L × Fin L × Fin L)
  theta_involutive : Function.Involutive thetaVertex

structure LatticeHalfSpaceObservableData (L : Nat) where
  Observable : Type
  theta : Observable -> Observable
  positiveTime : Set Observable
  reflectionQuadratic : Observable -> Real

structure LatticeReflectionPositivityCertificate (L : Nat) where
  data : LatticeHalfSpaceObservableData L
  reflection_positive :
    forall F, F in data.positiveTime -> 0 <= data.reflectionQuadratic F

structure TransferFactorizationCertificate (L : Nat) where
  State : Type
  T : State -> State
  K : State -> State
  factorization : Prop -- refine once operator API is chosen
  positivity_from_factorization : Prop
```

The first practical Lean module should avoid path-integral measure complexity
until the finite torus/time-reflection/half-space vocabulary compiles.  Once the
vocabulary is stable, connect it to `ReflectionPositivityAxiom` and only then to
OS reconstruction.

## Recommendation

Next progress should be a small theorem-facing module for finite torus time
reflection and half-space observables.  It should not claim the Wilson action
reflection positivity theorem yet.  Its job is to make the image-level geometry
available to Lean:

```text
T^4(L), x0 = 0 plane, positive-time side, theta, theta^2 = id,
half-space observable carrier, and a carrier-to-ReflectionPositivityAxiom adapter.
```

That is the cleanest non-vacuous next step toward the Clay route.

## Implemented Step: Finite Torus Reflection Vocabulary

Implemented in `src/YangMills/FiniteTorusReflection.lean` and registered in
`lakefile.lean`.

This module now provides:

- `FiniteTorus4 L`, modelled as periodic coordinates `(ZMod L)^4`;
- `euclideanTimeReflection`, reflecting the time coordinate by negation;
- `euclideanTimeReflection_involutive`, proving `theta^2 = id`;
- `reflectionPlane`, the `x_0 = 0` reflection plane;
- `euclideanTimeReflection_fixed_on_plane` and
  `euclideanTimeReflection_mem_plane`;
- `LatticeHalfSpaceObservableData`, carrying a chosen positive region, support
  semantics, an observable reflection map, and a soundness condition for the
  positive-time subspace;
- `LatticeReflectionPositivityCertificate`, the theorem-facing certificate for
  `0 <= inner R (theta F) F` on the chosen positive-time subspace;
- `LatticeReflectionPositivityCertificate.toReflectionPositivityAxiom`, the
  adapter into the existing OS `ReflectionPositivityAxiom`;
- `TransferFactorizationShape`, a conservative data shape for a later
  `T = K^* K` proof without claiming that factorization yet.

Validation:

```text
lake env lean src/YangMills/FiniteTorusReflection.lean
lake build FiniteTorusReflection
lake build
```

All passed.  The full build still has pre-existing warnings in older modules,
including `SU3Simplicity.lean` and `PointCloudBlowup.lean`, but no new errors
from the finite-torus reflection seam.

## Implemented Step: Positive-Time Region And Support Closure

Implemented in `src/YangMills/PositiveTimeRegion.lean` and registered in
`lakefile.lean`.

This module hardens the receiver side of lattice reflection positivity before
any Wilson-action theorem is attempted.  Because the finite torus uses periodic
`ZMod L` coordinates, it does not pretend there is a canonical global time
order.  Instead, it carries a chosen cut explicitly.

It now provides:

- `PositiveTimeCut L`, with positive and negative regions plus proofs that
  Euclidean time reflection maps each side into the other;
- `reflectedRegion`, the image of a region under finite-torus time reflection;
- `nonzeroTimeRegion` and `nonzeroTimeCut`, a conservative explicit first cut
  convention for off-plane time slices;
- `ObservableSupportRules`, recording the support behavior needed for zero,
  addition, and scalar multiplication;
- `SupportedIn` and closure lemmas for zero, addition, and scalar multiples;
- `PositiveTimeObservable` and matching closure lemmas;
- `PositiveTimeCut.reflection_maps_positive_support`, proving reflected
  positive support lands in the chosen negative side;
- `ObservableReflectionSupportRules.theta_maps_positive_to_negative`, the
  observable-level support transport theorem;
- `toLatticeHalfSpaceObservableData`, connecting the positive-time support
  predicate back to `FiniteTorusReflection.LatticeHalfSpaceObservableData`.

Validation:

```text
lake env lean src/YangMills/PositiveTimeRegion.lean
lake build PositiveTimeRegion
lake build
```

All passed.  This is still not a Wilson-action reflection-positivity theorem;
it is the Lean vocabulary and support algebra needed before that theorem can be
stated without hiding its assumptions.

## Proof-Debt Scorecard Before Finite Links

Raw broad grep over `src/YangMills` for `sorry|axiom` found 62 occurrences,
including comments and strings.  A refined live-looking pass found 5 `axiom`
keyword lines and 4 `sorry` word hits.  The actual active `sorry`s are the two
known point-cloud fallback placeholders in `PointCloudBlowup.lean`; the active
named axioms are concentrated in the older SU3/blowup bridge surfaces.

This scorecard was intentionally run before adding Wilson finite-link geometry
so the next module would not silently increase proof debt.

## Implemented Step: Finite Lattice Links And Wilson Geometry

Implemented in `src/YangMills/FiniteLatticeLinks.lean` and registered in
`lakefile.lean`.

Search tags added in the module: `YM-FINITE-LINKS`,
`YM-WILSON-PLAQUETTE`, `YM-PRODUCT-HAAR-OBLIGATION`, `YM-RP-RECEIVER`.

This module now provides:

- `LatticeDirection`, the four coordinate directions;
- `shift` and `backshift` on `FiniteTorus4 L`;
- `LatticeLink L`, an oriented nearest-neighbor edge;
- `LinkField L := LatticeLink L -> SU3`, the SU(3)-valued link field;
- `Plaquette L`, a basepoint plus ordered coordinate-direction pair;
- `plaquetteHolonomy`, the ordered SU(3) product around a coordinate square;
- `plaquetteTrace` and `wilsonPlaquetteTerm`, using the concrete SU3
  fundamental matrix trace;
- `wilsonActionOn`, a finite Wilson action over an explicitly supplied
  `Finset (FiniteTorus4 L)` and ordered direction pairs;
- `LinkFieldMeasureData`, a correctly typed product-Haar measure obligation as
  data rather than a new Lean `axiom`;
- `FiniteWilsonGeometry`, packaging finite sites, beta, a link field, and the
  measure-data placeholder;
- `WilsonActionReceiver`, the interface by which `PositiveTimeRegion` can
  consume positive-time Wilson plaquette observables;
- `linkField_trace_input_available`, showing the local LGT trace mirror agrees
  with the concrete SU3 matrix trace on link variables.

Important boundary: the Wilson action sums over an explicit finite site set
instead of relying on an unconditional `Fintype (FiniteTorus4 L)`.  This avoids
pretending that `ZMod 0` is a finite cyclic torus in the current Lean API.  A
later theorem layer can add the explicit positivity condition on `L` and choose
the canonical full-site finset.

Validation:

```text
lake env lean src/YangMills/FiniteTorusReflection.lean
lake env lean src/YangMills/PositiveTimeRegion.lean
lake env lean src/YangMills/FiniteLatticeLinks.lean
lake build FiniteLatticeLinks
lake build
```

All passed.  The full build still reports the pre-existing `SU3Simplicity.lean`
lint warnings and the two known `PointCloudBlowup.lean` `sorry` declarations;
`FiniteLatticeLinks.lean` adds no new `sorry` or `axiom` debt.

## Implemented Step: Canonical Positive-Length Torus Site Set

Implemented in `src/YangMills/FiniteTorusCanonical.lean` and registered in
`lakefile.lean`.

Search tags added in the module: `YM-FINITE-TORUS-CANONICAL`,
`YM-LPOS-SIDE-CONDITION`, `YM-CANONICAL-SITE-FINSET`,
`YM-WILSON-CANONICAL-ACTION`.

This module closes the side condition exposed by `FiniteLatticeLinks`: a
canonical full-site finite set is available only after carrying an explicit
positive-length witness `0 < L`.  It deliberately does not install a global
`Fintype (FiniteTorus4 L)` instance.

It now provides:

- `finiteTorus4EquivTuple`, the coordinate equivalence between `FiniteTorus4 L`
  and the product of four `ZMod L` coordinates;
- `fintypeFiniteTorus4`, a reducible local `Fintype` builder from `0 < L`;
- `canonicalSiteFinset`, the canonical full-site finite set;
- `mem_canonicalSiteFinset` and `canonicalSiteFinset_coe_eq_univ`, proving the
  canonical site set covers every torus site;
- `FiniteLattice L`, packaging `0 < L`, a site finite set, and coverage;
- `FiniteLattice.canonical`, the full-site positive-length finite lattice;
- `FiniteLattice.wilsonAction` and `canonicalWilsonAction`, feeding the
  canonical site set into `FiniteLatticeLinks.wilsonActionOn`;
- `CanonicalFiniteWilsonGeometry.toFiniteWilsonGeometry`, connecting the
  canonical package back to the finite Wilson geometry receiver.

Validation:

```text
lake env lean src/YangMills/FiniteTorusCanonical.lean
lake build FiniteTorusCanonical
lake build
```

All passed.  The user-ran full `lake build` completed successfully with 8439
jobs.  The remaining warnings are the pre-existing `PointCloudBlowup.lean`
unused-variable/two-`sorry` warnings and the older `SU3Simplicity.lean` linter
warnings; the finite-torus canonical seam adds no new `sorry` or `axiom` debt.

This is still not Wilson-action reflection positivity; it is the canonical
finite-volume site enumeration needed before that theorem can be stated without
hiding the `L = 0` boundary.