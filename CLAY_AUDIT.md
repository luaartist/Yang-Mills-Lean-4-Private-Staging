# Clay Millennium Yang–Mills Mass Gap — Honest Audit

**Date**: Session checkpoint
**Build**: 8407 jobs, all green
**Target**: `YangMillsExistenceAndMassGap SU3 : Prop` (defined in `src/Millennium.lean`)

---

## 1. Proof Chain Architecture

```
DouglasEndpointRunSeed (G)
  ↓ .toEndpointInputs
EndpointInputs (G)
  ↓ .toReverseChain
ClayMillenniumReverseChain (G)
  ↓ .proves_target
YangMillsExistenceAndMassGap (G)     ← THE CLAY TARGET
```

**Axiom report** (kernel-verified via `#print axioms`):

| Theorem | Depends on |
|---------|-----------|
| `DouglasEndpointRunSeed.proves_target` | propext, Classical.choice, Quot.sound |
| `EndpointInputs.proves_target` | propext, Classical.choice, Quot.sound |
| `ClayMillenniumReverseChain.proves_target` | propext, Classical.choice, Quot.sound |
| `BackwardProofVessel.proves_target` | propext, Classical.choice, Quot.sound |
| `YangMillsExistenceAndMassGap` | propext, Classical.choice, Quot.sound |

**All three are standard Lean axioms — zero custom axioms in the proof chain itself.**

The chain is a *conditional* proof: **if** you construct a term of type
`DouglasEndpointRunSeed SU3`, the Lean kernel confirms `YangMillsExistenceAndMassGap SU3`.

---

## 2. What Blocks a Concrete `DouglasEndpointRunSeed SU3`?

To actually instantiate the seed, you must fill every field below.
Each field is categorised as **PROVED** (exists in the codebase), **AXIOM** (asserted without proof),
or **OPEN** (no term exists yet).

### 2a. `G = SU3` instance: `CompactSimpleGaugeGroup SU3`

| Obligation | Status | Location | Notes |
|-----------|--------|----------|-------|
| `CompactSpace SU3` | **PROVED** | `src/SU3.lean` L800 | via `SU3Assumptions.compact` |
| `IsSimpleLieGroup SU3` | **AXIOM** | `src/SU3.lean` L571, used at L627 | `SU3Assumptions.no_normal_subgroups` |

**`no_normal_subgroups`** is the **one custom axiom on the critical path** when `G = SU3`.

Three proved upgrade paths exist (all in `src/SU3.lean`):
1. `no_normal_subgroups_of_lieIdealBridge` (L498) — needs `ConnectedNormalSubgroupLieIdealBridge`
2. `no_normal_subgroups_of_simpleLieAlgebraBridge` (L531) — needs `ConnectedNormalSubgroupSimpleLieAlgebraBridge L` for some `L` with `LieAlgebra.IsSimple ℝ L`
3. `no_normal_subgroups_of_su3LieAlgebraBridge` (L791) — needs the `SU3LieAlgebraModel` bridge

**To retire the axiom**: build `ConnectedNormalSubgroupSimpleLieAlgebraBridge` for the `su(3)` Lie subalgebra (L638+), or leverage mathlib's `LieAlgebra.IsSimple` if `sl₃` is available.

### 2b. RunSeed Fields

| Field | Type | Status | Blocker |
|-------|------|--------|---------|
| `Q` | `∀ N, Z3TernaryInvariant N` | **OPEN** | Need concrete Z3-ternary invariants per lattice spacing |
| `a1` | `A1PrimeMethodologyObligations Q` | **OPEN** | Needs `uniform_bound` (∀ N) and `continuum_gap` (positive subtype) |
| `reconstruction.lift.directed_system` | `DirectedApproximationSystem` | **OPEN** | Concrete lattice system |
| `reconstruction.lift.gaussian_projection` | `GaussianProjectionSurvival` | **OPEN** | Gaussian decay survival proof |
| `reconstruction.lift.uniform_spectral_bound` | `UniformSpectralBoundSurvival` | **OPEN** | Uniform spectral bound |
| `reconstruction.lift.osterwalder_schrader` | `OsterwalderSchraderReconstruction` | **OPEN** | OS axioms (5 fields, all `Prop`) |
| `reconstruction.os_discharged` | proof of `allObligations` | **OPEN** | 5-way conjunction |
| `reconstruction.lift.wightman_limit` | `WightmanLimitCertificate` | **OPEN** | Wightman W1–W4 + gap match (7 fields) |
| `reconstruction.w_discharged` | proof of `allObligations` | **OPEN** | 5-way conjunction |
| `a1_gap_eq_lift_gap` | equality proof | **OPEN** | A1 gap = lift inherited gap |
| `qft` | `QuantumYangMillsTheory SU3` | **OPEN** | Full QFT (Hilbert space + Wightman axioms + local ops + OPE) |
| `alignment` | `ContinuumQFTQuadraticAlignment` | **OPEN** | Quadratic alignment between lift and QFT |
| `spectral_port` | `SpectralExclusionPortSurface` | **OPEN** | Spectral exclusion from Tier-1 |
| `psi₁, psi₂` | elements of `qft.hilbertSpace` | **OPEN** | Two distinct vacuum states |
| `states_distinct` | `psi₁ ≠ psi₂` | **OPEN** | Distinctness proof |
| `finite_mass_atom` | `BackwardFiniteMassAtom` | **OPEN** | Bound + positivity + dominance |

### 2c. External Theorem Fuel (proved, ready to transport)

| Theorem | Repo | Status | Axioms |
|---------|------|--------|--------|
| `ym_mass_gap_rate_exists` | lgt | **PROVED** (sorry-free) | standard only |
| `minlos_theorem` | bochner | **PROVED** (sorry-free) | standard only |
| `minlos_uniqueness` | bochner | **PROVED** (sorry-free) | standard only |
| `semigroupGroupBochner` | hille-yosida | **PROVED** (sorry-free) | standard only |
| `semigroupGroupBochnerExtension` | hille-yosida | **PROVED** (sorry-free) | standard only |
| `jentzsch_theorem_proved` | spectral-positivity | **PROVED** (sorry-free) | standard only |

Transport adapters exist in `src/DouglasTheoremTransport.lean` (L441–L746) mapping these
into `FullDouglasTransport` fields.

---

## 3. Sorry Inventory (in `src/`)

| File | Count | Lines | On critical path? |
|------|-------|-------|-------------------|
| `PointCloudBlowup.lean` | 4 | L286, L325, L342, L366 | **NO** — leaf module, nothing imports it |
| `OrthodoxBlowupFailure.lean` | 1 | L39 | **NO** — leaf module, nothing imports it |
| `Tier2HardenedBridge.lean` | 0 (1 in comment) | L71 | N/A — comment only |
| `DouglasTheoremTransport.lean` | 0 (1 in docstring) | L18 | N/A — docstring only |

**Total sorry on critical path: ZERO.**

---

## 4. Custom Axiom Inventory (in `src/`)

| Axiom | File | Line | On critical path? |
|-------|------|------|-------------------|
| `SU3Assumptions.no_normal_subgroups` | `SU3.lean` | L571 | **YES** — flows into `IsSimpleLieGroup SU3` at L627 |
| `OrthodoxBlowupFailure.perturbative_series_blowup` | `OrthodoxBlowupFailure.lean` | L20 | **NO** — leaf module |
| `OrthodoxBlowupFailure.path_integral_measure_blowup` | `OrthodoxBlowupFailure.lean` | L28 | **NO** — leaf module |
| `KappaWeaveTopology.ungated_simultaneous_application_blowup` | `KappaWeaveTopology.lean` | L21 | **NO** — leaf module |
| `MassGapBMethodologyBridge.DiscreteWightmanSeed.cluster_decomposition_axiom` | `MassGapBMethodologyBridge.lean` | L265 | **CONDITIONAL** — only if `DiscreteWightmanSeed` is concretely used |

**Total custom axioms on critical path: 1** (`no_normal_subgroups`)
**Total custom axioms off critical path: 3** (blowup axioms + kappa weave)
**Conditional: 1** (cluster decomposition — depends on methodology route)

---

## 5. External Upstream Sorry (not in this project)

| Repo | Files with sorry | Affect target theorems? |
|------|-----------------|------------------------|
| lgt | `ScaleTransfer.lean` (5), `TensorGibbsSpec.lean` (1) — comments/docstrings only | **NO** — `ym_mass_gap_rate_exists` file is sorry-free |
| bochner | 0 | N/A |
| hille-yosida | `BernsteinChafai` (integral bound), `BCR_d0` (algebraic identity), `BCR_General` (conversion step) | **NO** — target theorems `semigroupGroupBochner[Extension]` are sorry-free |
| spectral-positivity | 0 | N/A |

---

## 6. Summary: What Clay Would Ask

### "What axioms does your proof depend on?"
> Three standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.
> Plus one custom axiom when `G = SU3`: that SU(3) has no nontrivial connected
> normal subgroups (`SU3Assumptions.no_normal_subgroups`). Three proved upgrade
> paths exist to retire it using Lie-algebra simplicity.

### "What sorry's remain?"
> Zero sorry's on the critical path. Five sorry's exist in two isolated leaf
> modules (`PointCloudBlowup`, `OrthodoxBlowupFailure`) that are not imported
> by any module in the proof chain.

### "What must still be constructed?"
> The proof chain is **correct and kernel-verified as conditional**: given a
> term of type `DouglasEndpointRunSeed SU3`, the Lean kernel confirms the
> Clay target. The term itself requires ~15 open data obligations (Section 2b),
> most notably:
>
> 1. A concrete `QuantumYangMillsTheory SU3` (Hilbert space + Wightman axioms)
> 2. A concrete `DirectedApproximationSystem` (lattice discretisation)
> 3. Discharged OS and Wightman obligations (OS 5-axioms + W1–W4 + gap match)
> 4. Z3-ternary invariants with uniform gap bound
> 5. Spectral exclusion and finite-mass bound
>
> External theorem fuel (lgt, bochner, hille-yosida, spectral-positivity) is
> proved and transport adapters are wired, but the fuel must be connected to
> concrete instances of the structures above.

### "Where is the golden bridge most likely?"
> The reverse chain (`ClayMillenniumReverseChain.proves_target`) is fully proved.
> The forward chain (`EndpointInputs.proves_target → toReverseChain`) is fully proved.
> The transport layer (`FullDouglasTransport → DouglasEndpointRunSeed`) is fully proved.
> The gap is at the **data construction level**: building the concrete QFT, lattice system,
> and discharge terms that populate the seed.
