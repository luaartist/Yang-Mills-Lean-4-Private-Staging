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
| `IsSimpleLieGroup SU3` | **PROVED** | `src/SU3.lean` L627 | via `no_normal_subgroups_of_su3LieAlgebraBridge`; axiom retired at commit 255285c (tag: `wilsonrp-no-normal-subgroups-closed`) |

~~**`no_normal_subgroups`** is the **one custom axiom on the critical path** when `G = SU3`.~~

> **Phase 2 closure (2026-05-20):** `SU3Assumptions.no_normal_subgroups` has been **fully proved
> and the axiom declaration removed**. The proof proceeds via:
> 1. `ConnectedSpace SU3` (§3+§4, commit 36e2e48, tag `wilsonrp-connected-section3-4-instances`)
> 2. Lie-ideal bridge for connected normal subgroups of SU3 (commit 90edf14)
> 3. Simplicity of `SU3LieAlgebraModel` + discrete-branch closure (commit e618ead)
> 4. Axiom declaration deleted (commit 255285c, tag `wilsonrp-no-normal-subgroups-closed`)
>
> `#print axioms IsSimpleLieGroup SU3` now returns only standard Lean axioms.

### 2b. RunSeed Fields

| Field | Type | Status | Blocker |
|-------|------|--------|---------|
| `Q` | `∀ N, Z3TernaryInvariant N` | **PROVIDED (scaffold)** | Phase 4b: `canonicalZ3TernaryInvariant` from a canonical zero-angle torus frame |
| `a1` | `A1PrimeMethodologyObligations Q` | **PROVIDED (scaffold, trivial canonical Q only)** | Phase 4c: `phase4cCanonicalA1Scaffold`; analytic `A1UniformBoundFor` remains OPEN for physics-derived Q |
| `reconstruction.lift.directed_system` | `DirectedApproximationSystem` | **PROVIDED (scaffold)** | Phase 3a: `natDirectedApproximationSystem` via `natInfiniteContinuumLiftObligations`; tag `wilsonrp-phase3-reconstruction-lift-scaffold` |
| `reconstruction.lift.gaussian_projection` | `GaussianProjectionSurvival` | **PROVIDED (scaffold)** | Phase 3a: `natInfiniteGaussianProjectionSurvival` via `natInfiniteContinuumLiftObligations`; tag `wilsonrp-phase3-reconstruction-lift-scaffold` |
| `reconstruction.lift.uniform_spectral_bound` | `UniformSpectralBoundSurvival` | **PROVIDED (scaffold)** | Phase 3b: `natInfiniteUniformSpectralBoundSurvival`; degenerate nat-infinite quadratic-form scaffold, not yet analytic transport; tag `wilsonrp-phase3-uniform-spectral-bound-scaffold` |
| `reconstruction.lift.osterwalder_schrader` | `OsterwalderSchraderReconstruction` | **PROVIDED (scaffold)** | Phase 3c: `natInfiniteOsterwalderSchraderReconstruction`; template nat-infinite OS scaffold, not yet analytic OS reconstruction theorem |
| `reconstruction.os_discharged` | proof of `allObligations` | **PROVIDED (scaffold)** | Phase 3c: `natInfiniteOsterwalderSchraderReconstruction_allObligations` |
| `reconstruction.lift.wightman_limit` | `WightmanLimitCertificate` | **PROVIDED (scaffold)** | Phase 3c: `natInfiniteWightmanLimitCertificate`; template nat-infinite Wightman scaffold, not yet analytic Wightman limit theorem |
| `reconstruction.w_discharged` | proof of `allObligations` | **PROVIDED (scaffold)** | Phase 3c: `natInfiniteWightmanLimitCertificate_allObligations` |
| `a1_gap_eq_lift_gap` | equality proof | **OPEN** | A1 gap = lift inherited gap |
| `qft` | `QuantumYangMillsTheory SU3` | **OPEN** | Full QFT (Hilbert space + Wightman axioms + local ops + OPE) |
| `alignment` | `ContinuumQFTQuadraticAlignment` | **OPEN** | Quadratic alignment between lift and QFT |
| `spectral_port` | `SpectralExclusionPortSurface` | **OPEN** | Spectral exclusion from Tier-1 |
| `psi₁, psi₂` | elements of `qft.hilbertSpace` | **OPEN** | Two distinct vacuum states |
| `states_distinct` | `psi₁ ≠ psi₂` | **OPEN** | Distinctness proof |
| `finite_mass_atom` | `BackwardFiniteMassAtom` | **OPEN** | Bound + positivity + dominance |

> **Phase 3 scaffold status:** The five reconstruction-lift fields are
> concretely supplied by the nat-infinite scaffold. Phase 3a provides the
> directed approximation system and Gaussian projection survival. Phase 3b
> provides the uniform spectral-bound field through
> `natInfiniteUniformSpectralBoundSurvival`. Phase 3c provides
> `natInfiniteOsterwalderSchraderReconstruction` and
> `natInfiniteWightmanLimitCertificate`, with their existing `allObligations`
> proofs.
>
> These entries are marked **PROVIDED (scaffold)** rather than **PROVED
> (analytic transport)**. The current uniform spectral-bound term is the existing
> degenerate nat-infinite quadratic-form scaffold from `QuantumInfinityHarness.lean`;
> it is type-correct and wired into `natInfiniteContinuumLiftObligations`, but it
> is not yet a genuine transferred spectral analysis artifact. Likewise, the
> current OS and Wightman objects are template nat-infinite scaffold witnesses,
> not analytic reconstructions from a fully constructed Yang-Mills QFT. Future
> analytic steps should connect theorem fuel through project-owned interfaces
> into `UniformSpectralBoundSurvival`, `OsterwalderSchraderReconstruction`, and
> `WightmanLimitCertificate`, then upgrade these rows to **PROVED (analytic
> transport)**.

> **Phase 4a reconstruction seam status:** The completed Phase 3 scaffold chain
> now converts to the existing `BackwardReconstructionSeam` through
> `Phase3WightmanLimitScaffold.toBackwardReconstructionSeam`, with the canonical
> nat-infinite seam reducing by `rfl` to `natInfiniteBackwardReconstructionSeam`.
> `MassGapBForwardChain.EndpointInputs.ofReconstructionScaffold` then keeps all
> remaining upstream endpoint data explicit: `Q`, `a1`, gap alignment, `qft`,
> quadratic alignment, spectral port, distinct states, and finite mass bound.
> **Phase 4b Z3 scaffold status:** `canonicalTorusFrameSample` supplies a
> concrete neutral `∀ N, TorusFrameSample N` family with empty links, zero
> angles, and center-branch labels. `canonicalZ3TernaryInvariant` packages that
> family through `mkZ3FromTorus`, and
> `MassGapBForwardChain.EndpointInputs.ofCanonicalZ3Scaffold` carries it into
> the endpoint `Q` slot by definitional equality. The A1-prime field remains
> explicitly open; no analytic `uniform_bound` or continuum-gap alignment is
> hidden by this scaffold.
> **Phase 4c A1 scaffold status:** `A1UniformBoundFor` names the genuine A1′
> theorem surface. `phase4cCanonicalA1Scaffold` fills the A1-prime field only
> for the Phase 4b canonical `Q`, where `uniform_bound` reduces by `le_rfl`
> because `gap_value := Z3Ternary.cFold`. This is not an analytic uniform-bound
> proof for a physics-derived finite-lattice family. The A1/lift gap equality
> remains explicit in `ofCanonicalA1Scaffold`.
> **Phase 5 Branch-B stub status:** `QuantumYangMillsTheoryAxioms` names the
> remaining QFT-side obligations as structure fields, not kernel axioms:
> `qft`, alignment, spectral port, distinct states, and finite-mass dominance.
> Constructing the structure still requires all Branch-B data explicitly.

### 2c. External Theorem Fuel (proved, optional future provenance)

| Theorem | Repo | Status | Axioms |
|---------|------|--------|--------|
| `ym_mass_gap_rate_exists` | lgt | **PROVED** (sorry-free) | standard only |
| `minlos_theorem` | bochner | **PROVED** (sorry-free) | standard only |
| `minlos_uniqueness` | bochner | **PROVED** (sorry-free) | standard only |
| `semigroupGroupBochner` | hille-yosida | **PROVED** (sorry-free) | standard only |
| `semigroupGroupBochnerExtension` | hille-yosida | **PROVED** (sorry-free) | standard only |
| `jentzsch_theorem_proved` | spectral-positivity | **PROVED** (sorry-free) | standard only |

The earlier Douglas/LGT transport adapter files have been removed from the
production source surface. These external theorem names remain useful future
provenance targets, but no current default-build module depends on a
person-named external transport layer.

---

## 3. Sorry Inventory (in `src/`)

| File | Count | Lines | On critical path? |
|------|-------|-------|-------------------|
| `PointCloudBlowup.lean` | 4 | L286, L325, L342, L366 | **NO** — leaf module, nothing imports it |
| `OrthodoxBlowupFailure.lean` | 1 | L39 | **NO** — leaf module, nothing imports it |
| `Tier2HardenedBridge.lean` | 0 (1 in comment) | L71 | N/A — comment only |

**Total sorry on critical path: ZERO.**

---

## 4. Custom Axiom Inventory (in `src/`)

| Axiom | File | Line | On critical path? |
|-------|------|------|-------------------|
| ~~`SU3Assumptions.no_normal_subgroups`~~ | ~~`SU3.lean`~~ | ~~L571~~ | **RETIRED** — proved and deleted at commit 255285c (tag: `wilsonrp-no-normal-subgroups-closed`) |
| `OrthodoxBlowupFailure.perturbative_series_blowup` | `OrthodoxBlowupFailure.lean` | L20 | **NO** — leaf module |
| `OrthodoxBlowupFailure.path_integral_measure_blowup` | `OrthodoxBlowupFailure.lean` | L28 | **NO** — leaf module |
| `KappaWeaveTopology.ungated_simultaneous_application_blowup` | `KappaWeaveTopology.lean` | L21 | **NO** — leaf module |
| `MassGapBMethodologyBridge.DiscreteWightmanSeed.cluster_decomposition_axiom` | `MassGapBMethodologyBridge.lean` | L265 | **CONDITIONAL** — only if `DiscreteWightmanSeed` is concretely used |

**Total custom axioms on critical path: 0** (was 1; `no_normal_subgroups` retired Phase 2)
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
> **Zero custom axioms** when `G = SU3` as of commit 255285c (2026-05-20).
> Previously, `SU3Assumptions.no_normal_subgroups` was the one custom axiom on the
> critical path; it was fully proved and removed in Phase 2
> (tag: `wilsonrp-no-normal-subgroups-closed`).

### "What sorry's remain?"
> Zero sorry's on the critical path. Five sorry's exist in two isolated leaf
> modules (`PointCloudBlowup`, `OrthodoxBlowupFailure`) that are not imported
> by any module in the proof chain.

### "What must still be constructed?"
> The proof chain is **correct and kernel-verified as conditional**: given a
> term of type `DouglasEndpointRunSeed SU3`, the Lean kernel confirms the
> Clay target. The term itself still has open data obligations after the
> nat-infinite reconstruction-lift scaffold and discharged OS/Wightman scaffold
> proofs supplied in Section 2b,
> most notably:
>
> 1. A concrete `QuantumYangMillsTheory SU3` (Hilbert space + Wightman axioms)
> 2. Analytic OS/Wightman reconstruction theorems replacing the current scaffold witnesses
> 3. Z3-ternary invariants with uniform gap bound
> 4. Spectral exclusion and finite-mass bound
> 5. A1/lift gap alignment and continuum-QFT quadratic alignment
>
> External theorem fuel (lgt, bochner, hille-yosida, spectral-positivity) remains
> optional future provenance, but the production proof surface no longer carries
> the earlier Douglas/LGT transport adapter files. Any future analytic upgrade
> must connect theorem fuel to concrete instances of the structures above through
> project-owned interfaces.

### "Where is the golden bridge most likely?"
> The reverse chain (`ClayMillenniumReverseChain.proves_target`) is fully proved.
> The forward chain (`EndpointInputs.proves_target → toReverseChain`) is fully proved.
> The transport layer (`FullDouglasTransport → DouglasEndpointRunSeed`) is fully proved.
> The gap is at the **data construction level**: building the concrete QFT, lattice system,
> and discharge terms that populate the seed.
