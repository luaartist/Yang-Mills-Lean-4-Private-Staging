# Wilson Reflection Positivity — Roadmap & Checklist

**Route**: A (Osterwalder–Seiler factorization)
**Anchor commit**: `14ddcc0` (tag `pre-wilsonrp-checkpoint`)
**Build status at anchor**: `lake build` green, 8443 jobs

This document is the **single source of truth** for what must be proved
before `src/YangMills/WilsonReflectionPositivity.lean` can be closed.  Each
roadmap node has a stable `WILSONRP-NNNN` label so commits, sorries, and
probe files can cross-reference it.

---

## 0. Checkpoint ledger

| Tag | Commit | Meaning | Reset command |
|---|---|---|---|
| `pre-wilsonrp-checkpoint` | `14ddcc0` | State immediately before any WilsonRP work; all 7 probes saved on disk but not committed yet | `git reset --hard pre-wilsonrp-checkpoint` |
| `wilsonrp-roadmap-v1` | _(to be tagged after this file commits)_ | This roadmap + all 7 probe files committed; still NO change to `src/YangMills/` | `git reset --hard wilsonrp-roadmap-v1` |
| Bundle | `/tmp/torchlean4physics_pre-wilsonrp-checkpoint.bundle` | Full-repo offline snapshot (607K, all refs) | `git clone /tmp/...bundle restored_repo` |

Future planned checkpoints (created as each node closes):

| Tag (planned) | Closes | Cross-condition unlocked |
|---|---|---|
| `wilsonrp-0001-bridge-extended` | `WILSONRP-0001` | Probe 4b `sorry` at L158 closed |
| `wilsonrp-0002a-theta-lift-equiv` | `WILSONRP-0002` Stage A (B1–B3) | θLift in source as `Equiv` (no measure theory) |
| `wilsonrp-0002-theta-measure-pres` | `WILSONRP-0002` Stage B (B4–B7) | Probe 5 sub-goal 5 `sorry` closed |
| `wilsonrp-0003-fubini-proven` | `WILSONRP-0003` | Probe 2 two `sorry`s closed |
| `wilsonrp-0004-observable-algebra` | `WILSONRP-0004` | new |
| `wilsonrp-0005-RP-final` | `WILSONRP-0005` | Wilson RP main theorem |

---

## 1. Roadmap nodes

### `WILSONRP-0001` — Double-extended bridge set

**Decision**: Decision A locked in favour of **double-extension**.  The
bridge link/plaquette predicate covers both reflection planes `t = 0` and
`t = L/2` (for even `L`); for odd `L`, only `t = 0` (no midpoint).

**Why**: Probe 4b proved the lower-plane absorb variant works; the open
`sorry` at `probes/attempts/BridgePlaquetteSetProbe_AbsorbVariant.lean:158`
isolates the upper-plane gap.  Standard toroidal lattice OS construction
(Osterwalder–Seiler 1978) treats both planes symmetrically.

**Concrete obligations**:

- [x] **A1**. `src/YangMills/WilsonBridgeSet.lean` introduces
      `IsBridgeTime t := t = -t` on `ZMod L`, lifted to `IsBridgeSite`
      (FiniteTorus4) and `IsBridgeLink` (temporal links only).  Decision: a
      new additive module, no replacement of any existing symbol.
- [x] **A2**. Disjointness lemma `not_isPositiveBulkTime_of_isBridgeTime`
      (uses `ZMod.val_neg_of_ne_zero` with `[NeZero L]`).  Nonempty witness
      via `isBridgeTime_zero` (`0 = -0`).
- [x] **A3**. Coverage theorem `time_classification_covers` discharges the
      three-class partition for **both** even and odd `L`, by using
      `2 * t.val < L` (parity-clean form) rather than `t.val < L/2`.
- [x] **A4**. **Resolved**: with `2 * t.val < L` the partition is
      automatically exhaustive for odd `L` too (the `2 * t.val = L` branch
      is vacuous, so the bridge for odd `L` collapses to `{0}`, matching
      the OS construction).

**Auxiliary obligations satisfied as part of A1**:

- [x] `LatticeLink.reflected_involutive` proved via `cases e` + `congr 1`
      reducing to `euclideanTimeReflection_involutive`.
- [x] `LatticeLink.reflectedEquiv : LatticeLink L ≃ LatticeLink L` bundled
      via `Function.Involutive.toPerm` (this is lookahead for WILSONRP-0002
      obligation **B3**).

**Cross-conditions** (satisfied by other Lean files):

- ✅ `FiniteTorusReflection.euclideanTimeReflection_involutive` (used in
  `LatticeLink.reflected_involutive` and `isBridgeSite_iff_reflection_fixed`).
- ✅ `ZMod.val_neg_of_ne_zero`, `ZMod.val_eq_zero`, `ZMod.natCast_self`,
  `ZMod.natCast_zmod_val`, `eq_neg_of_add_eq_zero_left` from Mathlib.

**Verifier audit** (yang-mills-proof-verifier): **PASS**, no mandatory
fixes.  Confirmed pphi2 cross-check: our `IsBridgeTime` is algebraically
equivalent to pphi2's `BoundarySupported` complement for even `L`.

**Probe references**: `BridgeLinkSetProbe`, `BridgePlaquetteSetProbe`,
`BridgePlaquetteSetProbe_AbsorbVariant` (the L158 sorry in the absorb
variant is now resolvable by consuming `time_classification_covers`).

**Status**: ✅ **CLOSED** at tag `wilsonrp-0001-bridge-extended`
(`lake build` 8444 jobs green, no new warnings, no sorries in
WilsonBridgeSet).

---

### `WILSONRP-0002` — θ-lift measure-preservation

**Statement**: `Measure.map θLift μ_∏ = μ_∏` where `μ_∏` is the product
Haar measure over `LinkField L` and `θLift` is the orientation-reversing
time-reflection lift defined in Probe 5.

**Concrete obligations**:

- [x] **B1**. Promote `θLift` from probe-local `noncomputable def` to a
      definition in source — **DONE** at `src/YangMills/WilsonThetaLift.lean`
      (tag `wilsonrp-0002a-theta-lift-equiv`). Namespace
      `FiniteLatticeLinks` (extension of the existing one).
- [x] **B2**. Package `θLift` as `Equiv` (involutivity + measurability
      done, packaged as `θLiftEquiv` via `Function.Involutive.toPerm`).
      **DONE** in `WilsonThetaLift.lean`. Stage-2B upgrade to
      `MeasurableEquiv` will simply wrap with `θLift_measurable`.
- [x] **B3**. `LatticeLink.reflected : LatticeLink L ≃ LatticeLink L`
      (bijection; follows from `reflected_involutive`). **DONE** as
      `LatticeLink.reflectedEquiv` in `WilsonBridgeSet.lean:185`.
- [ ] **B4**. Apply `MeasureTheory.measurePreserving_piCongrLeft` along the
      `LatticeLink.reflectedEquiv` bijection. — Stage 2B.
- [ ] **B5**. Show each link-coordinate factor measure is preserved under
      the SU3 action: identity on spatial links, inversion on temporal
      links. — Stage 2B.
- [ ] **B6**. For temporal links: the inversion `(·)⁻¹` on SU(3) preserves
      Haar measure.  This uses **right-invariance** (or equivalently, the
      unimodularity of compact groups). Likely needs an
      `invInvariant` field added to `SU3HaarMeasureData`. — Stage 2B.
- [ ] **B7**. Compose B4 + B5 + B6 to discharge
      `θLift_measure_preserving_OBLIGATION` (currently `sorry` at
      `probes/attempts/ThetaLinkLiftProbe.lean:137`). — Stage 2B.

**Stage status**:
- **Stage 2A** (B1, B2, B3 done) — ✅ CLOSED at tag
  `wilsonrp-0002a-theta-lift-equiv`. Verifier audit: **PASS WITH
  DISTINCTION**. Source module green, no sorries.
- **Stage 2B** (B4-B7 remaining) — measure-preservation; new module
  planned at `src/YangMills/WilsonThetaMeasurePreserving.lean`.

**Cross-conditions** (satisfied by other Lean files):

- ✅ `MEASURE-0001` (commit `14ddcc0`) — `SU3HaarMeasureData.rightInvariant`
  proved.  Directly supplies the `inv`-invariance needed in **B6** because
  on compact groups, right-invariance + bijectivity of inv implies Haar
  is preserved under inv.
- ✅ `SU3OptionAHaarInputs.haarMeasure` + `.probability` (in
  `FiniteLatticeLinks.lean`) — supplies the base Haar.
- ✅ `MeasurableEquiv.piCongrLeft` + `measurePreserving_piCongrLeft`
  (validated in Probe 2 preflight).

**Probe references**: `ThetaLinkLiftProbe` (sub-goal 5)

**Status**: ⬜ not started.  Estimated effort: 5–8 lemmas as user noted.

---

### `WILSONRP-0003` — Fubini bridge/rest split (real proofs)

**Statement**: For any integrable `f : LinkField L → ℝ`,
```
∫ U, f U dμ_∏ = ∫ b ∂μ_bridge, ∫ r ∂μ_rest, f (assemble b r)
```
where `assemble` is the inverse of the `MeasurableEquiv` from Probe 2.

**Concrete obligations**:

- [ ] **C1**. Promote `linkFieldSplitEquiv` from probe-local to
      `WilsonReflectionPositivity.lean`.
- [ ] **C2**. Prove `linkFieldMeasure_pushforward_split_shape` (currently
      `sorry` at `probes/attempts/FubiniSplitProbe.lean:135`).  Uses
      `measurePreserving_sumPiEquivProdPi` + `measurePreserving_piCongrLeft`
      composed via `MeasurePreserving.trans`.
- [ ] **C3**. Prove `integral_linkField_split_shape` (currently `sorry` at
      `probes/attempts/FubiniSplitProbe.lean:146`).  Apply `integral_prod`
      after the C2 pushforward.

**Cross-conditions**:

- ⏸️ Depends on `WILSONRP-0001`: the bridge/rest partition uses the
  `IsBridge` predicate, so the predicate must be finalized first.
- ✅ All Mathlib lemmas pre-verified in Probe 2.

**Probe references**: `FubiniSplitProbe`

**Status**: ⬜ blocked on `WILSONRP-0001`.

---

### `WILSONRP-0004` — Positive-time observable algebra

**Statement**: Define `IsPositiveTimeObservable F` precisely (which the
Probe 5b axiom postulated as `opaque`), and show:
1. The constant observables are positive-time.
2. Cylinder functions of positive-time link variables are positive-time.
3. ℝ-linear combinations are positive-time.
4. (Optional for v1) Products are positive-time (i.e., it's an algebra).

**Concrete obligations**:

- [ ] **D1**. Adopt `PositiveTimeRegion.PositiveTimeCut` /
      `nonzeroTimeRegion` / `ObservableSupportRules` from
      `src/YangMills/PositiveTimeRegion.lean` (already exists; check API).
- [ ] **D2**. Define `IsPositiveTimeObservable : (LinkField L → ℂ) → Prop`
      as "depends only on link variables `e` with `e.source.time` in the
      strictly-positive-time region".
- [ ] **D3**. Prove closure under ℝ-linear combinations.
- [ ] **D4**. Decide v1 scope: linear combinations only (matches preflight
      decision 7) — defer products to v2.

**Cross-conditions**:

- ✅ `src/YangMills/PositiveTimeRegion.lean` — `PositiveTimeCut`,
  `nonzeroTimeRegion`, `nonzeroTimeCut`, `ObservableSupportRules` already
  exist.  Read API before deciding new definitions.

**Probe references**: `OSReflectionPositivityAxiomProbe` (postulated as opaque)

**Status**: ⬜ independent of `WILSONRP-0001/0002/0003`; can be done in
parallel.

---

### `WILSONRP-0005` — Wilson RP main theorem

**Statement**: For every positive-time observable `F`,
```
0 ≤ (∫ U, F (θLift U) * star (F U) ∂μ_Wilson).re
```
where `μ_Wilson = Boltzmann × μ_∏`, i.e., `dμ_Wilson = exp(-S U) dμ_∏ / Z`.

**Proof skeleton** (mirrors the brainstorm 5-step argument, now
hallucination-audited):

1. **(action-split)** `S U = S_+(U_+) + S_bridge(U_bridge, U_+, U_-) + S_-(U_-)`
   where `U_+`, `U_bridge`, `U_-` are the bridge/positive/negative
   restrictions of `U`.  Uses `WILSONRP-0001` partition.

2. **(θ-symmetry of S)** `S (θLift U) = S U`.  Because the action is a sum
   over plaquettes and θ permutes plaquettes (with orientation reversal
   absorbed in the trace of Hermitian-conjugated holonomy).

3. **(Fubini)** Split the integral as `∫ bridge ∫ U_+ ∫ U_-`.  Uses
   `WILSONRP-0003`.

4. **(θ measure-preservation)** Apply `WILSONRP-0002` to recognize the
   `U_-` integral as `(U_+)` integral via change-of-variables.

5. **(square)** Outcome: `∫ |∫_+ F exp(-S/2) dμ_+|² dμ_bridge ≥ 0`.  Uses
   `SquaredModulusProbe` (already green).

**Concrete obligations**:

- [ ] **E1**. Combine `WILSONRP-0001` through `WILSONRP-0004` into the
      named lemmas `wilson_action_split`, `wilson_action_theta_invariant`,
      `wilson_integral_fubini_split`, `wilson_theta_change_of_variables`,
      and the final `wilson_reflection_positivity`.
- [ ] **E2**. Pick RP convention.  Document **both** in file header (per
      user decision), implement the chosen one
      (`⟨θF, F⟩ = ∫ (θF) · F̄ · e^{-S} dμ` matches `SquaredModulusProbe`).
- [ ] **E3**. Re-run `lake build` and confirm no regression.

**Cross-conditions**:

- ⏸️ Depends on `WILSONRP-0001`, `WILSONRP-0002`, `WILSONRP-0003`,
  `WILSONRP-0004`.
- ✅ `SquaredModulusProbe` already green — last step is mechanical.

**Probe references**: All 7 probes feed into this.

**Status**: ⬜ blocked on `WILSONRP-0001–0004`.

---

## 2. Dependency graph

```
                    pre-wilsonrp-checkpoint (14ddcc0)
                                │
                                ▼
                    wilsonrp-roadmap-v1 (this file commits)
                                │
        ┌───────────────────────┼───────────────────────┐
        ▼                       ▼                       ▼
   WILSONRP-0001           WILSONRP-0004           (parallel: investigate
   (bridge extension)      (observable algebra)    sister modules in
        │                       │                  external_repos/)
        ├───────┬───────────────┤
        ▼       ▼               │
   WILSONRP-   WILSONRP-       │
   0003        0002             │
   (Fubini)    (θ measure-     │
        │      preserving)     │
        └───────┴───────┬───────┘
                        ▼
                  WILSONRP-0005
                  (Wilson RP main theorem)
```

---

## 3. Cross-overlaps with other Lean modules

These conditions are **already satisfied** elsewhere in the repo and feed
the roadmap nodes.  Confirm before duplicating work:

| Crossover | Source | Satisfies |
|---|---|---|
| SU3 Haar right-invariance | `MEASURE-0001` at commit `14ddcc0`, in `SU3HaarMeasureData.rightInvariant` | `WILSONRP-0002` step B6 |
| SU3 Haar left-invariance | Same struct, `.leftInvariant` field | Supplementary for B6 |
| SU3 Haar probability normalization | `SU3OptionAHaarInputs.probability` in `FiniteLatticeLinks.lean:223` | `WILSONRP-0005` partition function `Z = 1` |
| Pi product measure | `linkFieldMeasure` in `FiniteLatticeLinks.lean:172` (declared via `Measure.pi`) | `WILSONRP-0002`, `WILSONRP-0003` |
| Time reflection involutive | `euclideanTimeReflection_involutive` in `FiniteTorusReflection.lean:52` | Used directly in Probe 5; needed for `WILSONRP-0002` B3 |
| Positive-time region structure | `PositiveTimeCut` / `nonzeroTimeRegion` / `ObservableSupportRules` in `PositiveTimeRegion.lean` | `WILSONRP-0004` D1, D2 |
| `MeasurableEquiv.sumPiEquivProdPi` | Mathlib `Constructions/Pi.lean:775` | `WILSONRP-0003` C1 |
| `measurePreserving_sumPiEquivProdPi` | Mathlib `Constructions/Pi.lean:791` | `WILSONRP-0003` C2 |
| `MeasurableEquiv.piCongrLeft` | Mathlib `Constructions/Pi.lean:727` | `WILSONRP-0002` B4 |
| `Equiv.sumCompl` | Mathlib `Logic/Equiv/Set.lean:294` | `WILSONRP-0003` C1 |
| `integral_nonneg` | Mathlib `Bochner/Basic.lean:630` | `WILSONRP-0005` E1 final step |
| `integral_prod` | Mathlib `Integral/Prod.lean:494` | `WILSONRP-0003` C3 |

**Repos to check** before any new construction (per provenance discipline):

- `external_repos/OSreconstruction-1-main/` — may contain OS reconstruction
  axioms reusable for `WILSONRP-0005`.
- `external_repos/pphi2-main/` — likely has lattice gauge measure
  constructions.
- `external_repos/QFTFramework-main/` — general QFT framework.
- `external_repos/lgt-main/` — lattice gauge theory.

⬜ TODO before starting `WILSONRP-0001`: grep these repos for
`reflection_positivity`, `OS_reflection`, `bridge`, `wilson_action_split`.

---

## 4. Pre-flight checklist (before opening `WilsonReflectionPositivity.lean`)

Items in this list MUST be true / done before any new source file is
created in `src/YangMills/`.

- [x] Probes 1, 2, 3 green (preflight, original 3) — `pre-wilsonrp-checkpoint`
- [x] Probes 4, 4b, 5, 5b green (brainstorm verification) — this session
- [x] Both structural concerns documented (4-class / θ-measure-pres)
- [x] Both fallback axiom catalogs documented (Seiler/OS/Driver)
- [x] AwarenessEnabledMetadataIntegrity formula logged as conceptual hook
- [x] `lake build` green at 8443 jobs at `14ddcc0`
- [x] Checkpoint tag + bundle saved
- [ ] **This roadmap file committed and tagged `wilsonrp-roadmap-v1`**
- [ ] **External repos cross-checked for prior art (`external_repos/` grep)**
- [ ] **Decision A locked**: double-extend bridge to both `t=0` and `t=L/2`
- [ ] **Decision B locked**: full proof in this repo (no axiom fallback unless `WILSONRP-0002` hits an actual wall)

---

## 5. Operating discipline

- Every roadmap node closure → new commit referencing its `WILSONRP-NNNN`
  label in the message subject.
- Every roadmap node closure → new git tag per the planned-tag table above.
- Every `sorry` opened during node closure → record in
  `probes/MANIFEST.md` outstanding diagnostic queue with the
  `WILSONRP-NNNN` label.
- Every failure → save attempt to `probes/errors/<label>_<date>.lean`,
  capture compiler output, dispatch `yang-mills-proof-verifier`, write
  diagnosis to `probes/diagnoses/<label>_<date>.md`.
- Never `lake clean`.  Preserve warning bridges.  Probes never enter the
  `lake build` graph.
- Consult before destructive ops (tags can be force-moved, branches can be
  reset).
- "We do not give up because we have every point saved."
