# DynamicFlux Clay Bridge Map - 2026-05-18

Source archive formula:

```text
G'(t) = S - alpha * G(t) + deltaM + U - F
```

Archive source:

```text
/mnt/doscratch/Work/AMD_COMPETITION_MVP/torchlean4physics_128_study_2G_internal/gauss_render_archive/AwarenessEnabledMetadataIntegrity System.txt
```

## Active Lean Modules

- `src/YangMills/DynamicFluxSeed.lean` formalizes the seed law, the guarded switch, and the render-time specialization.
- `src/YangMills/DynamicFluxClayBridge.lean` maps each formula component to proof surfaces and builds a Clay-facing bridge vessel.
- `src/YangMills/PointCloudBlowup.lean` supplies the render-derived point-cloud blowup and entropy/non-collapse surfaces.
- `src/YangMills/PureYangMillsConstructionObligations.lean` supplies the pure-YM construction obligations and point-cloud fallback audit.
- `src/YangMills/WarningExchangeConnector.lean` supplies the warning-to-obligation handles.
- `src/YangMills/SU3TorusConnector.lean` supplies the SU3/torus branch compatibility surface.
- `src/YangMills/ContinuumMassGapProgram.lean` supplies the backward endpoint obligations and Clay endpoint feed.

## Component Map

| Formula component | Lean interpretation | Bridge surface |
|---|---|---|
| `S` | Seed/source coefficient | `SeedParameters.selfAwareness`, seed law only |
| `G(t)` | Evolving scale/state | `flavorRenderGrowth`, `flavorRenderEvolution`, `controlledBlowup` |
| `alpha * G(t)` | Damping/control term | `metadataDerivative`, entropy monotonicity under ordered flux |
| `deltaM` | Finite update/change term | warning obligation handle |
| `U` | Unknown/external interaction term | endpoint obligation handle; must be discharged by continuum/QFT witnesses |
| `F` | Switch/projector/fold handle | `lifeDeathSwitch`, point-cloud null-sector control, torus fold compatibility |

## What Is Proven Now

- The render evolution law is a specialization of the seed formula:
  `flavorRenderEvolution_is_seed_specialization`.
- DynamicFlux-driven point-cloud blowup inherits non-collapse:
  `controlledBlowup_nonCollapse`.
- DynamicFlux-driven point-cloud entropy inherits monotonicity when the flux scale is ordered:
  `dynamicFluxEntropy_monotone_of_flux_order`.
- The formula bridge emits a warning artifact containing an `endpoint-bridge` obligation.
- The formula-to-warning path is bidirectional in the connector topology.
- The switch/projector term reaches the torus/fold connector tag.
- A `DynamicFluxToClayProofVessel` closes the Clay target only when supplied with the genuine `BackwardEndpointObligations`.

## What Is Not Claimed

The DynamicFlux formula is not, by itself, a proof of the Yang-Mills mass gap.
It is now a formal upstream control law and connector handle.  The Clay endpoint
still requires the standard mathematical witnesses: OS reconstruction/reflection
positivity, Wightman obligations, a concrete QFT, spectral exclusion, and finite
mass-spectrum control.

## Phase 2A: Pure Yang-Mills Construction Route

The stricter route is now represented by
`src/YangMills/PureYangMillsConstructionObligations.lean`.

This names the review-driven correctness obligations that prevent the endpoint
from being a generic Wightman QFT decorated with a gauge-group parameter:

- no matter representations;
- source from a pure gauge action route, such as Wilson lattice gauge action,
  classical continuum Yang-Mills action, or OS limit;
- semantic interpretation of local curvature operators;
- short-distance predictions pinned to perturbative pure YM rather than chosen
  freely;
- reflection-positive OS construction route;
- a DynamicFlux/point-cloud blow-up diagnostic.

The blow-up diagnostic deliberately has three statuses:

- `actualBlowup`;
- `projectionResidue`;
- `unresolvedSymbolicArtifact`.

The current canonical diagnostic is `unresolvedSymbolicArtifact` with a formal
non-collapse check inherited from `PointCloudBlowup.nonCollapse`.  That records
the user's Wolfram observation faithfully: the system kept treating the point
cloud as a possible blow-up, while the current Lean-side diagnostic does not
claim an actual blow-up.

`DynamicFluxClayBridge.lean` now exposes a preferred
`DynamicFluxToPureClayProofVessel`, which closes the Clay target only after the
ordinary backward endpoint obligations and the new pure-YM construction
obligations are both supplied.

## Phase 2B: Point-Cloud Fallback Sieve

The point cloud is now wired as a fallback sieve for returned proof routes,
whether the endpoint route succeeded or failed.  The purpose is not to prove a
blow-up.  It is to detect gap-scale drift or hidden perturbative residue if a
projected proof calculation secretly depends on perturbative fragments.

`PointCloudBlowup.lean` now defines:

- `gapResidue projectedGap measuredGap`;
- `gapWithinTolerance projectedGap measuredGap tolerance`;
- `PerturbationSieveInput`, carrying `scale1`, `scale2`, `hScale`, projected
  gap, measured gap, tolerance, and the colored point cloud;
- `perturbationSieveStatus`, which reports `noResidueWithinTolerance` or
  `residueDetected`;
- scale-return checks `PerturbationSieveInput.nonCollapse_at_scale2` and
  `PerturbationSieveInput.entropy_nonincrease`.

`PureYangMillsConstructionObligations.lean` now defines a 457 MeV reference as
`observed457MeVGeV = 457 / 1000`, builds `pointCloudSieveAgainst457`, and wraps
it in `PointCloudFallbackAudit`.  The audit records whether the proof route is
being returned after success or failure, requires a successful endpoint return
to satisfy the gap tolerance check, and proves that the fallback cannot be
reported as `actualBlowup` without an extra witness.

The diagnostic map is intentionally conservative:

- if the projected gap is within tolerance, the blow-up diagnostic stays
  `unresolvedSymbolicArtifact`;
- if the gap check fails, the diagnostic reports `projectionResidue`;
- neither branch claims `actualBlowup`.

`DynamicFluxToPureClayProofVessel` now carries this audit as
`pointcloudFallback` and exposes Lean theorems that the returned route has no
actual blow-up claim and still satisfies the non-collapse point-cloud check.

Validation:

```text
lake env lean src/YangMills/PureYangMillsConstructionObligations.lean
lake env lean src/YangMills/DynamicFluxClayBridge.lean
lake build DynamicFluxClayBridge
lake build
```

These completed successfully after the fallback audit was added.  The full
build still reports existing warnings in older modules such as `SU3Simplicity`,
but no new build errors from the DynamicFlux, pure-YM, or point-cloud bridge.