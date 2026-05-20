# SU3 Bottom Branch Probe Archive - 2026-05-19

This folder preserves probe attempts for the closed normal subgroup / Lie ideal
reflection work. Probes should not be deleted after use; keep successful probes
as Lean files and record failed or negative checks here instead of leaving
non-compiling Lean code in the tree.

Current production files touched by this phase:

- `src/YangMills/QuantumFoundations.lean`
- `src/YangMills/SU3.lean`
- `src/YangMills/SU3CompassAxiomHarness.lean`
- `src/YangMills/SU3NormalSubgroupLieIdeal.lean`

Saved probe outcomes:

- `ClosedCarrierBridgeProbe.lean`: repo-native one-parameter closed carrier and
  closure-carrier bridge. Compiles.
- `BottomTopologyProbe.lean`: connected plus discrete subgroup collapses to
  `H = bot`. Compiles.
- `LocalExpInvertibilityProbe.lean`: ambient matrix `NormedSpace.exp` has a
  strict Frechet derivative equal to the identity at `0`; the inverse function
  theorem gives an `OpenPartialHomeomorph` around `0`; restricting its source to
  `SU3LieAlgebraModel` gives a neighborhood of `0` on which the packaged
  `localExpToSU3` is injective. Compiles.
- `LocalLogExtractionProbe.lean`: verifies the ambient local-log extraction
  mechanics near `1`. If `seq n -> 1` in `SU3`, then eventually the underlying
  matrix lies in `ambientExpLocalChart.target`; its ambient local inverse lies
  in `ambientExpLocalChart.source`, tends to `0`, and exponentiates back to the
  original matrix. The carrier-preservation obligation is supplied separately
  by the skew and trace probes below, then promoted to production. Compiles.
- `SU3LocalLogPreservationProbe.lean`: discharges the skew-Hermitian half of
  local-log preservation for a sequence `seq n -> 1` in `SU3`. If
  `Z n = ambientExpLocalInverse ((seq n : SU3) : SU3Matrix)`, then eventually
  `star (Z n) = -Z n`. The proof uses ambient source membership for `Z n`,
  `star (Z n)`, and `-Z n`, the identities `exp (star Z) = star (exp Z)`,
  `exp (-Z) = (exp Z)⁻¹`, `SU3` unitarity, and local injectivity of ambient
  exp. The trace-zero half is handled separately in
  `SU3LocalLogTraceProbe.lean`. Compiles.
- `SU3LocalLogTraceProbe.lean`: discharges the traceless half of local-log
  preservation for a sequence `seq n -> 1` in `SU3`. Mathlib still has the
  general determinant/trace identity
  `Matrix.det (NormedSpace.exp A) = NormedSpace.exp (Matrix.trace A)` only as a
  TODO in `Mathlib.Analysis.Normed.Algebra.MatrixExponential`; this probe avoids
  adding an axiom by proving the needed skew-Hermitian `3 x 3` special case via
  the existing `SU3ExponentialMap` spectral helpers. Combining determinant
  `1`, the skew-special determinant/trace identity, convergence of the local
  trace to `0`, and scalar `Complex.exp_inj_of_neg_pi_lt_of_le_pi` proves
  eventually
  `Matrix.trace (ambientExpLocalInverse ((seq n : SU3) : SU3Matrix)) = 0`.
  Compiles.
- `UnitSphereCompactnessProbe.lean`: `SU3LieAlgebraModel` is finite-dimensional,
  but Lean does not synthesize its `NormedSpace ℝ` instance automatically. A
  probe-local instance restricting the ambient complex matrix norm proves the
  unit sphere `{X | ‖X‖ = 1}` is compact via `FiniteDimensional.proper` and
  `isCompact_sphere`. Compiles.
- `UnitNormSubsequenceProbe.lean`: verifies the exact compactness API needed
  for the nonzero-carrier extraction. A sequence `Y : ℕ → SU3LieAlgebraModel`
  with `‖Y n‖ = 1` has a strictly monotone convergent subsequence whose limit
  still has norm `1`, and a nonzero vector normalizes by
  `‖(‖X‖⁻¹ : ℝ) • X‖ = 1`. Compiles.
- `ClosedLimitPowerProbe.lean`: closed subgroup membership from a convergent
  sequence is exactly `h_closed.mem_of_tendsto hlim (Eventually.of_forall ...)`;
  subgroup natural and integer powers are `H.pow_mem` and `H.zpow_mem`; matrix
  exponential integer scaling is `Matrix.exp_zsmul` after
  `Int.cast_smul_eq_zsmul ℝ`; and the packaged `SU3` one-parameter subgroup
  satisfies the integer-time identity
  `oneParamSubgroup X hX (m : ℝ) = (oneParamSubgroup X hX 1) ^ m`. Compiles.
- `IntegerApproximationProbe.lean`: for any `t : ℝ` and positive sequence
  `a : ℕ → ℝ` with `a → 0`, the integer sequence
  `m n = ⌊t / a n⌋` satisfies `(m n : ℝ) * a n → t`. The proof records the
  reusable estimate
  `|((⌊t / b⌋ : ℤ) : ℝ) * b - t| ≤ b` for `0 < b` and then squeezes the
  absolute error by `a n → 0`. Compiles.

Negative automation check:

- The direct `exact?` version of the integer approximation target was tested
  via `lake env lean --stdin` and failed with:
  `` `exact?` could not close the goal. Try `apply?` to see partial suggestions.``
  The explicit floor construction above is the working route.

Current worktree status snapshot after saving the probes:

```text
 M src/YangMills/QuantumFoundations.lean
 M src/YangMills/SU3.lean
 M src/YangMills/SU3CompassAxiomHarness.lean
 M src/YangMills/SU3NormalSubgroupLieIdeal.lean
?? probes/attempts/2026-05-19_su3_bottom_branch/
```

Negative result recorded from the scratch probe:

```lean
example (H : Subgroup SU3)
    (_h_closed : IsClosed (H : Set SU3))
    (_h_zero : forall X, X in lieAlgebraOfClosedSubgroup H -> X = 0) :
    DiscreteTopology H := by
  infer_instance
```

Lean failed to synthesize `DiscreteTopology H`. This confirms that the remaining
bottom-branch gap is the Lie-theoretic theorem: closed subgroup with trivial
closed one-parameter carrier implies discreteness.

Forward-scope caution:

- The proposed statement `bottom_branch_dense_of_seq`, from a nontrivial
  sequence `seq n ∈ H` with `seq n → 1` directly to `Dense (H : Set SU3)`, is
  stronger than the currently promoted infrastructure proves by itself. The
  sequence plus integer approximation now produces the expected nonzero
  infinitesimal closed-carrier direction via
  `lieAlgebra_element_of_accumulating_seq`; upgrading that nonzero carrier
  direction to density still passes through the Lie-ideal simplicity/reflection
  bridge. Do not treat this as a pure topology consequence of normality plus
  accumulation at `1`.

Negative result recorded from the first compactness probe:

```text
UnitSphereCompactnessProbe.lean:14:8: failed to synthesize instance of type class
  NormedSpace ℝ SU3LieAlgebraModel
```

The successful compactness probe fixes only the probe file by adding a local
`NormedSpace ℝ SU3LieAlgebraModel` instance whose scalar bound is routed through
the existing complex scalar norm on ambient matrices. If this route moves into
production, the instance should be placed deliberately and documented rather
than inferred accidentally.

Negative result recorded from the first integer-power compatibility route:

```text
Attempting to rewrite
  ↑((oneParamSubgroup X hX 1 : SU3) ^ m)
with
  (SubmonoidClass.subtype (Matrix.specialUnitaryGroup (Fin 3) ℂ)).map_zpow
failed because the matrix codomain of that monoid hom was not accepted with the
division-monoid structure needed by `MonoidHom.map_zpow`.
```

The successful route avoids that coercion trap: first prove natural-time
compatibility using `SubmonoidClass.coe_pow` and `Matrix.exp_nsmul`, then prove
`oneParamSubgroup X hX (-t) = (oneParamSubgroup X hX t)⁻¹` using `SU3_coe_inv`
and `star_exp_real_smul_of_mem_su3LieSubalgebra`, and finally split an integer
with `Int.eq_nat_or_neg`.

Production promotion completed:

- `src/YangMills/SU3NormalSubgroupLieIdeal.lean` now contains the closed carrier
  bridge, closure/topology support, top-branch endpoints, bottom-topology
  endpoints, local ambient exp invertibility support, `localExpToSU3` injectivity
  on a neighborhood of `0`, and compactness of the unit norm set in
  `SU3LieAlgebraModel`.
- The integer approximation arithmetic bound was promoted to production as
  `floor_mul_error_bound` in the bottom-branch arithmetic support section.
- The local-log preservation probes were promoted to production as:
  `eventually_ambientLocalLog_skew_of_seq`,
  `eventually_ambientLocalLog_trace_zero_of_seq`, and
  `eventually_ambientLocalLog_mem_su3LieSubalgebra_of_seq`.
- The compact-normalization and integer-time probes were promoted far enough to
  prove the carrier-level accumulation theorem:

```lean
theorem lieAlgebra_element_of_accumulating_seq
    {H : Subgroup SU3} (hH_closed : IsClosed (H : Set SU3))
    (seq : ℕ → SU3) (hseq_mem : ∀ n, seq n ∈ H)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1))
    (hseq_ne : ∀ n, seq n ≠ 1) :
    ∃ X : SU3LieAlgebraModel, X ≠ 0 ∧
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H
```
- A deliberate production `NormedSpace ℝ SU3LieAlgebraModel` instance was added
  using the ambient complex matrix norm bound:

```lean
noncomputable instance instNormedSpaceSU3LieAlgebraModel :
    NormedSpace ℝ SU3LieAlgebraModel where
  norm_smul_le r X := by
    simpa using (norm_smul_le (r : ℂ) (X : SU3Matrix))
```

- Validation after promotion:

```bash
lake env lean src/YangMills/SU3NormalSubgroupLieIdeal.lean
lake build SU3 SU3NormalSubgroupLieIdeal SU3WarningLieIdealBridge SU3CompassAxiomHarness
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/ClosedCarrierBridgeProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/BottomTopologyProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/LocalExpInvertibilityProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/LocalLogExtractionProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/SU3LocalLogPreservationProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/SU3LocalLogTraceProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/UnitSphereCompactnessProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/UnitNormSubsequenceProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/ClosedLimitPowerProbe.lean
lake env lean probes/attempts/2026-05-19_su3_bottom_branch/IntegerApproximationProbe.lean
```

The target build completed successfully. It emitted pre-existing warnings in
unrelated modules such as `SU3Simplicity.lean` and `PointCloudBlowup.lean`, but
no errors in the touched file or saved probes.

Related collapse reference from BineuroClaw:

- `FREEZE_MANIFEST_JEPA_v3_20260509.md` records mode collapse when the three
  spatial targets were byte-identical: cosine similarity saturated to 1.000 and
  spatial divergence went to 0.
- `docs/SPATIAL_DIVERGENCE_STUDY_20260509.md` records that replacing identical
  targets with varied TPH clone weights prevented collapse: spatial divergence
  stabilized near 1.12 and the loss continued below the previous floor.
- This is not directly reusable in the Lean proof, but it is a useful analogy:
  collapse can be a diagnostic that the local geometry has become degenerate.
  For the SU3 bottom branch, the comparable missing ingredient is a local
  nondegeneracy theorem for exp near 0, turning trivial infinitesimal carrier
  into subgroup discreteness.
