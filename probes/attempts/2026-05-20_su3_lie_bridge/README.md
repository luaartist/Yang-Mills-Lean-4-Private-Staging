# SU3 Lie bridge probe — 2026-05-20

This preserved probe targets the final normal-subgroup bridge after the
accumulating-sequence and discrete-branch probes landed.

## Result

`LieBridgeProbe.lean` proves a closed-carrier `Ad` wrapper:

```lean
theorem ad_invariant_closed_matrix {H : Subgroup SU3} [H.Normal]
    (h_closed : IsClosed (H : Set SU3))
    {X : SU3Matrix} (hX : X ∈ lieAlgebraOfClosedSubgroup H) (g : SU3) :
    ((g : SU3Matrix) * X * star (g : SU3Matrix)) ∈
      lieAlgebraOfClosedSubgroup H
```

It also proves the bridge payoff:

```lean
theorem subgroup_eq_top_of_nonzero_closed_carrier
    {H : Subgroup SU3} [H.Normal] (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    {X : SU3LieAlgebraModel} (hX_ne : X ≠ 0)
    (hX_mem : (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H) :
    H = ⊤
```

## Proof route

1. Existing production theorem `ad_invariant_matrix` gives `Ad`-invariance for
   the closure-based carrier `lieAlgebraOfSubgroup H`.
2. Existing production theorem
   `lieAlgebraOfSubgroup_eq_lieAlgebraOfClosedSubgroup_of_isClosed` transports
   this to the closed carrier.
3. Existing production theorem
   `mem_lieIdealOfNormalSubgroup_iff_closed_of_isClosed` puts a nonzero closed
   carrier element into `lieIdealOfNormalSubgroup H`.
4. Therefore `lieIdealOfNormalSubgroup H ≠ ⊥`.
5. `SU3Simplicity.su3_is_simple` / the registered
   `LieAlgebra.IsSimple ℝ SU3LieAlgebraModel` instance forces the ideal to be
   `⊤`.
6. Existing production theorem `subgroup_eq_top_of_lieIdeal_eq_top_of_isClosed`
   reflects `lieIdealOfNormalConnectedSubgroup H = ⊤` back to `H = ⊤`.

## Important correction

The finite center `Z3 ≤ SU(3)` has zero infinitesimal Lie carrier because it is
discrete. It is not a Case-B/nonzero-carrier subgroup. It is harmless for the
closed connected normal-subgroup theorem because connectedness excludes it via
the discrete-branch collapse.

## Validation

```bash
lake env lean probes/attempts/2026-05-20_su3_lie_bridge/LieBridgeProbe.lean
```

This command succeeded with no output.