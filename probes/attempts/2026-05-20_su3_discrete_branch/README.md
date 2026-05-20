# SU3 discrete branch probe — 2026-05-20

This preserved probe targets the next bottom-branch obligation after
`lieAlgebra_element_of_accumulating_seq` landed in production.

## Result

`DiscreteBranchProbe.lean` proves the production-shaped contrapositive route:

```lean
theorem subgroup_discreteTopology_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    DiscreteTopology H
```

It also proves the connected collapse:

```lean
theorem subgroup_eq_bot_of_connected_of_trivial_closed_lieAlgebra
    {H : Subgroup SU3} (h_closed : IsClosed (H : Set SU3))
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3))
    (h_trivial : ∀ X : SU3LieAlgebraModel,
      (X : SU3Matrix) ∈ lieAlgebraOfClosedSubgroup H → X = 0) :
    H = ⊥
```

## Proof route

1. If the identity is not isolated in `H`, choose `seq n ∈ H ∩ ball 1 (1/(n+1))`
   with `seq n ≠ 1`.
2. The metric estimate gives `seq n → 1`.
3. Production theorem `lieAlgebra_element_of_accumulating_seq` then gives a
   nonzero `X : SU3LieAlgebraModel` in `lieAlgebraOfClosedSubgroup H`.
4. This contradicts the trivial-carrier hypothesis, so the identity is isolated.
5. Production theorem `subgroup_discreteTopology_of_mem_nhds_one_isolated`
   gives `DiscreteTopology H`.
6. Production theorem `subgroup_eq_bot_of_connected_of_discrete` gives `H = ⊥`
   under connectedness.

## Important correction

The standalone claim "closed normal discrete subgroup of `SU3` is trivial" is
not valid without connectedness: the center of `SU(3)` is the nontrivial finite
`Z3`. The connected theorem does not need that false claim. It only needs the
proved zero-carrier-to-discreteness route plus connectedness.

## Validation

```bash
lake env lean probes/attempts/2026-05-20_su3_discrete_branch/DiscreteBranchProbe.lean
```

This command succeeded with no output.