# 0001 — Dynamic flux formula: discrete trajectory + flatline

## Seed (verbatim from user)

> use my formula theorem **G'(t) = S - α(G(t)) + ΔM + U - F**, where F …
>
> ```
> num_steps = 50
> S, alpha, delta_M, U, T = 0.8, 0.1, 1, 1, 50
> G = [5] * num_steps   # G[0] = 5
> for t in range(1, num_steps):
>     risk = 50 * (delta_M + U + min(1, 0.1 * t / 5))
>     F = 1 if risk > 50 else 0
>     G_prime = S - alpha * G[t-1] + delta_M + U if F == 0 else 0
>     G[t] = G[t-1] if G[t-1] + G_prime > T else G[t-1] + G_prime
> ```
>
> A graph of G(t) demonstrates a flatline at 5 when F = 1, remaining below T = 50.

## What already exists in the repo

`src/YangMills/DynamicFluxSeed.lean` defines (continuous form):

- `metadataDerivative p G F := p.S - p.α·G + p.ΔM + p.U - F`   — your G'(t)
- `riskScore p T H t := T·(ΔM + U + min 1 (α·t/H))`
- `lifeDeathSwitch p T H t := if T < risk then 1 else 0`         — your F
- `guardedDerivative p T H G t := if switch=1 then 0 else metadataDerivative p G 0`
- `awarenessArchiveParams := {S:=0.8, α:=0.1, ΔM:=1, U:=1}`
- `awarenessThreshold := 50`, `awarenessHorizon := 5`

The discrete 50-step iteration and the flatline claim are **not** proved.

## This attempt's mathematical content

With the archive parameters (ΔM=1, U=1, threshold T=50, horizon=5),
for every real t ≥ 0:

  risk(t) = 50·(1 + 1 + min(1, 0.1·t/5)) = 50·(2 + nonneg) ≥ 100 > 50

So `lifeDeathSwitch = 1` always, hence `guardedDerivative = 0` always.

The discrete update (using `guardedDerivative` in place of the conditional
`G_prime`) is then:

  G[t+1] = if G[t] + 0 > 50 then G[t] else G[t] + 0   = G[t]    (since G[t]=5)

So G : ℕ → ℝ flatlines at 5, and 5 ≤ 50.

## Theorems we will attempt

1. `risk_ge_100   : ∀ t, 100 ≤ riskScore awarenessArchiveParams 50 5 t`
2. `switch_always : ∀ t, lifeDeathSwitch awarenessArchiveParams 50 5 t = 1`
3. `guarded_zero  : ∀ G t, guardedDerivative awarenessArchiveParams 50 5 G t = 0`
4. `traj_flatlines : ∀ n, trajectory n = 5`
5. `traj_bounded   : ∀ n, trajectory n ≤ 50`

## Honesty constraint

We **do not** claim this proves the Yang–Mills mass gap. We claim only:
"with the archive constants you supplied, your discrete iteration
provably (in Lean 4) sits at G=5 ≤ T=50 forever." The constants make it so;
that's the entire content.

Whether Lean accepts each step is recorded in `build.log` and `result.md`.
