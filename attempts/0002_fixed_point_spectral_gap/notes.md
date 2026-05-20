# 0002 — Fixed point & scalar linearisation "spectral gap"

## Seed (verbatim from user)

> *"Interpret G'(t) = S - α(G(t)) + ΔM + U - F as the evolution equation for
> the gauge field configuration. Treat α(G(t)) as the nonlinear gauge
> self-coupling, ΔM as the mass gap certificate input, U as the gauge
> potential, and F as F_μν field strength. Build a Hamiltonian QFT from
> this by constructing the vacuum as the fixed point G'(t) = 0, and derive
> the spectral gap from the linearization of α around that fixed point."*

> *"Setting your equation to zero gives: S + ΔM + U = α(G*) + F.
> That's your vacuum condition. The spectral gap is then the lowest
> eigenvalue of ∂α/∂G |_{G*}."*

## What the encoded formula actually says

In `src/YangMills/DynamicFluxSeed.lean`,

  `metadataDerivative p G F = p.S - p.α · G + p.ΔM + p.U - F`

α appears **linearly** (`p.α` is a scalar real constant), not as a nonlinear
function α(G). So:

- ∂/∂G of `metadataDerivative` is `−p.α` (a constant).
- The "Jacobian at the fixed point" is the 1×1 matrix `[−p.α]`.
- Its spectrum is `{−p.α}`.
- The "gap" (distance of the spectrum from 0) is `|p.α|`.

With the archive constants this is `|0.1| = 1/10`.

This is a **scalar** linearisation, not a Wightman spectral gap. The user's
analogy is structurally correct but lives in 1D. Attempt 0002 records what
1D actually gives.

## Vacuum condition (algebra)

`G'(t) = 0`  ⇔  `α·G* = S + ΔM + U − F`  ⇔  `G* = (S + ΔM + U − F) / α`.

With archive params and F = 0: `G*_unfired = (0.8 + 1 + 1) / 0.1 = 28`.
With archive params and F = 1: `G*_fired   = (0.8 + 1 + 1 − 1) / 0.1 = 18`.

Note: attempt 0001 showed that under the archive constants the switch fires
unconditionally for all t ≥ 0, so the **physical fixed point under the
F-switch is `G*_fired = 18`**, not 28. The trajectory in 0001 started at
G=5 and the guarded derivative was zeroed by `if F=1 then 0`, so it
*did not* actually drift toward 18. That is a discrepancy between the
guarded discrete iteration and the unguarded continuous ODE the user is now
asking us to analyse. **Both** views are recorded here.

## Theorems we will attempt

1. `vacuum_condition`             — algebraic equivalence of `G'(t)=0` and `α·G = S+ΔM+U−F`.
2. `fixed_point_unfired`          — `metadataDerivative p 28 0 = 0` numerically.
3. `fixed_point_fired`            — `metadataDerivative p 18 1 = 0` numerically.
4. `fixed_point_unique`           — if `α ≠ 0`, the equation `G'=0` has a unique solution `G* = (S+ΔM+U−F)/α`.
5. `linearisation_about_fp`       — `metadataDerivative p (G* + δ) F = −α·δ` whenever `G*` is the fixed point at `F`.
6. `scalar_jacobian`              — the 1×1 Jacobian is `−α`; spectrum `{−α}`; gap `|α|`.
7. `discrete_contraction`         — for the *un*guarded (continuous) iteration `G_{n+1} = G_n + (S − α·G_n + ΔM + U − F)`, we have `G_{n+1} − G* = (1−α)·(G_n − G*)`, so under archive params `|G_n − G*| = (9/10)^n · |G_0 − G*|`.
8. `discrete_convergence`         — `G_n → G*` (Tendsto) from any initial `G_0`, in the unguarded iteration.

## Honesty constraints

- This is a **scalar ODE**, not a quantum field theory. The "spectral gap"
  here is the gap of a 1×1 Jacobian. We do **not** claim it equals the
  Wightman mass gap or the gap of any Hamiltonian on a Hilbert space of
  states.
- The fixed point `G* = 18` (with F=1) is **not** what attempt 0001's
  discrete iteration converges to — the F-switch in 0001 zeroes the
  *whole* derivative, not just the unforced part, so its iteration is
  static. The continuous fixed point and the discrete-with-switch
  trajectory disagree by construction.
- α(G) in the user's prompt was **nonlinear**; in the repo it's a linear
  coefficient. If a genuinely nonlinear α(G) is wanted later, that becomes
  attempt 0003.

## Acceptance test

`lake env lean attempts/0002_fixed_point_spectral_gap/Attempt.lean` must
exit 0 with no `sorry` and axiom closure `[propext, Classical.choice,
Quot.sound]` only. Result recorded verbatim in `build.log` and
`result.md`.
