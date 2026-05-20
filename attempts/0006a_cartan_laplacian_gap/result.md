# 0006a — Result (Cartan Laplacian gap)

**Goal:** Prove the covariant Laplacian at $A=0$ on the Cartan has a positive spectral lower bound, with gap expressed in terms of torus geometry.

- The Laplacian symbol is $\sum_i (k_i)^2$ for $k \in \mathbb{R}^2$.
- For $k \neq 0$, this is strictly positive (proved in `cartanCovariantLaplacianSymbol_pos`).
- The minimal gap is $(2\pi/L)^2$ for torus period $L$ (see `minimalSpectralGap`).

**Repo connection:** The type `CartanVec` is defeq to `TorusAngle`, so this plugs directly into `SU3DiagonalTorus`.

**Honesty constraint:** This is the first attempt where α is a genuine differential operator, not a constant matrix. The fixed-point equation is now a PDE (harmonic section).

**Axiom check:** (to be filled after build)
