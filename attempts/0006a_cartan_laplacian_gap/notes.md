# Attempt 0006a — Cartan Covariant Laplacian Gap

**Goal:** Prove that the covariant Laplacian at trivial connection $A=0$ on the Cartan subalgebra (i.e., on `TorusAngle`) has a positive spectral lower bound, with the gap expressed in terms of the torus geometry already encoded in `SU3DiagonalTorus`.

- At $A=0$, the covariant Laplacian is $-\Delta \otimes I_2$ on $L^2(\mathbb{T}^d, \mathbb{R}^2)$.
- The spectrum is $\{|k|^2 : k \in \mathbb{Z}^d, k \neq 0\}$, so the gap is the minimal nonzero $|k|^2$.
- For a torus of period $L$, the gap is $(2\pi/L)^2$.

**Plan:**
1. Define `cartanCovariantLaplacianSymbol (k : TorusAngle) := ∑_{i=0,1} (k i)^2`.
2. Prove positivity for $k \neq 0$.
3. State the spectral gap as the minimal nonzero value, referencing the torus geometry in the repo.

**Repo hooks:**
- `TorusAngle := Fin 2 → ℝ` (defeq, from 0005).
- `SU3DiagonalTorus` for geometry.

**Honesty constraint:** This is the first attempt where α is a genuine differential operator, not a constant matrix. The fixed-point equation becomes a PDE (harmonic section).