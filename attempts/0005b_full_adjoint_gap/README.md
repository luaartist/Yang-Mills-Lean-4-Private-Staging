# 0005b: Full adjoint gap (beyond Cartan)

- Goal: Prove the spectral gap for the covariant Laplacian on the full adjoint representation, not just the Cartan torus.
- This is the honest physics step, extending the Cartan result to the full SU(3) adjoint action.
- The proof should show that for any function orthogonal to the constant mode, the Laplacian eigenvalue is bounded below by (2π/L)^2 (or the correct adjoint value).
- Plan:
	1. Define the adjoint structure and zero mode.
	2. State and prove the minimal eigenvalue bound.
	3. Bridge to repo types as in 0005/0006a.

## Scaffolded objects

- `AdjointVec := Fin 8 → ℝ` (placeholder for full adjoint)
- `minimalAdjointLaplacianEigenvalue (L : ℝ) : ℝ` (to be refined)
- `adjointLaplacian_gap_zero_mode` theorem (stated, proof body sorry)

## Next steps
- Make the adjoint structure explicit and bridge to repo types.
- Expand the proof body, making all variable instantiations and side conditions explicit.
- Document all analytic objects and ensure axiom closure.
