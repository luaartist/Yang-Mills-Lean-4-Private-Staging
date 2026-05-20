# attempts/ — Lean 4 acceptance log

This folder records iterative attempts to encode user research into Lean 4.
The discipline:

1. **Never delete an attempt.** Failures are data.
2. **Each attempt is its own numbered subfolder**:
   `NNNN_short_name/` with the files
   - `notes.md`      — the seed (verbatim user text + theorem candidates)
   - `Attempt.lean`  — the Lean encoding
   - `build.log`     — verbatim `lake env lean` output
   - `result.md`     — honest verdict: what Lean accepted, what it rejected
2. **Continuation = versioning.** If an attempt continues, copy it forward
   into the next number (e.g. `0001 → 0002_dynamic_flux_followup`).
   The earlier copy stays untouched.
3. **No claims beyond Lean's verdict.** We do not assert that Lean accepts
   anything we have not run through `lake env lean` (or a kernel check).

## Index

| # | Folder | Seed | Status |
|---|--------|------|--------|
| 0001 | `0001_dynamic_flux_formula/` | User's `G'(t) = S − α·G(t) + ΔM + U − F` (50-step iteration, archive constants) | see `result.md` |
| 0002 | `0002_fixed_point_spectral_gap/` | Vacuum = fixed point of `G'=0`; linearise α at `G*`; read off scalar gap | see `result.md` |
| 0004 | `0004_matrix_jacobian_gap/` | Vector G in ℝⁿ; α : Matrix; quadratic-form gap Δ = 1/10 for diag(0.1,0.2,0.3) | see `result.md` |
| 0005 | `0005_cartan_flux_gap/` | Flux on SU(3) Cartan `Fin 2 → ℝ` ≡ `TorusAngle`; gap Δ = 0.1 (log/Cartan route) | see `result.md` |
| 0006a | `0006a_cartan_laplacian_gap/` | Covariant Laplacian Symbol at Trivial Connection; sum of squares positivity. | see `result.md` |
| 0006b | `0006b_zero_mode_subtract/` | Zero-mode subtraction; Fourier-side coefficient gap on the Cartan torus. | see `result.md` |
| 0005b | `0005b_full_adjoint_gap/` | Full adjoint gap; Fourier-side coefficient gap extended to `AdjointVec` (8-torus). | see `result.md` |
