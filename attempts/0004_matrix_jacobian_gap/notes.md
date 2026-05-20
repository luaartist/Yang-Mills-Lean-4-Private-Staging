# 0004 — Vector G in ℝⁿ, matrix Jacobian, quadratic-form gap

## Seed (verbatim from user, Step 1 of bridge sequence)

> *"Move from scalar to matrix. α becomes `Matrix n n ℝ`. The Jacobian at G* is `-α`. The spectral gap becomes Δ = min_i |λ_i(-α)|. This is the first theorem that could speak to a multi-mode gap. Lean target: `Matrix.eigenvalues α` has a positive lower bound."*

## Translation of "spectral gap" into a Lean-provable form

The Wightman gap a QFT actually needs is **not** a list of eigenvalues; it is a
**quadratic-form lower bound**:

  ∃ Δ > 0, ∀ δ ≠ 0,  Δ · ‖δ‖² ≤ ⟨δ, α·δ⟩.

For symmetric positive-definite α this is **equivalent** to "smallest eigenvalue ≥ Δ"
(min-max characterisation), but the quadratic-form version is the one that bolts
onto Hilbert-space machinery directly, and is provable by elementary algebra in
the diagonal case.

## What this attempt proves

1. **Parametric vector evolution**: `vecDeriv α s G = s − α·G` (with `s = S+ΔM+U−F` consolidated).
2. **Vector vacuum condition**: `vecDeriv α s G = 0 ↔ α·G = s`.
3. **Vector Jacobian (constant)**: `vecDeriv α s G − vecDeriv α s G' = −α·(G − G')`.
4. **Linearisation about a fixed point**: if `G*` satisfies `α·G* = s`, then `vecDeriv α s (G* + δ) = −α·δ`.
5. **Concrete archive instance** in dimension 3: `archiveAlpha := diag(0.1, 0.2, 0.3)`.
6. **Quadratic-form spectral gap**: `0.1 · Σᵢ δᵢ² ≤ Σᵢ δᵢ · (archiveAlpha·δ)ᵢ`. ← the multi-mode gap, value 0.1.
7. **Gap-existence packaging**: `∃ Δ > 0, ∀ δ, Δ · ‖δ‖² ≤ ⟨δ, α·δ⟩` for the archive instance.

The value `Δ = 0.1` matches the 1-D scalar gap from attempt 0002 — the multi-mode
gap is bounded below by the smallest diagonal entry, and the archive's `α = 0.1`
sits on the diagonal as the smallest mode. This is the bridge from 1-D to n-D
that the user's Step 1 asked for.

## Honesty constraints

- Still not a Wightman gap on a Hilbert space of *quantum states*. It is a
  positive-definite lower bound on a finite-dimensional symmetric form. The
  next steps (0005–0010) are needed to lift it to a Hamiltonian on ℋ.
- The diagonal choice of α is illustrative. Off-diagonal α is structurally
  identical (Hermitian ⇒ orthogonally diagonalisable ⇒ same lower bound by
  smallest eigenvalue), but the Lean proof for the abstract Hermitian case
  routes through `Matrix.IsHermitian` and is reserved for attempt 0004b if
  needed.
- α here is a constant matrix, not a function of G. A genuinely G-dependent
  α (i.e. nonlinear gauge self-coupling) is the missing nonlinearity flagged
  in attempt 0002's notes.
