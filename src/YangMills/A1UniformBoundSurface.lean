import MassGapBMethodologyBridge

noncomputable section

namespace MassGapBMethodology

/-!
# A1 Uniform-Bound Surface

This module names the genuine A1-prime uniform-bound obligation without
discharging it. The canonical-Q scaffold can satisfy this shape trivially, but
the production theorem is the analytic statement for a physics-derived family
`Q : ∀ N, Z3TernaryInvariant N`.
-/

/--
The genuine A1-prime uniform-bound obligation: every finite lattice witness in
the family has gap value at least the fold constant `cFold`.
-/
def A1UniformBoundFor (Q : ∀ N, Z3TernaryInvariant N) : Prop :=
  ∀ N, Z3Ternary.cFold ≤ (Q N).gap_value

/-- A named carrier for the A1-prime uniform-bound theorem once it is proved. -/
structure A1UniformBoundSurface (Q : ∀ N, Z3TernaryInvariant N) where
  uniform_bound : A1UniformBoundFor Q

namespace A1UniformBoundSurface

variable {Q : ∀ N, Z3TernaryInvariant N}

/-- Add a continuum gap choice to turn a uniform-bound surface into A1-prime data. -/
def toA1PrimeMethodologyObligations
    (S : A1UniformBoundSurface Q)
    (continuum_gap : { Delta : ℝ // Z3Ternary.cFold ≤ Delta }) :
    A1PrimeMethodologyObligations Q where
  uniform_bound := S.uniform_bound
  continuum_gap := continuum_gap

@[simp] theorem toA1PrimeMethodologyObligations_uniform_bound
    (S : A1UniformBoundSurface Q)
    (continuum_gap : { Delta : ℝ // Z3Ternary.cFold ≤ Delta }) :
    (S.toA1PrimeMethodologyObligations continuum_gap).uniform_bound =
      S.uniform_bound :=
  rfl

end A1UniformBoundSurface
end MassGapBMethodology

end
