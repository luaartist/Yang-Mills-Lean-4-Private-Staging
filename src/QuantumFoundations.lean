import Mathlib.Algebra.Group.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Basic
import Mathlib.Logic.Function.Basic

set_option diagnostics true
set_option diagnostics.threshold 5000

namespace MillenniumYangMillsDefs

open LieGroup

/-!
# Quantum Yang-Mills Foundations

This file defines the baseline analytic and algebraic interface used by the rest
of the development: spacetime, compact simple gauge groups, gauge fields,
Schwartz test functions, linear operators, and the basic operator transport
needed by the higher Wightman and continuum layers.

## References
- Jaffe, A., & Witten, E. "Quantum Yang-Mills Theory"
- Streater & Wightman (1964): "PCT, Spin and Statistics, and All That"
- Osterwalder & Schrader (1973, 1975): "Axioms for Euclidean Green's functions"
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable {I : ModelWithCorners 𝕜 E H}

/-- Spacetime `ℝ⁴`. -/
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)

/-- Spatial points `ℝ³` used in the Clay clustering discussion. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Decidable equality for spacetime points. -/
noncomputable instance : DecidableEq Spacetime := Classical.decEq _

/-- Use the Borel `σ`-algebra on `Spacetime = ℝ⁴`. -/
noncomputable instance : MeasurableSpace Spacetime := borel Spacetime

/-- `Spacetime` is a Borel space. -/
noncomputable instance : BorelSpace Spacetime := ⟨rfl⟩

/-- Minkowski metric with signature `(+,-,-,-)`. -/
def MinkowskiMetric (x y : Spacetime) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- Property of a set being connected. -/
def IsConnected {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  S.Nonempty ∧
    ∀ (U V : Set X), IsOpen U → IsOpen V → S ⊆ U ∪ V →
      S ∩ U ≠ ∅ → S ∩ V ≠ ∅ → S ∩ U ∩ V ≠ ∅

/-- A simple Lie group has no nontrivial connected normal subgroups. -/
class IsSimpleLieGroup (G : Type) [Group G] [TopologicalSpace G] : Prop where
  non_abelian : ¬(∀ (g h : G), g * h = h * g)
  no_normal_subgroups :
    ∀ (H : Subgroup G), H.Normal → IsConnected (H : Set G) → H = ⊥ ∨ H = ⊤

/-- Core compact gauge-group structure used by the current witness and packaging path. -/
class CompactGaugeGroup (G : Type) extends Group G, TopologicalSpace G where
  lie_algebra : Type
  norm_struct : NormedAddCommGroup lie_algebra
  space_struct : NormedSpace ℝ lie_algebra
  finite_dim : FiniteDimensional ℝ lie_algebra
  compact : CompactSpace G

/-- A compact simple gauge group. -/
class CompactSimpleGaugeGroup (G : Type) extends CompactGaugeGroup G where
  simple : IsSimpleLieGroup G

/-- Accessor for the Lie algebra of a gauge group. -/
def LieAlgebra (G : Type) [CompactGaugeGroup G] : Type :=
  CompactGaugeGroup.lie_algebra G

/-- Connection/gauge field on `ℝ⁴`. -/
structure GaugeField (G : Type) [CompactGaugeGroup G] where
  connection : Spacetime → LieAlgebra G → LieAlgebra G
  fieldStrength : Spacetime → Spacetime → LieAlgebra G → LieAlgebra G
  action : ℝ

/-- Field strength tensor. -/
def FieldStrength (G : Type) [CompactGaugeGroup G] (A : GaugeField G) :
  Spacetime → Spacetime → LieAlgebra G → LieAlgebra G :=
  A.fieldStrength

/-- Yang-Mills action functional. -/
def YangMillsAction (G : Type) [CompactGaugeGroup G] (A : GaugeField G) : ℝ :=
  A.action

/-- Schwartz space of rapidly decreasing smooth functions.

    Declared as `abbrev` so that the `TopologicalSpace`, `AddCommGroup`,
    `Module ℝ`, etc. instances from `SchwartzMap Spacetime ℝ` propagate
    transparently to downstream uses (e.g. `Fin n → SchwartzSpace`
    in the W6 `RegularityWitness`). -/
abbrev SchwartzSpace := SchwartzMap Spacetime ℝ

/-- Linear operators on a real normed space. -/
abbrev LinearOperator (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  H →L[ℝ] H

/-- Operator-valued distributions. -/
abbrev OperatorValuedDistribution (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  SchwartzSpace → LinearOperator H

/-- Property of a vacuum state. -/
def IsVacuum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω : H) (H₀ : LinearOperator H) : Prop :=
  H₀ Ω = 0

/-- Conjugation action of a unitary operator `U` on an operator `A`: `U A U⁻¹`. -/
noncomputable def conjugateOperator {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : H ≃ₗᵢ[ℝ] H) (A : LinearOperator H) : LinearOperator H :=
  (U.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (A.comp (U.symm.toContinuousLinearEquiv.toContinuousLinearMap))

/-- The linear span of vectors obtained by applying smeared fields to the vacuum. -/
def fieldGeneratedSubmodule {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : OperatorValuedDistribution H) (Ω : H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun f : SchwartzSpace => (Φ f) Ω)

end MillenniumYangMillsDefs