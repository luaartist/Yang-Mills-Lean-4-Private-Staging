import QuantumFoundations

namespace MillenniumYangMillsDefs

/-!
# Quantum Yang-Mills Wightman Layer

This file builds the Wightman/QFT interface on top of
`QuantumFoundations.lean`: the Wightman axioms, local-operator interface,
short-distance package, stress tensor, operator-product expansion, and the
bundled `QuantumYangMillsTheory` record.
-/

/-- Wightman axioms for a quantum field theory. -/
class WightmanAxioms (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : OperatorValuedDistribution H) where
  poincare_group : Type
  [poincare_structure : Group poincare_group]
  unitary_rep : poincare_group →* (H ≃ₗᵢ[ℝ] H)
  action_on_tests : poincare_group → SchwartzSpace → SchwartzSpace
  action_on_tests_one : ∀ f, action_on_tests (1 : poincare_group) f = f
  action_on_tests_mul :
    ∀ g₁ g₂ f, action_on_tests (g₁ * g₂) f = action_on_tests g₁ (action_on_tests g₂ f)
  covariance :
    ∀ g f, Φ (action_on_tests g f) = conjugateOperator (unitary_rep g) (Φ f)
  hamiltonian : LinearOperator H
  is_hamiltonian_self_adjoint : IsSelfAdjoint hamiltonian
  is_hamiltonian_positive : hamiltonian.IsPositive
  spaceTranslation : Space → (H ≃ₗᵢ[ℝ] H)
  spaceTranslation_zero : spaceTranslation 0 = 1
  spaceTranslation_add :
    ∀ x y : Space, spaceTranslation (x + y) = spaceTranslation x * spaceTranslation y
  spectrum_nonneg : ∀ E, E ∈ spectrum ℝ hamiltonian → 0 ≤ E
  vacuum_energy_zero : 0 ∈ spectrum ℝ hamiltonian
  vacuum : H
  is_vacuum : IsVacuum vacuum hamiltonian
  vacuum_invariant : ∀ g, unitary_rep g vacuum = vacuum
  vacuum_spatial_invariant : ∀ x : Space, spaceTranslation x vacuum = vacuum
  vacuum_cyclic : Dense (fieldGeneratedSubmodule Φ vacuum : Set H)
  locality : ∀ (f g : SchwartzMap Spacetime ℝ),
    (∀ (x y : Spacetime),
      (MinkowskiMetric (x - y) (x - y) < 0) → f x = 0 ∨ g y = 0) →
    Φ f ∘L Φ g = Φ g ∘L Φ f

/-!
Extra structure appearing explicitly in the Clay statement (Section 4 of the PDF).

We represent “local gauge-invariant polynomials in the curvature `F` and its covariant derivatives”
as a small syntactic datatype; a full treatment would require a substantial development of
classical gauge theory and renormalized QFT.
-/

/-- A syntactic language for gauge-invariant local polynomials. -/
inductive GaugeInvariantLocalPolynomial (G : Type) : Type
  | zero : GaugeInvariantLocalPolynomial G
  | one : GaugeInvariantLocalPolynomial G
  | curvature : GaugeInvariantLocalPolynomial G
  | covDeriv : ℕ → GaugeInvariantLocalPolynomial G → GaugeInvariantLocalPolynomial G
  | add : GaugeInvariantLocalPolynomial G → GaugeInvariantLocalPolynomial G → GaugeInvariantLocalPolynomial G
  | mul : GaugeInvariantLocalPolynomial G → GaugeInvariantLocalPolynomial G → GaugeInvariantLocalPolynomial G
  | trace : GaugeInvariantLocalPolynomial G → GaugeInvariantLocalPolynomial G

instance {G : Type} : Inhabited (GaugeInvariantLocalPolynomial G) := ⟨.zero⟩

/-- Assignment of local quantum field operators to gauge-invariant local polynomials. -/
structure LocalOperatorAssignment (G : Type) (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  op : GaugeInvariantLocalPolynomial G → OperatorValuedDistribution H
  injective : Function.Injective op

/-- Vacuum expectation value of an operator. -/
noncomputable def vacuumExpectation {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω : H) (A : LinearOperator H) : ℝ :=
  inner ℝ Ω (A Ω)

/-- Ordered product of smeared field operators. -/
noncomputable def smearedProduct {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : OperatorValuedDistribution H) : List SchwartzSpace → LinearOperator H
  | [] => ContinuousLinearMap.id ℝ H
  | f :: fs => (Φ f).comp (smearedProduct Φ fs)

/-- Wightman-style correlation functional for a list of test functions. -/
noncomputable def correlation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : OperatorValuedDistribution H) (Ω : H) (fs : List SchwartzSpace) : ℝ :=
  vacuumExpectation Ω (smearedProduct Φ fs)

/-- Short-distance agreement with perturbative predictions. -/
structure ShortDistanceAgreement {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : OperatorValuedDistribution H) (Ω : H) where
  scale : ℝ → SchwartzSpace → SchwartzSpace
  prediction : ℝ → List SchwartzSpace → ℝ
  agrees :
    ∀ fs : List SchwartzSpace,
      Filter.Tendsto
        (fun ε : ℝ => correlation Φ Ω (fs.map (scale ε)) - prediction ε fs)
        (nhdsWithin (0 : ℝ) {ε : ℝ | 0 < ε})
        (nhds 0)

/-- A stress-energy tensor datum. -/
structure StressEnergyTensor (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  testDeriv : Fin 4 → SchwartzSpace → SchwartzSpace
  T : Fin 4 → Fin 4 → OperatorValuedDistribution H
  symmetric : ∀ μ ν, T μ ν = T ν μ
  conserved : ∀ ν f, (Finset.univ.sum fun μ : Fin 4 => T μ ν (testDeriv μ f)) = 0

/-- An abstract operator product expansion datum. -/
structure OperatorProductExpansion (G : Type) (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  coefficient :
    GaugeInvariantLocalPolynomial G →
      GaugeInvariantLocalPolynomial G →
        GaugeInvariantLocalPolynomial G → ℝ
  finite_support :
    ∀ A B, (Set.Finite {C : GaugeInvariantLocalPolynomial G | coefficient A B C ≠ 0})

/-- A bundled quantum Yang-Mills theory. -/
structure QuantumYangMillsTheory (G : Type) [CompactSimpleGaugeGroup G] where
  hilbertSpace : Type
  [normedAddCommGroup : NormedAddCommGroup hilbertSpace]
  [innerProductSpace : InnerProductSpace ℝ hilbertSpace]
  [completeSpace : CompleteSpace hilbertSpace]
  field_operators : OperatorValuedDistribution hilbertSpace
  wightman : WightmanAxioms hilbertSpace field_operators
  localOperators : LocalOperatorAssignment G hilbertSpace
  shortDistance : ShortDistanceAgreement field_operators wightman.vacuum
  stressTensor : StressEnergyTensor hilbertSpace
  operatorProductExpansion : OperatorProductExpansion G hilbertSpace
  localOperators_covariant :
    ∀ g p f,
      (localOperators.op p) (wightman.action_on_tests g f) =
        conjugateOperator (wightman.unitary_rep g) ((localOperators.op p) f)
  localOperators_locality :
    ∀ (p q : GaugeInvariantLocalPolynomial G) (f g : SchwartzMap Spacetime ℝ),
      (∀ (x y : Spacetime),
        (MinkowskiMetric (x - y) (x - y) < 0) → f x = 0 ∨ g y = 0) →
      (localOperators.op p f) ∘L (localOperators.op q g) =
        (localOperators.op q g) ∘L (localOperators.op p f)

attribute [instance] QuantumYangMillsTheory.normedAddCommGroup
attribute [instance] QuantumYangMillsTheory.innerProductSpace
attribute [instance] QuantumYangMillsTheory.completeSpace

/-- The chosen continuum Hamiltonian map carried by a concrete quantum Yang-Mills theory. -/
noncomputable def QuantumYangMillsTheory.continuumHamiltonianMap
    {G : Type} [CompactSimpleGaugeGroup G] (qft : QuantumYangMillsTheory G) :
    qft.hilbertSpace → qft.hilbertSpace :=
  qft.wightman.hamiltonian

/-- The promoted bounded operator realizing the chosen continuum Hamiltonian. -/
noncomputable def QuantumYangMillsTheory.continuumHamiltonianOperator
    {G : Type} [CompactSimpleGaugeGroup G] (qft : QuantumYangMillsTheory G) :
    LinearOperator qft.hilbertSpace :=
  qft.wightman.hamiltonian

/-- A local operator at a spatial point obtained by conjugating by spatial translation. -/
noncomputable def localOperatorAt {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Space → (H ≃ₗᵢ[ℝ] H)) (x : Space) (O : LinearOperator H) : LinearOperator H :=
  conjugateOperator (U x) O

/-- A centered operator has vanishing vacuum expectation value. -/
def IsCentered {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ω : H) (O : LinearOperator H) : Prop :=
  vacuumExpectation Ω O = 0

/-- A two-point function on test functions. -/
noncomputable def TwoPointFunction (G : Type) [CompactSimpleGaugeGroup G]
    (qft : QuantumYangMillsTheory G) (f g : SchwartzSpace) : ℝ :=
  correlation qft.field_operators qft.wightman.vacuum [f, g]

end MillenniumYangMillsDefs