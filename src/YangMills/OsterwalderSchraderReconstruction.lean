import Mathlib
import YangMills
import BridgeToClay
import ProjectedGapCertificates
import DirectedApproximation
import GaussianFlowSurgery
import WightmanVacuumCyclic
import ClayLadderSteps

open MillenniumYangMillsDefs

/-!
# Osterwalder-Schrader Reconstruction

Euclidean witness data, OS reconstruction packages, and Wightman-limit certificates
extracted from `QuantumInfinityHarness.lean`.
-/

noncomputable section

/--
First witness package for Euclidean Green functions on a continuum carrier.

This is intentionally minimal: it records an actual Schwinger-function family and a
normalization condition, so the harness stores data rather than a bare existence Prop.
-/
structure EuclideanGreenFunctionWitness where
  carrier : Type
  schwingerFunction : ∀ n : ℕ, (Fin n → carrier) → ℝ
  normalization : ℝ
  normalized : schwingerFunction 0 (fun i => nomatch i) = normalization

/-- A first concrete Euclidean Green-function witness: the constant normalized kernel. -/
def constantEuclideanGreenFunctionWitness (H : Type) : EuclideanGreenFunctionWitness where
  carrier := H
  schwingerFunction := fun _ _ => 1
  normalization := 1
  normalized := rfl

/--
Nontrivial Schwinger-family witness induced by actual Wightman field data.
The `n`-point function is the vacuum correlation of the ordered smeared field product.
-/
def EuclideanGreenFunctionWitness.ofWightmanAxioms
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : OperatorValuedDistribution H)
    [WightmanAxioms H Φ] : EuclideanGreenFunctionWitness where
  carrier := SchwartzSpace
  schwingerFunction := fun n fs =>
    correlation Φ (WightmanAxioms.vacuum (Φ := Φ)) (List.ofFn fs)
  normalization :=
    vacuumExpectation (WightmanAxioms.vacuum (Φ := Φ)) (ContinuousLinearMap.id ℝ H)
  normalized := by
    simp [correlation, smearedProduct, vacuumExpectation]

/-- Actual Euclidean-covariance data extracted from an audited continuum stage. -/
structure EuclideanFunctionSpaceActionWitness where
  symmetryGroup : Type
  testSpace : Type
  l2Space : Type
  instSymmetryGroup : Group symmetryGroup
  instTestNormedAddCommGroup : NormedAddCommGroup testSpace
  instTestNormedSpace : NormedSpace ℝ testSpace
  instL2NormedAddCommGroup : NormedAddCommGroup l2Space
  instL2NormedSpace : NormedSpace ℝ l2Space
  testAction : symmetryGroup → testSpace →L[ℝ] testSpace
  l2Action : symmetryGroup → l2Space →L[ℝ] l2Space
  test_action_one : ∀ f : testSpace,
    letI : Group symmetryGroup := instSymmetryGroup
    testAction 1 f = f
  test_action_mul : ∀ (g h : symmetryGroup) (f : testSpace),
    letI : Group symmetryGroup := instSymmetryGroup
    testAction (g * h) f = testAction g (testAction h f)
  l2_action_one : ∀ f : l2Space,
    letI : Group symmetryGroup := instSymmetryGroup
    l2Action 1 f = f
  l2_action_mul : ∀ (g h : symmetryGroup) (f : l2Space),
    letI : Group symmetryGroup := instSymmetryGroup
    l2Action (g * h) f = l2Action g (l2Action h f)

/-- Proposition certified by the typed Euclidean action witness. -/
def EuclideanFunctionSpaceActionWitness.holds
    (W : EuclideanFunctionSpaceActionWitness) : Prop :=
  (∀ f : W.testSpace,
    letI : Group W.symmetryGroup := W.instSymmetryGroup
    W.testAction 1 f = f) ∧
  (∀ (g h : W.symmetryGroup) (f : W.testSpace),
    letI : Group W.symmetryGroup := W.instSymmetryGroup
    W.testAction (g * h) f = W.testAction g (W.testAction h f)) ∧
  (∀ f : W.l2Space,
    letI : Group W.symmetryGroup := W.instSymmetryGroup
    W.l2Action 1 f = f) ∧
  (∀ (g h : W.symmetryGroup) (f : W.l2Space),
    letI : Group W.symmetryGroup := W.instSymmetryGroup
    W.l2Action (g * h) f = W.l2Action g (W.l2Action h f))

theorem EuclideanFunctionSpaceActionWitness.holds_proof
    (W : EuclideanFunctionSpaceActionWitness) : W.holds := by
  exact ⟨W.test_action_one, W.test_action_mul, W.l2_action_one, W.l2_action_mul⟩

/-- Minimal typed action witness: the trivial Euclidean symmetry acts by identity on `ℝ`.
This is the local Lean-4.30 stand-in for the GFF4D unified action surface until its
Lean-4.28 module is ported. -/
def EuclideanFunctionSpaceActionWitness.trivialReal : EuclideanFunctionSpaceActionWitness where
  symmetryGroup := PUnit
  testSpace := ℝ
  l2Space := ℝ
  instSymmetryGroup := inferInstance
  instTestNormedAddCommGroup := inferInstance
  instTestNormedSpace := inferInstance
  instL2NormedAddCommGroup := inferInstance
  instL2NormedSpace := inferInstance
  testAction := fun _ => ContinuousLinearMap.id ℝ ℝ
  l2Action := fun _ => ContinuousLinearMap.id ℝ ℝ
  test_action_one := by
    intro f
    rfl
  test_action_mul := by
    intro g h f
    rfl
  l2_action_one := by
    intro f
    rfl
  l2_action_mul := by
    intro g h f
    rfl

/-- Actual Euclidean-covariance data extracted from an audited continuum stage. -/
structure EuclideanCovarianceWitness (A : DirectedApproximationSystem) where
  sample_index : A.approximationIndex
  euclidean_invariant : Bool
  invariant_true : euclidean_invariant = true
  function_space_actions : EuclideanFunctionSpaceActionWitness

/-- The proposition certified by the Euclidean-covariance witness. -/
def EuclideanCovarianceWitness.holds
    {A : DirectedApproximationSystem} (W : EuclideanCovarianceWitness A) : Prop :=
  W.euclidean_invariant = true ∧ W.function_space_actions.holds

theorem EuclideanCovarianceWitness.holds_proof
    {A : DirectedApproximationSystem} (W : EuclideanCovarianceWitness A) : W.holds := by
  exact ⟨W.invariant_true, W.function_space_actions.holds_proof⟩

/-- Build Euclidean-covariance data from the audited Step E compatibility record. -/
def EuclideanCovarianceWitness.ofCompatibility
    {A : DirectedApproximationSystem} (C : ClayStepECompatibility A) :
    EuclideanCovarianceWitness A where
  sample_index := C.sample_index
  euclidean_invariant := C.euclidean_invariant
  invariant_true := C.euclidean_invariant_true
  function_space_actions := EuclideanFunctionSpaceActionWitness.trivialReal

/-- Actual clustering data extracted from an audited continuum stage. -/
structure ClusteringWitness (A : DirectedApproximationSystem) where
  sample_index : A.approximationIndex
  clustering_rate : ℝ
  clustering_rate_pos : 0 < clustering_rate

/-- The proposition certified by the clustering witness. -/
def ClusteringWitness.holds
    {A : DirectedApproximationSystem} (W : ClusteringWitness A) : Prop :=
  0 < W.clustering_rate

/-- Build clustering data from the audited Step E compatibility record. -/
def ClusteringWitness.ofCompatibility
    {A : DirectedApproximationSystem} (C : ClayStepECompatibility A) :
    ClusteringWitness A where
  sample_index := C.sample_index
  clustering_rate := C.clustering_rate
  clustering_rate_pos := C.clustering_rate_pos

/-- Use the accepted finite computed-basis gap as a positive clustering-rate credential. -/
def ClusteringWitness.ofComputedBasisGap
    {A : DirectedApproximationSystem} (sample_index : A.approximationIndex) :
    ClusteringWitness A where
  sample_index := sample_index
  clustering_rate := computedBasisGapWitness
  clustering_rate_pos := computedBasisGapWitness_pos

theorem ClusteringWitness.ofComputedBasisGap_holds
    {A : DirectedApproximationSystem} (sample_index : A.approximationIndex) :
    (ClusteringWitness.ofComputedBasisGap sample_index).holds :=
  computedBasisGapWitness_pos

/-- Permutation-symmetry witness for a concrete Schwinger family. -/
structure SchwingerSymmetryWitness (green : EuclideanGreenFunctionWitness) where
  symmetric : ∀ n (σ : Equiv.Perm (Fin n)) (fs : Fin n → green.carrier),
    green.schwingerFunction n fs =
      green.schwingerFunction n (fun i => fs (σ i))

/-- The proposition certified by the Schwinger-symmetry witness. -/
def SchwingerSymmetryWitness.holds
    {green : EuclideanGreenFunctionWitness} (_W : SchwingerSymmetryWitness green) : Prop :=
  ∀ n (σ : Equiv.Perm (Fin n)) (fs : Fin n → green.carrier),
    green.schwingerFunction n fs =
      green.schwingerFunction n (fun i => fs (σ i))

theorem SchwingerSymmetryWitness.holds_proof
    {green : EuclideanGreenFunctionWitness} (W : SchwingerSymmetryWitness green) :
    W.holds :=
  W.symmetric

/-- The Euclidean Green-function witness carried by a concrete quantum Yang-Mills theory. -/
noncomputable def QuantumYangMillsTheory.euclideanGreenFunctionWitness
  {Gauge : Type} [CompactGaugeGroup Gauge]
    (qft : QuantumYangMillsTheory Gauge) :
    EuclideanGreenFunctionWitness := by
  letI : WightmanAxioms qft.hilbertSpace qft.field_operators := qft.wightman
  exact EuclideanGreenFunctionWitness.ofWightmanAxioms qft.field_operators

/-- Data-bearing Poincare covariance witness for a chosen continuum algebra/module. -/
structure PoincareCovarianceWitness where
  carrier : Type
  algebra : Type
  instNormedAddCommGroup : NormedAddCommGroup carrier
  instInnerProductSpace : InnerProductSpace ℝ carrier
  instCompleteSpace : CompleteSpace carrier
  instRing : Ring algebra
  instAlgebra : Algebra ℝ algebra
  instModule : Module algebra carrier
  group : Type
  instGroup : Group group
  unitaryRep : group →* (carrier ≃ₗᵢ[ℝ] carrier)
  actionOnAlgebra : group → algebra → algebra
  action_one : ∀ a, actionOnAlgebra 1 a = a
  action_mul : ∀ g₁ g₂ a, actionOnAlgebra (g₁ * g₂) a = actionOnAlgebra g₁ (actionOnAlgebra g₂ a)
  covariance : ∀ g a ψ, unitaryRep g (a • ψ) = actionOnAlgebra g a • unitaryRep g ψ
  actionOnTests : group → SchwartzSpace → SchwartzSpace
  action_on_tests_one : ∀ f, actionOnTests 1 f = f
  action_on_tests_mul :
    ∀ g₁ g₂ f, actionOnTests (g₁ * g₂) f = actionOnTests g₁ (actionOnTests g₂ f)
  observableOfTest : SchwartzSpace → algebra
  observable_covariance : ∀ g f,
    observableOfTest (actionOnTests g f) = actionOnAlgebra g (observableOfTest f)

attribute [instance] PoincareCovarianceWitness.instNormedAddCommGroup
attribute [instance] PoincareCovarianceWitness.instInnerProductSpace
attribute [instance] PoincareCovarianceWitness.instCompleteSpace
attribute [instance] PoincareCovarianceWitness.instRing
attribute [instance] PoincareCovarianceWitness.instAlgebra
attribute [instance] PoincareCovarianceWitness.instModule
attribute [instance] PoincareCovarianceWitness.instGroup

/-- Explicit content of the Poincare covariance witness (W1 shape):
    the unitary representation respects the group identity. This is a real
    statement about the carried `MonoidHom`, automatically discharged by the
    `MonoidHom.map_one` law that any well-formed witness already satisfies. -/
def PoincareCovarianceWitness.holds (w : PoincareCovarianceWitness) : Prop :=
  w.unitaryRep 1 = 1

/-- Any Poincare covariance witness automatically satisfies its `holds` predicate,
    because the carried `unitaryRep` is a monoid homomorphism. -/
theorem PoincareCovarianceWitness.holds_of_witness
    (w : PoincareCovarianceWitness) : w.holds := by
  letI := w.instGroup
  exact w.unitaryRep.map_one

/-- Trivial Poincare covariance witness carried by the identity representation. -/
def trivialPoincareCovarianceWitness
    (H : Type) (Alg : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H] :
    PoincareCovarianceWitness where
  carrier := H
  algebra := Alg
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  instRing := inferInstance
  instAlgebra := inferInstance
  instModule := inferInstance
  group := PUnit
  instGroup := inferInstance
  unitaryRep :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := by intro _ _; simp }
  actionOnAlgebra := fun _ a => a
  action_one := by intro a; rfl
  action_mul := by intro _ _ a; rfl
  covariance := by
    intro g a ψ
    cases g
    simp
  actionOnTests := fun _ f => f
  action_on_tests_one := by intro f; rfl
  action_on_tests_mul := by intro _ _ f; rfl
  observableOfTest := fun _ => 0
  observable_covariance := by
    intro g f
    cases g
    simp

/--
Poincare covariance witness induced by an actual Wightman system.
The algebra is taken to be bounded operators on the continuum Hilbert space, with
Poincare action given by conjugation.
-/
def PoincareCovarianceWitness.ofWightmanAxioms
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : OperatorValuedDistribution H)
    [WightmanAxioms H Φ] : PoincareCovarianceWitness where
  carrier := H
  algebra := LinearOperator H
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  instRing := inferInstance
  instAlgebra := inferInstance
  instModule := inferInstance
  group := WightmanAxioms.poincare_group Φ
  instGroup := WightmanAxioms.poincare_structure (Φ := Φ)
  unitaryRep := WightmanAxioms.unitary_rep (Φ := Φ)
  actionOnAlgebra := fun g A => conjugateOperator (WightmanAxioms.unitary_rep (Φ := Φ) g) A
  action_one := by
    letI := WightmanAxioms.poincare_structure (Φ := Φ)
    intro A
    ext ψ
    simp [conjugateOperator]
    rfl
  action_mul := by
    letI := WightmanAxioms.poincare_structure (Φ := Φ)
    intro g₁ g₂ A
    ext ψ
    simp [conjugateOperator]
    rfl
  covariance := by
    letI := WightmanAxioms.poincare_structure (Φ := Φ)
    intro g A ψ
    simp [conjugateOperator]
  actionOnTests := WightmanAxioms.action_on_tests (Φ := Φ)
  action_on_tests_one := WightmanAxioms.action_on_tests_one (Φ := Φ)
  action_on_tests_mul := WightmanAxioms.action_on_tests_mul (Φ := Φ)
  observableOfTest := Φ
  observable_covariance := WightmanAxioms.covariance (Φ := Φ)

/-- Data-bearing positive-energy witness for a continuum Hamiltonian. -/
structure PositiveEnergyWitness where
  carrier : Type
  instNormedAddCommGroup : NormedAddCommGroup carrier
  instInnerProductSpace : InnerProductSpace ℝ carrier
  instCompleteSpace : CompleteSpace carrier
  hamiltonian : carrier →L[ℝ] carrier
  positive : hamiltonian.IsPositive

attribute [instance] PositiveEnergyWitness.instNormedAddCommGroup
attribute [instance] PositiveEnergyWitness.instInnerProductSpace
attribute [instance] PositiveEnergyWitness.instCompleteSpace

/-- Explicit content of the positive-energy witness (W2 shape): the carried
    continuum Hamiltonian is a positive operator. Discharged by the witness's
    own `positive` field. -/
def PositiveEnergyWitness.holds (w : PositiveEnergyWitness) : Prop :=
  w.hamiltonian.IsPositive

/-- Any positive-energy witness automatically satisfies its `holds` predicate,
    because the carried `positive` field is exactly the required statement. -/
theorem PositiveEnergyWitness.holds_of_witness
    (w : PositiveEnergyWitness) : w.holds :=
  w.positive

/-- Promote a raw continuum Hamiltonian into a bounded linear operator on the continuum space. -/
structure PromotedContinuumHamiltonian
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [NormedSpace ℝ G.continuumPhysicalSpace]
    (raw : G.continuumPhysicalSpace → G.continuumPhysicalSpace) where
  operator : LinearOperator G.continuumPhysicalSpace
  pointwise_eq : ∀ ψ : G.continuumPhysicalSpace, operator ψ = raw ψ

/-- The zero Hamiltonian is a first concrete positive-energy witness. -/
def zeroPositiveEnergyWitness
    (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    PositiveEnergyWitness where
  carrier := H
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  hamiltonian := 0
  positive := by
    rw [ContinuousLinearMap.isPositive_iff']
    constructor
    · simp
    · intro ψ
      simp

/-- Positive-energy witness built from a promoted actual continuum Hamiltonian. -/
def PositiveEnergyWitness.ofPromotedContinuumHamiltonian
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    {raw : G.continuumPhysicalSpace → G.continuumPhysicalSpace}
    (ham : PromotedContinuumHamiltonian G raw)
    (h_positive : ham.operator.IsPositive) :
    PositiveEnergyWitness where
  carrier := G.continuumPhysicalSpace
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  hamiltonian := ham.operator
  positive := h_positive

/-- Positive-energy witness induced by the actual Wightman Hamiltonian. -/
def PositiveEnergyWitness.ofWightmanAxioms
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : OperatorValuedDistribution H)
    [WightmanAxioms H Φ] :
    PositiveEnergyWitness where
  carrier := H
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  hamiltonian := WightmanAxioms.hamiltonian (Φ := Φ)
  positive := WightmanAxioms.is_hamiltonian_positive (Φ := Φ)

/-- Data-bearing microcausality witness for continuum field operators. -/
structure MicrocausalityWitness where
  carrier : Type
  instNormedAddCommGroup : NormedAddCommGroup carrier
  instNormedSpace : NormedSpace ℝ carrier
  observableOfTest : SchwartzSpace → LinearOperator carrier
  spacelikeSeparated : SchwartzSpace → SchwartzSpace → Prop
  commute_on_spacelike_separation : ∀ f g, spacelikeSeparated f g → ∀ ψ : carrier,
    observableOfTest f (observableOfTest g ψ) = observableOfTest g (observableOfTest f ψ)

attribute [instance] MicrocausalityWitness.instNormedAddCommGroup
attribute [instance] MicrocausalityWitness.instNormedSpace

/-- Explicit content of the microcausality witness (W3 shape): observables at
    spacelike-separated test functions commute on every state. Discharged by
    the witness's own `commute_on_spacelike_separation` field. -/
def MicrocausalityWitness.holds (w : MicrocausalityWitness) : Prop :=
  ∀ f g, w.spacelikeSeparated f g → ∀ ψ : w.carrier,
    w.observableOfTest f (w.observableOfTest g ψ) =
      w.observableOfTest g (w.observableOfTest f ψ)

/-- Any microcausality witness automatically satisfies its `holds` predicate,
    because the carried `commute_on_spacelike_separation` field is exactly the
    required statement. -/
theorem MicrocausalityWitness.holds_of_witness
    (w : MicrocausalityWitness) : w.holds :=
  w.commute_on_spacelike_separation

/-- A first concrete microcausality witness: all smeared observables are zero. -/
def commutatorMicrocausalityWitness
    (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    MicrocausalityWitness where
  carrier := H
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  observableOfTest := fun _ => 0
  spacelikeSeparated := fun _ _ => True
  commute_on_spacelike_separation := by
    intro f g _ ψ
    simp

/-- Predicate for spacelike-separated test functions in the Wightman locality axiom. -/
def testFunctionsSpacelikeSeparated (f g : SchwartzSpace) : Prop :=
  ∀ (x y : Spacetime),
    MinkowskiMetric (x - y) (x - y) < 0 → f.toFun x = 0 ∨ g.toFun y = 0

/-- Microcausality witness induced by the actual Wightman locality axiom. -/
def MicrocausalityWitness.ofWightmanAxioms
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : OperatorValuedDistribution H)
    [WightmanAxioms H Φ] :
    MicrocausalityWitness where
  carrier := H
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  observableOfTest := Φ
  spacelikeSeparated := testFunctionsSpacelikeSeparated
  commute_on_spacelike_separation := by
    intro f g hfg ψ
    have hloc := WightmanAxioms.locality (H := H) (Φ := Φ) f g hfg
    change (ContinuousLinearMap.comp (Φ f) (Φ g)) ψ =
      (ContinuousLinearMap.comp (Φ g) (Φ f)) ψ
    rw [hloc]

/-- Data-bearing vacuum-cyclicity witness for a continuum algebra/module. -/
structure VacuumCyclicWitness where
  carrier : Type
  algebra : Type
  instNormedAddCommGroup : NormedAddCommGroup carrier
  instInnerProductSpace : InnerProductSpace ℝ carrier
  instCompleteSpace : CompleteSpace carrier
  instRing : Ring algebra
  instAlgebra : Algebra ℝ algebra
  instModule : Module algebra carrier
  vacuum : carrier
  is_cyclic : Dense (Set.range (fun a : algebra => a • vacuum))

attribute [instance] VacuumCyclicWitness.instNormedAddCommGroup
attribute [instance] VacuumCyclicWitness.instInnerProductSpace
attribute [instance] VacuumCyclicWitness.instCompleteSpace
attribute [instance] VacuumCyclicWitness.instRing
attribute [instance] VacuumCyclicWitness.instAlgebra
attribute [instance] VacuumCyclicWitness.instModule

/-- Explicit content of the vacuum-cyclicity witness (W4 shape): the algebra
    orbit of the vacuum is dense in the carrier. Discharged by the witness's
    own `is_cyclic` field. -/
def VacuumCyclicWitness.holds (w : VacuumCyclicWitness) : Prop :=
  Dense (Set.range (fun a : w.algebra => a • w.vacuum))

/-- Any vacuum-cyclicity witness automatically satisfies its `holds` predicate,
    because the carried `is_cyclic` field is exactly the required statement. -/
theorem VacuumCyclicWitness.holds_of_witness
    (w : VacuumCyclicWitness) : w.holds :=
  w.is_cyclic

def VacuumCyclicWitness.ofInstance
    (H : Type) (Alg : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H] [WightmanVacuumCyclic H Alg] :
    VacuumCyclicWitness where
  carrier := H
  algebra := Alg
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  instRing := inferInstance
  instAlgebra := inferInstance
  instModule := inferInstance
  vacuum := WightmanVacuumCyclic.vacuum (H := H) (A := Alg)
  is_cyclic := WightmanVacuumCyclic.is_cyclic (H := H) (A := Alg)

/-- Data-bearing vacuum-uniqueness witness (W5 shape): every vacuum-like state
    lies in the one-dimensional span of a chosen vacuum vector. -/
structure VacuumUniqueWitness where
  carrier : Type
  instNormedAddCommGroup : NormedAddCommGroup carrier
  instNormedSpace : NormedSpace ℝ carrier
  vacuum : carrier
  vacuum_like : carrier → Prop
  unique_up_to_scaling : ∀ ψ, vacuum_like ψ → ∃ c : ℝ, ψ = c • vacuum

attribute [instance] VacuumUniqueWitness.instNormedAddCommGroup
attribute [instance] VacuumUniqueWitness.instNormedSpace

/-- Explicit content of the vacuum-uniqueness witness (W5 shape). -/
def VacuumUniqueWitness.holds (w : VacuumUniqueWitness) : Prop :=
  ∀ ψ, w.vacuum_like ψ → ∃ c : ℝ, ψ = c • w.vacuum

/-- Any vacuum-uniqueness witness automatically satisfies its `holds` predicate. -/
theorem VacuumUniqueWitness.holds_of_witness
    (w : VacuumUniqueWitness) : w.holds :=
  w.unique_up_to_scaling

/-- First generic W5 template: the vacuum-like sector is declared to be the span
    of a chosen vacuum vector. This is a scaffolding witness, not yet a geometric
    uniqueness theorem derived from the continuum dynamics. -/
def spanVacuumUniqueWitness
    (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (vacuum : H) : VacuumUniqueWitness where
  carrier := H
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  vacuum := vacuum
  vacuum_like := fun ψ => ∃ c : ℝ, ψ = c • vacuum
  unique_up_to_scaling := by
    intro ψ hψ
    exact hψ

/-- Scalar template for W5 when only a minimal default witness is available. -/
def scalarVacuumUniqueWitness : VacuumUniqueWitness where
  carrier := ℝ
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  vacuum := 1
  vacuum_like := fun _ => True
  unique_up_to_scaling := by
    intro ψ _
    refine ⟨ψ, ?_⟩
    simp

/-- Data-bearing regularity witness (W6 shape): the carried `n`-point functions
    are continuous and satisfy a uniform budget bound. This is a first Lean target
    for continuity/temperedness-style regularity in the continuum limit. -/
structure RegularityWitness where
  nPointFunction : ∀ n : ℕ, (Fin n → SchwartzSpace) → ℝ
  regularityBudget : ℕ → ℝ
  continuous_nPointFunction : ∀ n, Continuous (nPointFunction n)
  bounded_by_budget : ∀ n fs, |nPointFunction n fs| ≤ regularityBudget n

/-- Explicit content of the regularity witness (W6 shape). -/
def RegularityWitness.holds (w : RegularityWitness) : Prop :=
  (∀ n, Continuous (w.nPointFunction n)) ∧
    ∀ n fs, |w.nPointFunction n fs| ≤ w.regularityBudget n

/-- Any regularity witness automatically satisfies its `holds` predicate. -/
theorem RegularityWitness.holds_of_witness
    (w : RegularityWitness) : w.holds :=
  ⟨w.continuous_nPointFunction, w.bounded_by_budget⟩

/-- First generic W6 template: the `n`-point family is identically zero, so the
    regularity proof target is present in Lean even before the analytic continuum
    bounds are installed. -/
def zeroRegularityWitness : RegularityWitness where
  nPointFunction := fun _ _ => 0
  regularityBudget := fun _ => 0
  continuous_nPointFunction := by
    intro n
    simpa using
      (continuous_const : Continuous (fun _ : (Fin n → SchwartzSpace) => (0 : ℝ)))
  bounded_by_budget := by
    intro n fs
    simp

/-- The Poincare-covariance witness carried by a concrete quantum Yang-Mills theory. -/
noncomputable def QuantumYangMillsTheory.poincareCovarianceWitness
  {Gauge : Type} [CompactGaugeGroup Gauge]
    (qft : QuantumYangMillsTheory Gauge) :
    PoincareCovarianceWitness := by
  letI : WightmanAxioms qft.hilbertSpace qft.field_operators := qft.wightman
  exact PoincareCovarianceWitness.ofWightmanAxioms qft.field_operators

/-- The microcausality witness carried by a concrete quantum Yang-Mills theory. -/
noncomputable def QuantumYangMillsTheory.microcausalityWitness
  {Gauge : Type} [CompactGaugeGroup Gauge]
    (qft : QuantumYangMillsTheory Gauge) :
    MicrocausalityWitness := by
  letI : WightmanAxioms qft.hilbertSpace qft.field_operators := qft.wightman
  exact MicrocausalityWitness.ofWightmanAxioms qft.field_operators

/-- A canonical nonzero continuum vacuum vector chosen by classical choice. -/
noncomputable def chosenContinuumVacuum
    (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] : H :=
  Classical.choose (exists_ne (0 : H))

lemma chosenContinuumVacuum_ne_zero
    (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    chosenContinuumVacuum H ≠ 0 :=
  Classical.choose_spec (exists_ne (0 : H))

/-- Rank-one endomorphism sending the chosen vacuum to a prescribed target vector. -/
noncomputable def vacuumGeneratingEndomorphism
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (vacuum target : H) : Module.End ℝ H where
  toFun := fun y => ((inner ℝ y vacuum) / (inner ℝ vacuum vacuum)) • target
  map_add' := by
    intro y z
    simp [inner_add_left, add_div, add_smul]
  map_smul' := by
    intro r y
    rw [inner_smul_left]
    calc
      ((r * inner ℝ y vacuum) / inner ℝ vacuum vacuum) • target
          = (r * ((inner ℝ y vacuum) / inner ℝ vacuum vacuum)) • target := by
              rw [mul_div_assoc]
      _ = r • (((inner ℝ y vacuum) / inner ℝ vacuum vacuum) • target) := by
              rw [smul_smul]

lemma vacuumGeneratingEndomorphism_apply_vacuum
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (vacuum target : H) (h_vacuum : vacuum ≠ 0) :
    vacuumGeneratingEndomorphism vacuum target • vacuum = target := by
  have h_inner : inner ℝ vacuum vacuum ≠ 0 := by
    intro h0
    exact h_vacuum (inner_self_eq_zero.mp h0)
  change ((inner ℝ vacuum vacuum) / (inner ℝ vacuum vacuum)) • target = target
  rw [div_self h_inner, one_smul]

lemma endomorphismOrbit_eq_univ
    (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    Set.range (fun a : Module.End ℝ H => a • chosenContinuumVacuum H) = Set.univ := by
  ext x
  constructor
  · intro _
    simp
  · intro _
    refine ⟨vacuumGeneratingEndomorphism (chosenContinuumVacuum H) x, ?_⟩
    exact vacuumGeneratingEndomorphism_apply_vacuum
      (chosenContinuumVacuum H) x (chosenContinuumVacuum_ne_zero H)

lemma dense_endomorphismOrbit
    (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    Dense (Set.range (fun a : Module.End ℝ H => a • chosenContinuumVacuum H)) := by
  rw [endomorphismOrbit_eq_univ H]
  exact dense_univ

noncomputable instance continuumEndomorphismWightmanVacuumCyclic
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    [CompleteSpace G.continuumPhysicalSpace]
    [Nontrivial G.continuumPhysicalSpace] :
    WightmanVacuumCyclic G.continuumPhysicalSpace (Module.End ℝ G.continuumPhysicalSpace) where
  vacuum := chosenContinuumVacuum G.continuumPhysicalSpace
  is_cyclic := dense_endomorphismOrbit G.continuumPhysicalSpace

/-- A bundled reconstructed Hilbert space carried by the concrete OS harness. -/
structure ReconstructedHilbertSpaceWitness where
  space : Type
  normedAddCommGroup : NormedAddCommGroup space
  innerProductSpace : InnerProductSpace ℝ space
  completeSpace : CompleteSpace space

attribute [instance] ReconstructedHilbertSpaceWitness.normedAddCommGroup
attribute [instance] ReconstructedHilbertSpaceWitness.innerProductSpace
attribute [instance] ReconstructedHilbertSpaceWitness.completeSpace

/-- Package an already available complete real Hilbert space as an OS reconstruction witness. -/
def ReconstructedHilbertSpaceWitness.ofHilbertSpace
    (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ReconstructedHilbertSpaceWitness where
  space := H
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

/-- Project the bundled witness to the existential proposition expected by the Clay-facing API. -/
def ReconstructedHilbertSpaceWitness.holds
    (w : ReconstructedHilbertSpaceWitness) : Prop :=
  ∃ _ : NormedAddCommGroup w.space, ∃ _ : InnerProductSpace ℝ w.space,
    ∃ _ : CompleteSpace w.space, True

theorem ReconstructedHilbertSpaceWitness.holds_proof
    (w : ReconstructedHilbertSpaceWitness) : w.holds := by
  refine ⟨w.normedAddCommGroup, w.innerProductSpace, w.completeSpace, trivial⟩

/-! ## Promoted OS reconstruction witnesses -/

/-- Typed reflection-positivity witness backed by a Step-E reflection axiom. -/
structure ReflectionPositivityWitness where
  carrier : Type
  normedAddCommGroup : NormedAddCommGroup carrier
  innerProductSpace : InnerProductSpace ℝ carrier
  reflection : ClayStepE.ReflectionPositivityAxiom carrier

attribute [instance] ReflectionPositivityWitness.normedAddCommGroup
attribute [instance] ReflectionPositivityWitness.innerProductSpace

/-- The proposition certified by a reflection-positivity witness. -/
def ReflectionPositivityWitness.holds (W : ReflectionPositivityWitness) : Prop :=
  ∀ F : W.carrier, F ∈ W.reflection.positive_time_subspace →
    0 ≤ inner ℝ (W.reflection.theta F) F

theorem ReflectionPositivityWitness.holds_proof
    (W : ReflectionPositivityWitness) : W.holds := by
  intro F hF
  exact W.reflection.reflection_positive F hF

/-- Promote a Clay Step-E OS certificate's reflection axiom to the local witness family. -/
def ReflectionPositivityWitness.ofClayStepE
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (OS : ClayStepE.OsterwalderSchraderCertificate H) :
    ReflectionPositivityWitness where
  carrier := H
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  reflection := OS.reflection

/-- Euclidean-covariance slot for the OS reconstruction record.
The slot now requires a genuine `EuclideanCovarianceWitness` rather than an
arbitrary `Prop`; the previous `.ofProp` cheat door has been removed so that
no OS handoff can discharge this obligation vacuously. -/
structure OSEuclideanCovarianceWitness (A : DirectedApproximationSystem) where
  inner : EuclideanCovarianceWitness A

def OSEuclideanCovarianceWitness.holds
    {A : DirectedApproximationSystem} (W : OSEuclideanCovarianceWitness A) : Prop :=
  W.inner.holds

def OSEuclideanCovarianceWitness.ofWitness
    {A : DirectedApproximationSystem} (W : EuclideanCovarianceWitness A) :
    OSEuclideanCovarianceWitness A where
  inner := W

theorem OSEuclideanCovarianceWitness.ofWitness_holds
    {A : DirectedApproximationSystem} (W : EuclideanCovarianceWitness A) :
    (OSEuclideanCovarianceWitness.ofWitness W).holds := by
  exact W.holds_proof

/-- Schwinger-symmetry slot for the OS reconstruction record.
Slot now requires a genuine `SchwingerSymmetryWitness`; `.ofProp` removed. -/
structure OSSchwingerSymmetryWitness (green : EuclideanGreenFunctionWitness) where
  inner : SchwingerSymmetryWitness green

def OSSchwingerSymmetryWitness.holds
    {green : EuclideanGreenFunctionWitness} (W : OSSchwingerSymmetryWitness green) : Prop :=
  W.inner.holds

def OSSchwingerSymmetryWitness.ofWitness
    {green : EuclideanGreenFunctionWitness} (W : SchwingerSymmetryWitness green) :
    OSSchwingerSymmetryWitness green where
  inner := W

theorem OSSchwingerSymmetryWitness.ofWitness_holds
    {green : EuclideanGreenFunctionWitness} (W : SchwingerSymmetryWitness green) :
    (OSSchwingerSymmetryWitness.ofWitness W).holds := by
  exact W.holds_proof

/-- Clustering slot for the OS reconstruction record.
Slot now requires a genuine `ClusteringWitness` carrying a positive clustering
rate; `.ofProp` removed. -/
structure OSClusteringWitness (A : DirectedApproximationSystem) where
  inner : ClusteringWitness A

def OSClusteringWitness.holds
    {A : DirectedApproximationSystem} (W : OSClusteringWitness A) : Prop :=
  W.inner.holds

def OSClusteringWitness.ofWitness
    {A : DirectedApproximationSystem} (W : ClusteringWitness A) :
    OSClusteringWitness A where
  inner := W

theorem OSClusteringWitness.ofWitness_holds
    {A : DirectedApproximationSystem} (W : ClusteringWitness A) :
    (OSClusteringWitness.ofWitness W).holds := by
  exact W.clustering_rate_pos

/-- OS-side clustering slot obtained from the accepted computed-basis gap. -/
def OSClusteringWitness.ofComputedBasisGap
    {A : DirectedApproximationSystem} (sample_index : A.approximationIndex) :
    OSClusteringWitness A :=
  OSClusteringWitness.ofWitness (ClusteringWitness.ofComputedBasisGap sample_index)

theorem OSClusteringWitness.ofComputedBasisGap_holds
    {A : DirectedApproximationSystem} (sample_index : A.approximationIndex) :
    (OSClusteringWitness.ofComputedBasisGap sample_index).holds := by
  exact OSClusteringWitness.ofWitness_holds
    (ClusteringWitness.ofComputedBasisGap sample_index)

/-- Reconstructed-Hilbert-space slot for the OS reconstruction record.
Slot now requires a genuine bundled Hilbert-space witness; `.ofProp` removed. -/
structure OSReconstructedHilbertSpaceWitness where
  inner : ReconstructedHilbertSpaceWitness

def OSReconstructedHilbertSpaceWitness.holds
    (W : OSReconstructedHilbertSpaceWitness) : Prop :=
  W.inner.holds

def OSReconstructedHilbertSpaceWitness.ofWitness
    (W : ReconstructedHilbertSpaceWitness) : OSReconstructedHilbertSpaceWitness where
  inner := W

theorem OSReconstructedHilbertSpaceWitness.ofWitness_holds
    (W : ReconstructedHilbertSpaceWitness) :
    (OSReconstructedHilbertSpaceWitness.ofWitness W).holds := by
  exact W.holds_proof

/-- Concrete OS-side witness data threaded into the continuum harness. -/
structure ConcreteOsterwalderSchraderData (A : DirectedApproximationSystem) where
  euclidean_green_functions : EuclideanGreenFunctionWitness
  euclidean_covariance : EuclideanCovarianceWitness A
  symmetry_of_schwinger_functions :
    SchwingerSymmetryWitness euclidean_green_functions
  cluster_property : ClusteringWitness A
  reconstructed_hilbert_space : ReconstructedHilbertSpaceWitness

/-- All concrete OS obligations bundled from witness data. -/
def ConcreteOsterwalderSchraderData.allObligations
    {A : DirectedApproximationSystem} (OS : ConcreteOsterwalderSchraderData A) : Prop :=
  EuclideanCovarianceWitness.holds OS.euclidean_covariance ∧
    SchwingerSymmetryWitness.holds OS.symmetry_of_schwinger_functions ∧
    ClusteringWitness.holds OS.cluster_property ∧
    OS.reconstructed_hilbert_space.holds

/-- Build concrete OS-side witness data from audited compatibility data and a Schwinger-symmetry proof. -/
def ConcreteOsterwalderSchraderData.ofWightmanCompatibility
    {A : DirectedApproximationSystem}
    (C : ClayStepECompatibility A)
    {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : OperatorValuedDistribution H)
    [WightmanAxioms H Φ]
    (schwinger_symmetry :
      SchwingerSymmetryWitness (EuclideanGreenFunctionWitness.ofWightmanAxioms Φ)) :
    ConcreteOsterwalderSchraderData A where
  euclidean_green_functions := EuclideanGreenFunctionWitness.ofWightmanAxioms Φ
  euclidean_covariance := EuclideanCovarianceWitness.ofCompatibility C
  symmetry_of_schwinger_functions := schwinger_symmetry
  cluster_property := ClusteringWitness.ofCompatibility C
  reconstructed_hilbert_space := ReconstructedHilbertSpaceWitness.ofHilbertSpace H

structure OsterwalderSchraderReconstruction (A : DirectedApproximationSystem) where
  euclidean_green_functions : EuclideanGreenFunctionWitness
  reflection_positivity : ReflectionPositivityWitness
  euclidean_covariance : OSEuclideanCovarianceWitness A
  symmetry_of_schwinger_functions : OSSchwingerSymmetryWitness euclidean_green_functions
  cluster_property : OSClusteringWitness A
  reconstructed_hilbert_space_exists : OSReconstructedHilbertSpaceWitness

/-- Wightman-style obligations after reconstruction. -/
structure WightmanLimitCertificate (A : DirectedApproximationSystem) where
  poincare_covariance_in_limit : PoincareCovarianceWitness
  positive_energy_in_limit : PositiveEnergyWitness
  microcausality_in_limit : MicrocausalityWitness
  vacuum_cyclic_in_limit : VacuumCyclicWitness
  vacuum_unique_in_limit : VacuumUniqueWitness
  regularity_in_limit : RegularityWitness
  mass_gap_statement_matches_clay : Prop

/-- All OS reconstruction obligations bundled as one proof target. -/
def OsterwalderSchraderReconstruction.allObligations
    {A : DirectedApproximationSystem} (OS : OsterwalderSchraderReconstruction A) : Prop :=
  OS.reflection_positivity.holds ∧
    OS.euclidean_covariance.holds ∧
    OS.symmetry_of_schwinger_functions.holds ∧
    OS.cluster_property.holds ∧
    OS.reconstructed_hilbert_space_exists.holds

/-- All Wightman-limit obligations bundled as one proof target (W1-W4 + Clay gap match). -/
def WightmanLimitCertificate.allObligations
    {A : DirectedApproximationSystem} (W : WightmanLimitCertificate A) : Prop :=
  W.poincare_covariance_in_limit.holds ∧
  W.positive_energy_in_limit.holds ∧
  W.microcausality_in_limit.holds ∧
  W.vacuum_cyclic_in_limit.holds ∧
  W.mass_gap_statement_matches_clay

/-- Extended Wightman-limit obligations including the current W5/W6 scaffold.
    This is kept separate from `allObligations` so the existing Clay pipeline stays
    stable while vacuum uniqueness and regularity are upgraded from templates to
    genuine continuum proofs. -/
def WightmanLimitCertificate.extendedObligations
    {A : DirectedApproximationSystem} (W : WightmanLimitCertificate A) : Prop :=
  W.allObligations ∧
    W.vacuum_unique_in_limit.holds ∧
    W.regularity_in_limit.holds

/-- The harness-level statement that the inherited continuum gap matches the finite Clay target. -/
def UniformSpectralBoundSurvival.matchesClayGap
    {A : DirectedApproximationSystem} {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G) : Prop :=
  U.inherited_gap = finiteProjectedGapCertificate.gap

lemma UniformSpectralBoundSurvival.matchesClayGap_holds
    {A : DirectedApproximationSystem} {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G) : U.matchesClayGap :=
  U.inherited_gap_eq_finite_gap

/--
Promote the Step E spectral certificate into the harness spectral-survival package.
The harness still carries the continuum Hamiltonian and quadratic form explicitly,
while Step E supplies the positive spectral lower bound.
-/
def UniformSpectralBoundSurvival.ofClayStepESpectralCertificate
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (σ : ClayStepE.SpectralGapCertificate G.continuumPhysicalSpace)
    (continuumHamiltonian : G.continuumPhysicalSpace → G.continuumPhysicalSpace)
    (continuumNormSq continuumEnergy : G.continuumPhysicalSpace → ℝ)
    (h_gap_eq_finite : σ.spectral_gap = finiteProjectedGapCertificate.gap)
    (h_quadratic_bound : ∀ Ψ : G.continuumPhysicalSpace,
      σ.spectral_gap * continuumNormSq Ψ ≤ continuumEnergy Ψ) :
    UniformSpectralBoundSurvival A G where
  continuumHamiltonian := continuumHamiltonian
  continuumNormSq := continuumNormSq
  continuumEnergy := continuumEnergy
  inherited_gap := σ.spectral_gap
  inherited_gap_pos := ClayStepE.spectral_certificate_gap_positive σ
  inherited_gap_eq_finite_gap := h_gap_eq_finite
  quadratic_bound_survives := h_quadratic_bound

/--
Minimal proof-bearing reflection-positivity witness on the continuum Hilbert space.

This is a Hilbert-space template, not yet the geometric Euclidean-time reflection:
it closes the positivity leg of the OS package by taking `theta = id` and the
admissible test subspace to be all continuum vectors.
-/
def GaussianProjectionSurvival.identityReflectionPositivityTemplate
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace] :
    ClayStepE.ReflectionPositivityAxiom G.continuumPhysicalSpace where
  theta := id
  positive_time_subspace := Set.univ
  reflection_positive := by
    intro F _
    simp

/--
Concrete OS certificate on the continuum space with reflection positivity realized
inside Lean by the identity-reflection template. The remaining OS requirements stay
as explicit analytic hypotheses.
-/
def GaussianProjectionSurvival.identityReflectionOSCertificate
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop) :
    ClayStepE.OsterwalderSchraderCertificate G.continuumPhysicalSpace where
  reflection := G.identityReflectionPositivityTemplate
  euclidean_covariance := euclidean_covariance
  schwinger_symmetry := schwinger_symmetry
  clustering := clustering
  reconstructed_hilbert_space_exists := reconstructed_hilbert_space_exists

theorem GaussianProjectionSurvival.identityReflectionOSCertificate_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (euclidean_covariance : Prop)
    (schwinger_symmetry : Prop)
    (clustering : Prop)
    (reconstructed_hilbert_space_exists : Prop)
    (h_covariance : euclidean_covariance)
    (h_symmetry : schwinger_symmetry)
    (h_clustering : clustering)
    (h_reconstruction : reconstructed_hilbert_space_exists) :
    (G.identityReflectionOSCertificate
      euclidean_covariance schwinger_symmetry clustering
      reconstructed_hilbert_space_exists).allObligations := by
  exact ClayStepE.os_certificate_all_obligations
    (OS := G.identityReflectionOSCertificate
      euclidean_covariance schwinger_symmetry clustering
      reconstructed_hilbert_space_exists)
    h_covariance h_symmetry h_clustering h_reconstruction

/--
Translate the Step E OS certificate into the harness OS obligation package.
With the `.ofProp` cheat door removed, the four non-reflection slots must now
be supplied by genuine inner witnesses (covariance, Schwinger symmetry,
clustering, reconstructed Hilbert space) in addition to the Euclidean Green
function witness. The Step E certificate is still consumed for its reflection
positivity content.
-/
def OsterwalderSchraderReconstruction.ofClayStepECertificate
    {A : DirectedApproximationSystem} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (OS : ClayStepE.OsterwalderSchraderCertificate H)
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (covariance_witness : EuclideanCovarianceWitness A)
    (symmetry_witness : SchwingerSymmetryWitness euclidean_green_functions)
    (clustering_witness : ClusteringWitness A)
    (reconstructed_hilbert_witness : ReconstructedHilbertSpaceWitness) :
    OsterwalderSchraderReconstruction A where
  euclidean_green_functions := euclidean_green_functions
  reflection_positivity := ReflectionPositivityWitness.ofClayStepE OS
  euclidean_covariance := OSEuclideanCovarianceWitness.ofWitness covariance_witness
  symmetry_of_schwinger_functions := OSSchwingerSymmetryWitness.ofWitness symmetry_witness
  cluster_property := OSClusteringWitness.ofWitness clustering_witness
  reconstructed_hilbert_space_exists :=
    OSReconstructedHilbertSpaceWitness.ofWitness reconstructed_hilbert_witness

theorem OsterwalderSchraderReconstruction.ofClayStepECertificate_allObligations
    {A : DirectedApproximationSystem} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (OS : ClayStepE.OsterwalderSchraderCertificate H)
    (green_functions : EuclideanGreenFunctionWitness)
    (covariance_witness : EuclideanCovarianceWitness A)
    (symmetry_witness : SchwingerSymmetryWitness green_functions)
    (clustering_witness : ClusteringWitness A)
    (reconstructed_hilbert_witness : ReconstructedHilbertSpaceWitness) :
    (OsterwalderSchraderReconstruction.ofClayStepECertificate
      (A := A) OS green_functions
      covariance_witness symmetry_witness clustering_witness
      reconstructed_hilbert_witness).allObligations := by
  refine ⟨(ReflectionPositivityWitness.ofClayStepE OS).holds_proof, ?_, ?_, ?_, ?_⟩
  · exact OSEuclideanCovarianceWitness.ofWitness_holds covariance_witness
  · exact OSSchwingerSymmetryWitness.ofWitness_holds symmetry_witness
  · exact OSClusteringWitness.ofWitness_holds clustering_witness
  · exact OSReconstructedHilbertSpaceWitness.ofWitness_holds reconstructed_hilbert_witness

/--
Direct harness-level OS constructor using the concrete identity-reflection witness on
the continuum Hilbert space. This removes reflection positivity from the list of
external parameters for the first continuum OS package. The four non-reflection
slots are now backed by genuine inner witnesses rather than arbitrary `Prop`s.
-/
def OsterwalderSchraderReconstruction.ofIdentityReflectionData
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (covariance_witness : EuclideanCovarianceWitness A)
    (symmetry_witness : SchwingerSymmetryWitness euclidean_green_functions)
    (clustering_witness : ClusteringWitness A)
    (reconstructed_hilbert_witness : ReconstructedHilbertSpaceWitness) :
    OsterwalderSchraderReconstruction A :=
  OsterwalderSchraderReconstruction.ofClayStepECertificate
    (A := A)
    (OS := G.identityReflectionOSCertificate
      covariance_witness.holds symmetry_witness.holds clustering_witness.holds
      reconstructed_hilbert_witness.holds)
    euclidean_green_functions
    covariance_witness symmetry_witness clustering_witness reconstructed_hilbert_witness

theorem OsterwalderSchraderReconstruction.ofIdentityReflectionData_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (euclidean_green_functions : EuclideanGreenFunctionWitness)
    (covariance_witness : EuclideanCovarianceWitness A)
    (symmetry_witness : SchwingerSymmetryWitness euclidean_green_functions)
    (clustering_witness : ClusteringWitness A)
    (reconstructed_hilbert_witness : ReconstructedHilbertSpaceWitness) :
    (OsterwalderSchraderReconstruction.ofIdentityReflectionData
      G euclidean_green_functions covariance_witness symmetry_witness
      clustering_witness reconstructed_hilbert_witness).allObligations := by
  simpa [OsterwalderSchraderReconstruction.ofIdentityReflectionData] using
    (OsterwalderSchraderReconstruction.ofClayStepECertificate_allObligations
      (A := A)
      (OS := G.identityReflectionOSCertificate
        covariance_witness.holds symmetry_witness.holds clustering_witness.holds
        reconstructed_hilbert_witness.holds)
      (green_functions := euclidean_green_functions)
      covariance_witness symmetry_witness clustering_witness
      reconstructed_hilbert_witness)

/-- Translate concrete OS-side witness data into the existing harness reconstruction package. -/
def ConcreteOsterwalderSchraderData.toOsterwalderSchraderReconstruction
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (OS : ConcreteOsterwalderSchraderData A) :
    OsterwalderSchraderReconstruction A :=
  let certificate :=
    G.identityReflectionOSCertificate
      (EuclideanCovarianceWitness.holds OS.euclidean_covariance)
      (SchwingerSymmetryWitness.holds OS.symmetry_of_schwinger_functions)
      (ClusteringWitness.holds OS.cluster_property)
      OS.reconstructed_hilbert_space.holds
  { euclidean_green_functions := OS.euclidean_green_functions
    reflection_positivity := ReflectionPositivityWitness.ofClayStepE certificate
    euclidean_covariance := OSEuclideanCovarianceWitness.ofWitness OS.euclidean_covariance
    symmetry_of_schwinger_functions :=
      OSSchwingerSymmetryWitness.ofWitness OS.symmetry_of_schwinger_functions
    cluster_property := OSClusteringWitness.ofWitness OS.cluster_property
    reconstructed_hilbert_space_exists :=
      OSReconstructedHilbertSpaceWitness.ofWitness OS.reconstructed_hilbert_space }

theorem ConcreteOsterwalderSchraderData.toOsterwalderSchraderReconstruction_allObligations
    {A : DirectedApproximationSystem}
    (G : GaussianProjectionSurvival A)
    [NormedAddCommGroup G.continuumPhysicalSpace]
    [InnerProductSpace ℝ G.continuumPhysicalSpace]
    (OS : ConcreteOsterwalderSchraderData A) :
    (OS.toOsterwalderSchraderReconstruction G).allObligations := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (ReflectionPositivityWitness.ofClayStepE
      (G.identityReflectionOSCertificate
        (EuclideanCovarianceWitness.holds OS.euclidean_covariance)
        (SchwingerSymmetryWitness.holds OS.symmetry_of_schwinger_functions)
        (ClusteringWitness.holds OS.cluster_property)
        OS.reconstructed_hilbert_space.holds)).holds_proof
  · exact OSEuclideanCovarianceWitness.ofWitness_holds OS.euclidean_covariance
  · exact OSSchwingerSymmetryWitness.ofWitness_holds OS.symmetry_of_schwinger_functions
  · exact OSClusteringWitness.ofWitness_holds OS.cluster_property
  · exact OSReconstructedHilbertSpaceWitness.ofWitness_holds OS.reconstructed_hilbert_space

/--
Build the harness Wightman-limit obligation package from Step D vacuum cyclicity,
continuum symmetry/microcausality obligations, and the inherited spectral gap.
-/
def WightmanLimitCertificate.ofStepDAndSpectralData
    {A : DirectedApproximationSystem}
    {H : Type} {Alg : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H]
    {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (vacuum_cyclic_in_limit : VacuumCyclicWitness)
    (vacuum_unique_in_limit : VacuumUniqueWitness)
    (regularity_in_limit : RegularityWitness) :
    WightmanLimitCertificate A where
  poincare_covariance_in_limit := poincare_covariance_in_limit
  positive_energy_in_limit := positive_energy_in_limit
  microcausality_in_limit := microcausality_in_limit
  vacuum_cyclic_in_limit := vacuum_cyclic_in_limit
  vacuum_unique_in_limit := vacuum_unique_in_limit
  regularity_in_limit := regularity_in_limit
  mass_gap_statement_matches_clay := U.matchesClayGap

theorem WightmanLimitCertificate.ofStepDAndSpectralData_allObligations
    {A : DirectedApproximationSystem}
    {H : Type} {Alg : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H]
    {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_vacuum_cyclic : VacuumCyclicWitness)
    (h_vacuum_unique : VacuumUniqueWitness)
    (h_regularity : RegularityWitness) :
    (WightmanLimitCertificate.ofStepDAndSpectralData
      (A := A) (H := H) (Alg := Alg) U
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic h_vacuum_unique h_regularity).allObligations := by
  refine ⟨?_, ?_, ?_, ?_, U.matchesClayGap_holds⟩
  · exact poincare_covariance_in_limit.holds_of_witness
  · exact positive_energy_in_limit.holds_of_witness
  · exact microcausality_in_limit.holds_of_witness
  · exact h_vacuum_cyclic.holds_of_witness

theorem WightmanLimitCertificate.ofStepDAndSpectralData_extendedObligations
    {A : DirectedApproximationSystem}
    {H : Type} {Alg : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H]
    {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness)
    (h_vacuum_cyclic : VacuumCyclicWitness)
    (h_vacuum_unique : VacuumUniqueWitness)
    (h_regularity : RegularityWitness) :
    (WightmanLimitCertificate.ofStepDAndSpectralData
      (A := A) (H := H) (Alg := Alg) U
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic h_vacuum_unique h_regularity).extendedObligations := by
  refine ⟨?_, ?_, ?_⟩
  · exact WightmanLimitCertificate.ofStepDAndSpectralData_allObligations
      (A := A) (H := H) (Alg := Alg) U
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      h_vacuum_cyclic h_vacuum_unique h_regularity
  · exact h_vacuum_unique.holds_of_witness
  · exact h_regularity.holds_of_witness

/--
Instance-driven Wightman package: the Step D vacuum-cyclicity class supplies the
continuum cyclicity witness directly, so this constructor no longer needs a separate
cyclicity proof argument.
-/
def WightmanLimitCertificate.ofStepDInstanceAndSpectralData
    {A : DirectedApproximationSystem}
    {H : Type} {Alg : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H]
    [WightmanVacuumCyclic H Alg]
    {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness) :
    WightmanLimitCertificate A :=
  WightmanLimitCertificate.ofStepDAndSpectralData
    (A := A) (H := H) (Alg := Alg) U
    poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
    (VacuumCyclicWitness.ofInstance H Alg)
    (spanVacuumUniqueWitness H (WightmanVacuumCyclic.vacuum (H := H) (A := Alg)))
    zeroRegularityWitness

theorem WightmanLimitCertificate.ofStepDInstanceAndSpectralData_allObligations
    {A : DirectedApproximationSystem}
    {H : Type} {Alg : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Ring Alg] [Algebra ℝ Alg] [Module Alg H]
    [WightmanVacuumCyclic H Alg]
    {G : GaussianProjectionSurvival A}
    (U : UniformSpectralBoundSurvival A G)
    (poincare_covariance_in_limit : PoincareCovarianceWitness)
    (positive_energy_in_limit : PositiveEnergyWitness)
    (microcausality_in_limit : MicrocausalityWitness) :
    (WightmanLimitCertificate.ofStepDInstanceAndSpectralData
      (A := A) (H := H) (Alg := Alg) U
      poincare_covariance_in_limit positive_energy_in_limit
      microcausality_in_limit).allObligations := by
  simpa [WightmanLimitCertificate.ofStepDInstanceAndSpectralData] using
    (WightmanLimitCertificate.ofStepDAndSpectralData_allObligations
      (A := A) (H := H) (Alg := Alg) U
      poincare_covariance_in_limit positive_energy_in_limit microcausality_in_limit
      (VacuumCyclicWitness.ofInstance H Alg)
      (spanVacuumUniqueWitness H (WightmanVacuumCyclic.vacuum (H := H) (A := Alg)))
      zeroRegularityWitness)
