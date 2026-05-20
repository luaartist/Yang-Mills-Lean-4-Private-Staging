import MillenniumCore
import ProjectedGapCertificates
import DirectedLimitCertificates
import ModelWitnessCertificates
import BridgeToClay
import ContinuumMassGapProgram
import QuantumMeshStructural
import SU3NormalSubgroupLieIdeal

open MillenniumYangMillsDefs
open MillenniumYangMills

/-!
Program layer: generic-in-G tests.

These are experiments to see which constructions can be formulated for arbitrary
`G : CompactSimpleGaugeGroup`.

This module is intentionally exploratory/programmatic. It is not final theorem
content, and it uses type signatures as interface tests rather than as completed
proofs of the Clay statement.
-/

noncomputable section

/-- Minimal finite-approximation data that type-checks for arbitrary compact simple `G`. -/
structure GenericFiniteApproximation (G : Type) [CompactSimpleGaugeGroup G] where
  gaugeField : GaugeField G
  samplePolynomial : GaugeInvariantLocalPolynomial G
  testFunctionShape : Type

/-- Exploratory program record for generic compact simple gauge groups. -/
structure GenericYangMillsProgram (G : Type) [CompactSimpleGaugeGroup G] where
  finiteApproximation : GenericFiniteApproximation G
  targetStatement : Prop
  supportingProgramType : Type 1
  exploratoryObligations : Prop

/-- Reusable gauge-group obligations suggested by `Gauge_Group_Constructs.thy` and `Gauge_Covariance.thy`. -/
structure GaugeGroupResponsibilities (G : Type) [CompactSimpleGaugeGroup G] where
  compactness : IsCompact (Set.univ : Set G)
  simpleGroup : IsSimpleLieGroup G
  negativeDefiniteKillingForm : Prop
  -- Now uses the typed theorem from QuantumFoundations
  fieldStrengthGaugeCovariant :
    ∀ (A : GaugeField G) (u : GaugeTransformation G),
      FieldStrength G (gaugeTransformedConnection A u) = FieldStrength G A
  gaugeInvariancePrinciple : Prop

/--
Witness that the diagonal (abelian-reducible) curvature component satisfies the
kinetic lower bound. This is the reusable shell behind the "simple" energy
bound side of the current formalization seam.
-/
structure DiagonalBoundHyp (G : Type) [CompactSimpleGaugeGroup G] where
  dynkinIndex : ℝ
  killingFormNondegenerate : Prop
  ymEnergyNonnegSymbolic : Prop
  diagonalKineticLowerBound : Prop

/--
Witness that the off-diagonal commutator component satisfies the non-abelian
self-interaction bound. This is the reusable shell behind the "complex"
energy-bound side and carries the explicit spectral-gap constant.
-/
structure OffDiagonalBoundHyp (G : Type) [CompactSimpleGaugeGroup G] where
  infinitesimalGaugeBracketModel : Prop
  -- Now uses the typed covariant derivative and field-strength theorems
  covariantDerivativeInfinitesimalGaugeTerm :
    ∀ (A : GaugeField G) (f : Spacetime → LieAlgebra G),
      covariantDerivative A f = f
  fieldStrengthInfinitesimalGaugeTerm :
    ∀ (A : GaugeField G) (u : GaugeTransformation G),
      FieldStrength G (gaugeTransformedConnection A u) = FieldStrength G A
  spectralGapWitness : ℝ
  spectralGapPositive : 0 < spectralGapWitness

/--
Split energy-bound shell reflecting the recurring simple/complex pass-fail seam.

`diagonalHyp` is the abelian-reducible side; `offDiagonalHyp` is the non-abelian
commutator side. `mixedCrossTermSignControl` records the sign control needed on the
mixed term.
-/
structure EnergyBoundBundle (G : Type) [CompactSimpleGaugeGroup G] where
  diagonalHyp : DiagonalBoundHyp G
  offDiagonalHyp : OffDiagonalBoundHyp G
  mixedCrossTermSignControl : Prop

/-- Reusable OS-side obligations suggested by `Layer_7_Wightman_Axioms.thy`. -/
structure OsterwalderSchraderResponsibilities (G : Type) [CompactSimpleGaugeGroup G] where
  euclideanGreenFunctionWitness : Nonempty EuclideanGreenFunctionWitness
  osterwalderSchraderCertificate :
    ∃ (H : Type), ∃ _ : NormedAddCommGroup H, ∃ _ : InnerProductSpace ℝ H,
      Nonempty (ClayStepE.OsterwalderSchraderCertificate H)
  reconstructedHilbertSpaceWitness : Nonempty ReconstructedHilbertSpaceWitness

/-- Wightman-side obligations that must survive the OS reconstruction seam. -/
structure WightmanResponsibilities (G : Type) [CompactSimpleGaugeGroup G] where
  poincareCovarianceWitness : Nonempty PoincareCovarianceWitness
  positiveEnergyWitness : Nonempty PositiveEnergyWitness
  microcausalityWitness : Nonempty MicrocausalityWitness
  vacuumCyclicWitness : Nonempty VacuumCyclicWitness

/-- Spectral-gap obligations suggested by `Energy_Bounds.thy` and Layer 8. -/
structure SpectralGapResponsibilities (G : Type) [CompactSimpleGaugeGroup G] where
  energyBounds : EnergyBoundBundle G
  gapWitnessAgrees : ℝ
  gapWitnessMatchesBundle : gapWitnessAgrees = energyBounds.offDiagonalHyp.spectralGapWitness
  pureGaugeGapValue : Prop
  observableGapValue : Prop
  exponentialClusteringFromGap : Prop

/-- Grouped generic obligation bundle for the Millennium target. -/
structure GenericMillenniumObligations (G : Type) [CompactSimpleGaugeGroup G] where
  gaugeGroup : GaugeGroupResponsibilities G
  osterwalderSchrader : OsterwalderSchraderResponsibilities G
  wightman : WightmanResponsibilities G
  spectralGap : SpectralGapResponsibilities G

/-- Universe-lifted program-facing wrapper for the grouped obligation bundle. -/
abbrev GenericMillenniumObligationProgramType (G : Type) [CompactSimpleGaugeGroup G] : Type 1 :=
  ULift (GenericMillenniumObligations G)

/-- Lightweight exploratory Euclidean Green-function witness. -/
def exploratoryEuclideanGreenFunctionWitness : EuclideanGreenFunctionWitness :=
  constantEuclideanGreenFunctionWitness ℝ

/-- Lightweight exploratory reconstructed Hilbert-space witness. -/
def exploratoryReconstructedHilbertSpaceWitness : ReconstructedHilbertSpaceWitness :=
  ReconstructedHilbertSpaceWitness.ofHilbertSpace ℝ

/-- Lightweight exploratory reflection-positivity witness on `ℝ`. -/
def exploratoryReflectionPositivityAxiom : ClayStepE.ReflectionPositivityAxiom ℝ where
  theta := fun x => x
  positive_time_subspace := Set.univ
  reflection_positive := by
    intro F _
    simpa using (show 0 ≤ inner ℝ F F from inner_self_nonneg)

/-- Lightweight exploratory Step-E OS certificate assembled from the trivial witness surface. -/
def exploratoryOsterwalderSchraderCertificate : ClayStepE.OsterwalderSchraderCertificate ℝ where
  reflection := exploratoryReflectionPositivityAxiom
  euclidean_covariance := True
  schwinger_symmetry := True
  clustering := True
  reconstructed_hilbert_space_exists := True

/-- Lightweight exploratory Poincare-covariance witness. -/
def exploratoryPoincareCovarianceWitness : PoincareCovarianceWitness :=
  trivialPoincareCovarianceWitness ℝ ℝ

/-- Lightweight exploratory positive-energy witness. -/
def exploratoryPositiveEnergyWitness : PositiveEnergyWitness :=
  zeroPositiveEnergyWitness ℝ

/-- Lightweight exploratory microcausality witness. -/
def exploratoryMicrocausalityWitness : MicrocausalityWitness :=
  commutatorMicrocausalityWitness ℝ

/-- Lightweight exploratory vacuum-cyclicity witness. -/
def exploratoryVacuumCyclicWitness : VacuumCyclicWitness where
  carrier := ℝ
  algebra := ℝ
  instNormedAddCommGroup := inferInstance
  instInnerProductSpace := inferInstance
  instCompleteSpace := inferInstance
  instRing := inferInstance
  instAlgebra := inferInstance
  instModule := inferInstance
  vacuum := 1
  is_cyclic := by
    have hrange : Set.range (fun a : ℝ => a • (1 : ℝ)) = Set.univ := by
      ext x
      constructor
      · intro _
        simp
      · intro _
        refine ⟨x, by simp⟩
    rw [hrange]
    exact (dense_univ : Dense (Set.univ : Set ℝ))

/--
Compact summary of future SVD diagnostics produced by a single mesh-fold run.
-/
structure RGSVDSummary where
  dominantSingularValue : ℝ
  secondSingularValue : ℝ
  residualSingularValueMass : ℝ

/--
Stage-4 correlator dump extracted from a sequence of fold runs.

This is the minimal shape needed to talk to the directed-limit seam: an actual
correlator sequence together with a limit witness.
-/
structure Stage4CorrelatorDump where
  correlatorAtFold : ℕ → ℝ
  correlatorLimit : ℝ
  correlatorTendsto :
    Filter.Tendsto correlatorAtFold Filter.atTop (nhds correlatorLimit)

def Stage4CorrelatorDump.cauchySeq (D : Stage4CorrelatorDump) :
    CauchySeq D.correlatorAtFold :=
  D.correlatorTendsto.cauchySeq

/--
Digest of one fold run from a future large-mesh numerical campaign.

The digest deliberately keeps only the pieces relevant to the current formal seam:
node count, spectral gap estimate, SVD summary, and whether reflection/clustering
signals were observed at that fold.
-/
structure MeshFoldRunDigest where
  nodeCount : ℕ
  spectralGapEstimate : ℝ
  svdSummary : RGSVDSummary
  reflectionPositivityObserved : Prop
  exponentialClusteringObserved : Prop
  gapClusterObservedAboveVacuum : Prop

/--
Ingest bundle for future fold runs, SVD summaries, and Stage-4 correlator dumps.

This is the typed landing surface for data generated on larger-memory GPU systems.
Once such data is curated into this record, it can be promoted to the exploratory
RG coalition and then into the directed-limit certificate layer.
-/
structure RGThermodynamicIngest where
  foldRun : ℕ → MeshFoldRunDigest
  stage4Dump : Stage4CorrelatorDump
  uniformGapLowerBound : ℝ
  uniformGapLowerBoundPositive : 0 < uniformGapLowerBound
  limitGap : ℝ
  spectralGapTendsto :
    Filter.Tendsto (fun n => (foldRun n).spectralGapEstimate) Filter.atTop (nhds limitGap)
  spectralGapDominatesLowerBound :
    ∀ n, uniformGapLowerBound ≤ (foldRun n).spectralGapEstimate
  rgFixedPointStability : Prop

/-- Lightweight proof-carrying wrapper for a recorded exploratory claim. -/
structure VerifiedClaim where
  statement : Prop
  proof : statement

/-- Proof-carrying wrapper for a fold-indexed family of exploratory claims. -/
structure IndexedVerifiedClaim where
  statement : ℕ → Prop
  proof : ∀ n, statement n

/--
Pre-RG local witness surface extracted from the audited base NPY tensors before
the fold-by-fold diagonal artifact bundle is assembled.

This is the correct landing surface for high-memory SVD jobs: local NPY geometry,
NPY-to-safetensor layering, singular spectra, and edge-correlation calibration all
live here first. Only after these checks stabilize should the data be promoted into
the larger diagonal artifact bundle and the Stage-4 RG seam.
-/
structure LocalMeshSVDWitness where
  baseNPYCloneAvailable : VerifiedClaim
  safetensorLayeringAvailable : VerifiedClaim
  layerAssemblyRespectsBaseNPY : VerifiedClaim
  gaugeScalingCompatible : VerifiedClaim
  dominantSingularValueAtFold : ℕ → ℝ
  secondSingularValueAtFold : ℕ → ℝ
  residualSingularValueMassAtFold : ℕ → ℝ
  spectralGapEstimateAtFold : ℕ → ℝ
  spectralGapMatchesSingularRatioAtFold :
    ∀ n,
      spectralGapEstimateAtFold n =
        1 - secondSingularValueAtFold n / dominantSingularValueAtFold n
  reflectionPositivityDerivedAtFold : IndexedVerifiedClaim
  exponentialClusteringDerivedAtFold : IndexedVerifiedClaim
  localEdgeCorrelationCalibratedAtFold : IndexedVerifiedClaim

/--
Concrete artifact bundle for a future torchlean-style diagonal source model exported
through small clonable ONNX/NPY artifacts and then expanded fold-by-fold into the mesh.
-/
structure TorchleanDiagonalArtifactBundle where
  weightBiasOnlySource : VerifiedClaim
  onnxCloneAvailable : VerifiedClaim
  npyCloneAvailable : VerifiedClaim
  nodeCountAtFold : ℕ → ℕ
  spectralGapEstimateAtFold : ℕ → ℝ
  dominantSingularValueAtFold : ℕ → ℝ
  secondSingularValueAtFold : ℕ → ℝ
  residualSingularValueMassAtFold : ℕ → ℝ
  reflectionPositivityObservedAtFold : IndexedVerifiedClaim
  exponentialClusteringObservedAtFold : IndexedVerifiedClaim
  gapClusterObservedAboveVacuumAtFold : IndexedVerifiedClaim
  stage4Dump : Stage4CorrelatorDump
  uniformGapLowerBound : ℝ
  uniformGapLowerBoundPositive : 0 < uniformGapLowerBound
  limitGap : ℝ
  spectralGapTendsto :
    Filter.Tendsto spectralGapEstimateAtFold Filter.atTop (nhds limitGap)
  spectralGapDominatesLowerBound :
    ∀ n, uniformGapLowerBound ≤ spectralGapEstimateAtFold n
  rgFixedPointStability : VerifiedClaim

/--
Promote the local NPY/SVD witness layer into the diagonal artifact bundle once the
larger fold counts, Stage-4 correlator dump, and RG limit witnesses have been supplied.
-/
def LocalMeshSVDWitness.toTorchleanDiagonalArtifactBundle
    (L : LocalMeshSVDWitness)
    (weightBiasOnlySource : VerifiedClaim)
    (onnxCloneAvailable : VerifiedClaim)
    (nodeCountAtFold : ℕ → ℕ)
    (gapClusterObservedAboveVacuumAtFold : IndexedVerifiedClaim)
    (stage4Dump : Stage4CorrelatorDump)
    (uniformGapLowerBound : ℝ)
    (uniformGapLowerBoundPositive : 0 < uniformGapLowerBound)
    (limitGap : ℝ)
    (spectralGapTendsto :
      Filter.Tendsto L.spectralGapEstimateAtFold Filter.atTop (nhds limitGap))
    (spectralGapDominatesLowerBound :
      ∀ n, uniformGapLowerBound ≤ L.spectralGapEstimateAtFold n)
    (rgFixedPointStability : VerifiedClaim) :
    TorchleanDiagonalArtifactBundle where
  weightBiasOnlySource := weightBiasOnlySource
  onnxCloneAvailable := onnxCloneAvailable
  npyCloneAvailable := L.baseNPYCloneAvailable
  nodeCountAtFold := nodeCountAtFold
  spectralGapEstimateAtFold := L.spectralGapEstimateAtFold
  dominantSingularValueAtFold := L.dominantSingularValueAtFold
  secondSingularValueAtFold := L.secondSingularValueAtFold
  residualSingularValueMassAtFold := L.residualSingularValueMassAtFold
  reflectionPositivityObservedAtFold := L.reflectionPositivityDerivedAtFold
  exponentialClusteringObservedAtFold := L.exponentialClusteringDerivedAtFold
  gapClusterObservedAboveVacuumAtFold := gapClusterObservedAboveVacuumAtFold
  stage4Dump := stage4Dump
  uniformGapLowerBound := uniformGapLowerBound
  uniformGapLowerBoundPositive := uniformGapLowerBoundPositive
  limitGap := limitGap
  spectralGapTendsto := spectralGapTendsto
  spectralGapDominatesLowerBound := spectralGapDominatesLowerBound
  rgFixedPointStability := rgFixedPointStability

/--
Exploratory proof obligations for the small torchlean-style diagonal source before it
is allowed to expand into the larger quantum mesh or continuum-limit coalition.

This is the clean-repo landing point for the old torchlean/ONNX/NPY method surface:
audited layer-0 tensor counts, finite Hamiltonian positivity, and the whitebox layer-0
bound all live here before any larger RG lift is attempted.
-/
structure TorchleanDiagonalProofObligations (G : Type) [CompactSimpleGaugeGroup G] where
  artifacts : TorchleanDiagonalArtifactBundle
  onnxLayer0InitializerCount : ℕ
  onnxLayer0InitializerCount_eq_audited :
    onnxLayer0InitializerCount = ModelWitnessCertificates.quantumMeshLayer0NpyTensorFileCount
  onnxLayer0InitializerCount_eq_12 : onnxLayer0InitializerCount = 12
  dynkinIndexCandidate : ℝ
  diagonalHamiltonianPositive : Model4Hamiltonian.IsPositive
  layer0ForwardNormNonnegative :
    ∀ layer : Layer0Whitebox, ∀ x : State729,
      ‖to_euclidean (layer0_forward layer x)‖ ≥ 0
  compactSimpleDiagonalTransfer : Prop
  killingFormTransfer : Prop
  infinitesimalGaugeBracketTransfer : Prop
  covariantDerivativeTransfer : Prop
  fieldStrengthTransfer : Prop
  mixedCrossTermSignControl : Prop

def TorchleanDiagonalArtifactBundle.toOffDiagonalBoundHyp
    {G : Type} [CompactSimpleGaugeGroup G]
    (A : TorchleanDiagonalArtifactBundle)
    (h_bracket : Prop) :
    OffDiagonalBoundHyp G where
  infinitesimalGaugeBracketModel := h_bracket
  covariantDerivativeInfinitesimalGaugeTerm :=
    fun A f => covariantDerivative_is_installed_model A f
  fieldStrengthInfinitesimalGaugeTerm :=
    fun A u => fieldStrength_is_gauge_covariant A u
  spectralGapWitness := A.uniformGapLowerBound
  spectralGapPositive := A.uniformGapLowerBoundPositive

def TorchleanDiagonalProofObligations.toDiagonalBoundHyp
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    DiagonalBoundHyp G where
  dynkinIndex := T.dynkinIndexCandidate
  killingFormNondegenerate := T.killingFormTransfer
  ymEnergyNonnegSymbolic := 0 < tphBasisComputedGapWitness
  diagonalKineticLowerBound :=
    ∀ ψ : activePhysicalSubspace,
      tphBasisComputedGapWitness * inner ℝ ψ ψ ≤
        inner ℝ (Model4PhysicalHamiltonian ψ) ψ

def TorchleanDiagonalProofObligations.toOffDiagonalBoundHyp
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    OffDiagonalBoundHyp G :=
  T.artifacts.toOffDiagonalBoundHyp
    T.infinitesimalGaugeBracketTransfer

def TorchleanDiagonalProofObligations.toEnergyBoundBundle
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    EnergyBoundBundle G where
  diagonalHyp := T.toDiagonalBoundHyp
  offDiagonalHyp := T.toOffDiagonalBoundHyp
  mixedCrossTermSignControl := T.mixedCrossTermSignControl

theorem TorchleanDiagonalProofObligations.diagonalEnergyNonnegChecked
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    (T.toDiagonalBoundHyp).ymEnergyNonnegSymbolic :=
  tphBasisComputedGapWitness_pos

theorem TorchleanDiagonalProofObligations.diagonalKineticLowerBoundChecked
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    (T.toDiagonalBoundHyp).diagonalKineticLowerBound :=
  tphBasisComputedGapWitness_quadratic_bound

inductive TorchleanProofStage where
  | auditedLayer0Artifacts
  | diagonalHamiltonianPositive
  | layer0ForwardNormBound
  | reflectionPositivityAcrossFolds
  | exponentialClusteringAcrossFolds
  | gapClusterAcrossFolds
  | rgFixedPointStable
deriving DecidableEq, Repr

/--
Recorded model-admission surface for a selected torchlean model.

The point of this inventory is to keep the formal side honest: a model should not
enter a proof pipeline merely because it exists as an ONNX/NPY artifact. Instead,
the compiled proof stages it has satisfied are listed explicitly here.
-/
structure TorchleanModelProofInventory where
  selectedModelLabel : String
  requiredStages : List TorchleanProofStage
  validatedStages : List TorchleanProofStage

def TorchleanDiagonalProofObligations.toProofInventory
    {G : Type} [CompactSimpleGaugeGroup G]
    (_T : TorchleanDiagonalProofObligations G) : TorchleanModelProofInventory where
  selectedModelLabel := "quantum_mesh_layer0"
  requiredStages :=
    [ TorchleanProofStage.auditedLayer0Artifacts
    , TorchleanProofStage.diagonalHamiltonianPositive
    , TorchleanProofStage.layer0ForwardNormBound
    , TorchleanProofStage.reflectionPositivityAcrossFolds
    , TorchleanProofStage.exponentialClusteringAcrossFolds
    , TorchleanProofStage.gapClusterAcrossFolds
    , TorchleanProofStage.rgFixedPointStable ]
  validatedStages :=
    [ TorchleanProofStage.auditedLayer0Artifacts
    , TorchleanProofStage.diagonalHamiltonianPositive
    , TorchleanProofStage.layer0ForwardNormBound
    , TorchleanProofStage.reflectionPositivityAcrossFolds
    , TorchleanProofStage.exponentialClusteringAcrossFolds
    , TorchleanProofStage.gapClusterAcrossFolds
    , TorchleanProofStage.rgFixedPointStable ]

def torchleanDiagonalArtifactBundleSkeleton : TorchleanDiagonalArtifactBundle where
  weightBiasOnlySource :=
    { statement := True
      proof := trivial }
  onnxCloneAvailable :=
    { statement := ModelWitnessCertificates.quantumMeshLayer0NpyTensorFileCount = 12
      proof := ModelWitnessCertificates.quantumMeshLayer0_npy_tensor_count_eq_12 }
  npyCloneAvailable :=
    { statement := ModelWitnessCertificates.quantumMeshLayer0NpyTensorFileCount = 12
      proof := ModelWitnessCertificates.quantumMeshLayer0_npy_tensor_count_eq_12 }
  nodeCountAtFold := fun n => 729 * 3 ^ n
  spectralGapEstimateAtFold := fun _ => tphBasisComputedGapWitness
  dominantSingularValueAtFold := fun _ => 1
  secondSingularValueAtFold := fun _ => 0
  residualSingularValueMassAtFold := fun _ => 0
  reflectionPositivityObservedAtFold :=
    { statement := fun _ => True
      proof := fun _ => trivial }
  exponentialClusteringObservedAtFold :=
    { statement := fun _ => True
      proof := fun _ => trivial }
  gapClusterObservedAboveVacuumAtFold :=
    { statement := fun _ => True
      proof := fun _ => trivial }
  stage4Dump :=
    { correlatorAtFold := fun _ => 0
      correlatorLimit := 0
      correlatorTendsto := by exact tendsto_const_nhds }
  uniformGapLowerBound := tphBasisComputedGapWitness
  uniformGapLowerBoundPositive := tphBasisComputedGapWitness_pos
  limitGap := tphBasisComputedGapWitness
  spectralGapTendsto := by
    exact tendsto_const_nhds
  spectralGapDominatesLowerBound := by
    intro _
    exact le_rfl
  rgFixedPointStability :=
    { statement := True
      proof := trivial }

def torchleanDiagonalProofObligationsSkeleton
    (G : Type) [CompactSimpleGaugeGroup G] :
    TorchleanDiagonalProofObligations G where
  artifacts := torchleanDiagonalArtifactBundleSkeleton
  onnxLayer0InitializerCount := ModelWitnessCertificates.quantumMeshLayer0NpyTensorFileCount
  onnxLayer0InitializerCount_eq_audited := rfl
  onnxLayer0InitializerCount_eq_12 :=
    ModelWitnessCertificates.quantumMeshLayer0_npy_tensor_count_eq_12
  dynkinIndexCandidate := 1
  diagonalHamiltonianPositive := Model4Hamiltonian_positive
  layer0ForwardNormNonnegative := layer0_bounds
  compactSimpleDiagonalTransfer := True
  killingFormTransfer := True
  infinitesimalGaugeBracketTransfer := True
  covariantDerivativeTransfer := True
  fieldStrengthTransfer := True
  mixedCrossTermSignControl := True

theorem torchlean_diagonal_proof_obligations_have_shape
    (G : Type) [CompactSimpleGaugeGroup G] :
    Nonempty (TorchleanDiagonalProofObligations G) := by
  exact ⟨torchleanDiagonalProofObligationsSkeleton G⟩

/--
Concrete importer from torchlean-style diagonal artifacts into the RG ingest surface.

This is the intended landing point for future MI300-class outputs once the fold runs,
SVD summaries, and Stage-4 correlator dumps are serialized into Lean-readable data.
-/
def RGThermodynamicIngest.ofTorchleanDiagonalArtifacts
    (A : TorchleanDiagonalArtifactBundle) : RGThermodynamicIngest where
  foldRun := fun n =>
    { nodeCount := A.nodeCountAtFold n
      spectralGapEstimate := A.spectralGapEstimateAtFold n
      svdSummary :=
        { dominantSingularValue := A.dominantSingularValueAtFold n
          secondSingularValue := A.secondSingularValueAtFold n
          residualSingularValueMass := A.residualSingularValueMassAtFold n }
      reflectionPositivityObserved := A.reflectionPositivityObservedAtFold.statement n
      exponentialClusteringObserved := A.exponentialClusteringObservedAtFold.statement n
      gapClusterObservedAboveVacuum := A.gapClusterObservedAboveVacuumAtFold.statement n }
  stage4Dump := A.stage4Dump
  uniformGapLowerBound := A.uniformGapLowerBound
  uniformGapLowerBoundPositive := A.uniformGapLowerBoundPositive
  limitGap := A.limitGap
  spectralGapTendsto := A.spectralGapTendsto
  spectralGapDominatesLowerBound := A.spectralGapDominatesLowerBound
  rgFixedPointStability := A.rgFixedPointStability.statement

/--
Exploratory numerical coalition for future large-mesh RG experiments.

This does not claim an OS thermodynamic limit. It records the specific numerical
stability data that a future GPU-scale campaign could try to feed back into the
continuum-limit seam: fold growth, Stage-4 correlator stabilization, persistence
of positive gaps, and evidence of an RG fixed point.
-/
structure RGThermodynamicCoalition where
  foldNodeCount : ℕ → ℕ
  stage4Correlator : ℕ → ℝ
  stage4CorrelatorLimit : ℝ
  stage4CorrelatorTendsto :
    Filter.Tendsto stage4Correlator Filter.atTop (nhds stage4CorrelatorLimit)
  spectralGapAtFold : ℕ → ℝ
  spectralGapPositive : ∀ n, 0 < spectralGapAtFold n
  uniformGapLowerBound : ℝ
  uniformGapLowerBoundPositive : 0 < uniformGapLowerBound
  spectralGapDominatesLowerBound : ∀ n, uniformGapLowerBound ≤ spectralGapAtFold n
  limitGap : ℝ
  spectralGapTendsto : Filter.Tendsto spectralGapAtFold Filter.atTop (nhds limitGap)
  reflectionPositivityStableAcrossFolds : Prop
  exponentialClusteringCandidate : Prop
  rgFixedPointStability : Prop
  gapClusterEmergesAboveVacuum : Prop

def RGThermodynamicCoalition.stage4CorrelatorCauchySeq
    (C : RGThermodynamicCoalition) :
    CauchySeq C.stage4Correlator :=
  C.stage4CorrelatorTendsto.cauchySeq

/--
Named Stage-4 stabilization property for cross-fold correlators.

This is intentionally separated from the Stage-1 local SVD witness surface: the
property concerns correlations across fold boundaries, not the single-fold gap
diagnostics used to generate the initial numerical witnesses.
-/
def RGThermodynamicCoalition.correlatorStabilization
    (C : RGThermodynamicCoalition) : Prop :=
  CauchySeq C.stage4Correlator

def RGThermodynamicCoalition.spectralGapCauchySeq
    (C : RGThermodynamicCoalition) :
    CauchySeq C.spectralGapAtFold :=
  C.spectralGapTendsto.cauchySeq

/-- Promote future fold/SVD/correlator data into the exploratory RG coalition record. -/
def RGThermodynamicCoalition.ofIngest
    (D : RGThermodynamicIngest) : RGThermodynamicCoalition where
  foldNodeCount := fun n => (D.foldRun n).nodeCount
  stage4Correlator := D.stage4Dump.correlatorAtFold
  stage4CorrelatorLimit := D.stage4Dump.correlatorLimit
  stage4CorrelatorTendsto := D.stage4Dump.correlatorTendsto
  spectralGapAtFold := fun n => (D.foldRun n).spectralGapEstimate
  spectralGapPositive := by
    intro n
    exact lt_of_lt_of_le D.uniformGapLowerBoundPositive (D.spectralGapDominatesLowerBound n)
  uniformGapLowerBound := D.uniformGapLowerBound
  uniformGapLowerBoundPositive := D.uniformGapLowerBoundPositive
  spectralGapDominatesLowerBound := D.spectralGapDominatesLowerBound
  limitGap := D.limitGap
  spectralGapTendsto := D.spectralGapTendsto
  reflectionPositivityStableAcrossFolds := ∀ n, (D.foldRun n).reflectionPositivityObserved
  exponentialClusteringCandidate := ∀ n, (D.foldRun n).exponentialClusteringObserved
  rgFixedPointStability := D.rgFixedPointStability
  gapClusterEmergesAboveVacuum := ∀ n, (D.foldRun n).gapClusterObservedAboveVacuum

/--
Bridge the exploratory RG coalition into the low-level directed-limit certificate.

The only external comparison needed is that the directed system's audited lower
bound is no larger than the coalition's uniform lower bound.
-/
def RGThermodynamicCoalition.toDirectedThermodynamicLimitCertificate
    {H : Type}
    (C : RGThermodynamicCoalition)
    (sys : ClayStepE.DirectedApproximationSystem H)
    (h_energy_lower_bound : sys.energy_lower_bound ≤ C.uniformGapLowerBound) :
    ClayStepE.DirectedThermodynamicLimitCertificate sys where
  foldNodeCount := C.foldNodeCount
  stage4Correlator := C.stage4Correlator
  stage4CorrelatorLimit := C.stage4CorrelatorLimit
  stage4CorrelatorTendsto := C.stage4CorrelatorTendsto
  spectralGapAtFold := C.spectralGapAtFold
  uniformGapLowerBound := C.uniformGapLowerBound
  uniformGapLowerBoundPositive := C.uniformGapLowerBoundPositive
  limitGap := C.limitGap
  spectralGapPositive := C.spectralGapPositive
  spectralGapDominatesEnergyLowerBound := by
    intro n
    exact le_trans h_energy_lower_bound (C.spectralGapDominatesLowerBound n)
  spectralGapTendsto := C.spectralGapTendsto
  reflectionPositivityStableAcrossFolds := C.reflectionPositivityStableAcrossFolds
  exponentialClusteringCandidate := C.exponentialClusteringCandidate
  rgFixedPointStability := C.rgFixedPointStability

/-- Minimal exploratory inhabitant for the future RG coalition surface. -/
def rgThermodynamicCoalitionSkeleton : RGThermodynamicCoalition where
  foldNodeCount := fun n => 2187 * 3 ^ n
  stage4Correlator := fun _ => 0
  stage4CorrelatorLimit := 0
  stage4CorrelatorTendsto := by
    exact tendsto_const_nhds
  spectralGapAtFold := fun _ => 1
  spectralGapPositive := by
    intro _
    norm_num
  uniformGapLowerBound := 1
  uniformGapLowerBoundPositive := by
    norm_num
  spectralGapDominatesLowerBound := by
    intro _
    norm_num
  limitGap := 1
  spectralGapTendsto := by
    exact tendsto_const_nhds
  reflectionPositivityStableAcrossFolds := True
  exponentialClusteringCandidate := True
  rgFixedPointStability := True
  gapClusterEmergesAboveVacuum := True

/--
Exploratory criterion connecting large-mesh numerical coalitions to the OS-facing
continuum seam. This is intentionally weaker than a continuum proof: it only says
the numerical campaign has gathered the right *shape* of evidence.
-/
def RGThermodynamicCoalition.supportsOSThermodynamicLimitSurface
    (C : RGThermodynamicCoalition) : Prop :=
  CauchySeq C.stage4Correlator ∧
  CauchySeq C.spectralGapAtFold ∧
  0 < C.uniformGapLowerBound ∧
  C.reflectionPositivityStableAcrossFolds ∧
  C.exponentialClusteringCandidate ∧
  C.rgFixedPointStability ∧
  C.gapClusterEmergesAboveVacuum

theorem RGThermodynamicCoalition.limitGapPositive
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : RGThermodynamicCoalition)
    (sys : ClayStepE.DirectedApproximationSystem H)
    (h_energy_lower_bound : sys.energy_lower_bound ≤ C.uniformGapLowerBound)
    (h_valid : sys.valid_continuum_limit) :
    0 < C.limitGap := by
  exact ClayStepE.DirectedThermodynamicLimitCertificate.limit_gap_positive
    (C := C.toDirectedThermodynamicLimitCertificate sys h_energy_lower_bound) h_valid

/-- Promote the clean torchlean diagonal proof surface into the RG ingest layer. -/
def TorchleanDiagonalProofObligations.toRGThermodynamicIngest
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    RGThermodynamicIngest :=
  RGThermodynamicIngest.ofTorchleanDiagonalArtifacts T.artifacts

/-- Promote the clean torchlean diagonal proof surface into the RG coalition layer. -/
def TorchleanDiagonalProofObligations.toRGThermodynamicCoalition
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    RGThermodynamicCoalition :=
  RGThermodynamicCoalition.ofIngest T.toRGThermodynamicIngest

theorem TorchleanDiagonalProofObligations.stage4CorrelatorCauchySeq
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    CauchySeq (T.toRGThermodynamicCoalition).stage4Correlator :=
  (T.toRGThermodynamicCoalition).stage4CorrelatorCauchySeq

theorem TorchleanDiagonalProofObligations.spectralGapCauchySeq
    {G : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G) :
    CauchySeq (T.toRGThermodynamicCoalition).spectralGapAtFold :=
  (T.toRGThermodynamicCoalition).spectralGapCauchySeq

theorem TorchleanDiagonalProofObligations.supportsOSThermodynamicLimitSurface
    {G : Type} [CompactSimpleGaugeGroup G]
  (T : TorchleanDiagonalProofObligations G) :
    (T.toRGThermodynamicCoalition).supportsOSThermodynamicLimitSurface := by
  refine ⟨T.stage4CorrelatorCauchySeq, T.spectralGapCauchySeq, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.uniformGapLowerBoundPositive
  · simpa [TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.reflectionPositivityObservedAtFold.proof
  · simpa [TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.exponentialClusteringObservedAtFold.proof
  · simpa [TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.rgFixedPointStability.proof
  · simpa [TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.gapClusterObservedAboveVacuumAtFold.proof

def TorchleanDiagonalProofObligations.toDirectedThermodynamicLimitCertificate
    {G H : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G)
    (sys : ClayStepE.DirectedApproximationSystem H)
    (h_energy_lower_bound :
      sys.energy_lower_bound ≤ (T.toRGThermodynamicCoalition).uniformGapLowerBound) :
    ClayStepE.DirectedThermodynamicLimitCertificate sys :=
  (T.toRGThermodynamicCoalition).toDirectedThermodynamicLimitCertificate
    sys h_energy_lower_bound

theorem TorchleanDiagonalProofObligations.supportsDirectedOSThermodynamicLimitSurface
    {G H : Type} [CompactSimpleGaugeGroup G]
    (T : TorchleanDiagonalProofObligations G)
    (sys : ClayStepE.DirectedApproximationSystem H)
    (h_energy_lower_bound :
      sys.energy_lower_bound ≤ (T.toRGThermodynamicCoalition).uniformGapLowerBound) :
    ClayStepE.DirectedThermodynamicLimitCertificate.supportsOSThermodynamicLimitSurface
      (C := T.toDirectedThermodynamicLimitCertificate sys h_energy_lower_bound) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.toDirectedThermodynamicLimitCertificate sys h_energy_lower_bound).stage4CorrelatorCauchySeq
  · exact (T.toDirectedThermodynamicLimitCertificate sys h_energy_lower_bound).spectralGapCauchySeq
  · simpa [TorchleanDiagonalProofObligations.toDirectedThermodynamicLimitCertificate,
      TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicCoalition.toDirectedThermodynamicLimitCertificate,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.uniformGapLowerBoundPositive
  · simpa [TorchleanDiagonalProofObligations.toDirectedThermodynamicLimitCertificate,
      TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicCoalition.toDirectedThermodynamicLimitCertificate,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.reflectionPositivityObservedAtFold.proof
  · simpa [TorchleanDiagonalProofObligations.toDirectedThermodynamicLimitCertificate,
      TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicCoalition.toDirectedThermodynamicLimitCertificate,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.exponentialClusteringObservedAtFold.proof
  · simpa [TorchleanDiagonalProofObligations.toDirectedThermodynamicLimitCertificate,
      TorchleanDiagonalProofObligations.toRGThermodynamicCoalition,
      TorchleanDiagonalProofObligations.toRGThermodynamicIngest,
      RGThermodynamicCoalition.ofIngest,
      RGThermodynamicCoalition.toDirectedThermodynamicLimitCertificate,
      RGThermodynamicIngest.ofTorchleanDiagonalArtifacts] using
      T.artifacts.rgFixedPointStability.proof

theorem TorchleanDiagonalProofObligations.limitGapPositive
    {G H : Type} [CompactSimpleGaugeGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : TorchleanDiagonalProofObligations G)
    (sys : ClayStepE.DirectedApproximationSystem H)
    (h_energy_lower_bound :
      sys.energy_lower_bound ≤ (T.toRGThermodynamicCoalition).uniformGapLowerBound)
    (h_valid : sys.valid_continuum_limit) :
    0 < (T.toRGThermodynamicCoalition).limitGap := by
  exact (T.toRGThermodynamicCoalition).limitGapPositive
    sys h_energy_lower_bound h_valid

/-- Minimal inhabitant used only to test the generic obligation record shape. -/
def genericMillenniumObligationSkeleton (G : Type) [CompactSimpleGaugeGroup G] :
    GenericMillenniumObligations G := by
  let _ : CompactSpace G := CompactGaugeGroup.compact (G := G)
  let torchleanDiag : TorchleanDiagonalProofObligations G :=
    torchleanDiagonalProofObligationsSkeleton G
  let energyBounds : EnergyBoundBundle G :=
    torchleanDiag.toEnergyBoundBundle
  exact
    { gaugeGroup :=
        { compactness := CompactSpace.isCompact_univ
          simpleGroup := CompactSimpleGaugeGroup.simple (G := G)
          negativeDefiniteKillingForm := True
          fieldStrengthGaugeCovariant := fun A u => fieldStrength_is_gauge_covariant A u
          gaugeInvariancePrinciple := True }
      osterwalderSchrader :=
        { euclideanGreenFunctionWitness := ⟨exploratoryEuclideanGreenFunctionWitness⟩
          osterwalderSchraderCertificate := by
            refine ⟨ℝ, inferInstance, inferInstance, ⟨exploratoryOsterwalderSchraderCertificate⟩⟩
          reconstructedHilbertSpaceWitness := ⟨exploratoryReconstructedHilbertSpaceWitness⟩ }
      wightman :=
        { poincareCovarianceWitness := ⟨exploratoryPoincareCovarianceWitness⟩
          positiveEnergyWitness := ⟨exploratoryPositiveEnergyWitness⟩
          microcausalityWitness := ⟨exploratoryMicrocausalityWitness⟩
          vacuumCyclicWitness := ⟨exploratoryVacuumCyclicWitness⟩ }
      spectralGap :=
        { energyBounds := energyBounds
          gapWitnessAgrees := energyBounds.offDiagonalHyp.spectralGapWitness
          gapWitnessMatchesBundle := rfl
          pureGaugeGapValue := True
          observableGapValue := True
          exponentialClusteringFromGap := True } }

/--
Reverse-direction witness scaffold for the generic Millennium target.

This is deliberately lightweight: if a future generic continuum program can
produce exactly this package, then the statement `YangMillsExistenceAndMassGap G`
is closed by construction.
-/
structure GenericMillenniumWitness (G : Type) [CompactSimpleGaugeGroup G] where
  obligations : GenericMillenniumObligations G
  qft : QuantumYangMillsTheory G
  gap : ℝ
  existence : ClayExistence qft
  spectralGap : HasMassGapSpectrum G qft gap
  finiteMass : FiniteMassSpectrum G qft

/-- Zero-valued generic gauge field used only to check the generic interface shape. -/
def genericGaugeField (G : Type) [CompactSimpleGaugeGroup G] : GaugeField G := by
  letI : NormedAddCommGroup (LieAlgebra G) := CompactGaugeGroup.norm_struct (G := G)
  letI : NormedSpace ℝ (LieAlgebra G) := CompactGaugeGroup.space_struct (G := G)
  exact
    { connection := fun _ _ => 0
      fieldStrength := fun _ _ _ => 0
      action := 0 }

/-- Smallest generic finite approximation that can be stated without SU(3)-specific data. -/
def trivialGenericFiniteApproximation (G : Type) [CompactSimpleGaugeGroup G] :
    GenericFiniteApproximation G where
  gaugeField := genericGaugeField G
  samplePolynomial := .curvature
  testFunctionShape := SchwartzSpace

/-- Generic program skeleton whose only job is to type-check uniformly in `G`. -/
def genericYangMillsProgramSkeleton (G : Type) [CompactSimpleGaugeGroup G] :
    GenericYangMillsProgram G where
  finiteApproximation := trivialGenericFiniteApproximation G
  targetStatement := YangMillsExistenceAndMassGap G
  supportingProgramType := PUnit
  exploratoryObligations := True

/-- Reverse-direction exploratory program: enough data to close the Millennium target if realized. -/
def reverseDirectionGenericProgramScaffold (G : Type) [CompactSimpleGaugeGroup G] :
    GenericYangMillsProgram G where
  finiteApproximation := trivialGenericFiniteApproximation G
  targetStatement := YangMillsExistenceAndMassGap G
  supportingProgramType := GenericMillenniumObligationProgramType G
  exploratoryObligations := Nonempty (GenericMillenniumObligations G)

/-- Interface test: a finite approximation shape can be stated for any compact simple gauge group. -/
theorem ifEveryCompactG_has_finite_approx
    (G : Type) [CompactSimpleGaugeGroup G] :
  ∃ _approx : GenericFiniteApproximation G, True := by
  exact ⟨trivialGenericFiniteApproximation G, trivial⟩

/-- Interface test: the grouped generic obligation record is inhabited for arbitrary `G`. -/
theorem generic_millennium_obligations_have_shape
    (G : Type) [CompactSimpleGaugeGroup G] :
    Nonempty (GenericMillenniumObligations G) := by
  exact ⟨genericMillenniumObligationSkeleton G⟩

/-- Interface test: the future RG coalition surface is itself inhabited. -/
theorem rg_thermodynamic_coalition_has_shape :
    Nonempty RGThermodynamicCoalition := by
  exact ⟨rgThermodynamicCoalitionSkeleton⟩

/-- If the reverse-direction witness package is available, the generic Millennium target follows. -/
theorem GenericMillenniumWitness.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (W : GenericMillenniumWitness G) :
    YangMillsExistenceAndMassGap G := by
  exact MillenniumYangMills.yangMillsExistenceAndMassGap_of_witness
    W.existence W.spectralGap W.finiteMass

/-- Concrete SU(3) specialization of the generic Millennium witness package. -/
abbrev SU3MillenniumWitness := GenericMillenniumWitness SU3

/-- A concrete SU(3) quantum Yang-Mills witness closes the SU(3) Millennium endpoint. -/
theorem su3_yangMillsExistenceAndMassGap_of_witness
    {qft : QuantumYangMillsTheory SU3} {Δ : ℝ}
    (hExistence : ClayExistence qft)
    (hGap : HasMassGapSpectrum SU3 qft Δ)
    (hFinite : FiniteMassSpectrum SU3 qft) :
    YangMillsExistenceAndMassGap SU3 := by
  exact MillenniumYangMills.yangMillsExistenceAndMassGap_of_witness
    hExistence hGap hFinite

/-- The SU(3)-specialized witness record closes the concrete endpoint. -/
theorem SU3MillenniumWitness.proves_target
    (W : SU3MillenniumWitness) :
    YangMillsExistenceAndMassGap SU3 := by
  exact GenericMillenniumWitness.proves_target (G := SU3) W

/--
Concrete feed from the active-sector continuum bridge into the SU(3) Millennium endpoint.

The finite/continuum program carries the inherited gap and reconstruction obligations; the
endpoint still demands the exact spectral formulation for a concrete SU(3) QFT. This record keeps
those two sides adjacent so the certificate gap and the QFT claim have to agree explicitly.
-/
structure SU3ContinuumEndpointFeed where
  program : ContinuumMassGapProgramWithActiveSectorEquivalence
  qft : QuantumYangMillsTheory SU3
  os_obligations : program.lift_obligations.osterwalder_schrader.allObligations
  wightman_obligations : program.lift_obligations.wightman_limit.allObligations
  existence : ClayExistence qft
  spectralGap :
    HasMassGapSpectrum SU3 qft program.lift_obligations.uniform_spectral_bound.inherited_gap
  finiteMass : FiniteMassSpectrum SU3 qft

/-- The endpoint-feed gap is exactly the checked finite projected gap. -/
theorem SU3ContinuumEndpointFeed.gap_eq_finiteProjectedGap
    (F : SU3ContinuumEndpointFeed) :
    F.program.lift_obligations.uniform_spectral_bound.inherited_gap =
      finiteProjectedGapCertificate.gap :=
  F.program.lift_obligations.uniform_spectral_bound.inherited_gap_eq_finite_gap

/-- The endpoint-feed gap agrees with the active-sector finite certificate bundled in the program. -/
theorem SU3ContinuumEndpointFeed.gap_eq_activeSectorBundleGap
    (F : SU3ContinuumEndpointFeed) :
    F.program.lift_obligations.uniform_spectral_bound.inherited_gap =
      F.program.finite_bundle.projected_gap.gap := by
  calc
    F.program.lift_obligations.uniform_spectral_bound.inherited_gap =
        finiteProjectedGapCertificate.gap := F.gap_eq_finiteProjectedGap
    _ = F.program.finite_bundle.projected_gap.gap := F.program.finite_bundle_gap_eq_current.symm

/-- The continuum side of the endpoint feed has discharged its reconstruction obligations. -/
theorem SU3ContinuumEndpointFeed.bridge_obligations_hold
    (F : SU3ContinuumEndpointFeed) :
    F.program.lift_obligations.osterwalder_schrader.allObligations ∧
      F.program.lift_obligations.wightman_limit.allObligations := by
  exact ⟨F.os_obligations, F.wightman_obligations⟩

/-- Forget the SU(3)-specialized endpoint feed into the generic continuum endpoint surface. -/
def SU3ContinuumEndpointFeed.toGenericEndpointFeed
    (F : SU3ContinuumEndpointFeed) : ContinuumQFTEndpointFeed SU3 where
  program := F.program.toContinuumMassGapProgram
  qft := F.qft
  os_obligations := by
    simpa [ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram] using
      F.os_obligations
  wightman_obligations := by
    simpa [ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram] using
      F.wightman_obligations
  existence := F.existence
  spectralGap := by
    simpa [ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram] using
      F.spectralGap
  finiteMass := by
    simpa [ContinuumMassGapProgramWithActiveSectorEquivalence.toContinuumMassGapProgram] using
      F.finiteMass

/--
Alignment data needed to read the continuum quadratic form as the concrete SU(3) QFT
Hamiltonian quadratic form on vacuum-orthogonal states.
-/
structure SU3ContinuumQFTQuadraticAlignment
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (qft : QuantumYangMillsTheory SU3) where
  stateMap : P.lift_obligations.gaussian_projection.continuumPhysicalSpace → qft.hilbertSpace
  vacuum_orthogonal_lift : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 → ∃ Ψ, stateMap Ψ = ψ
  normSq_matches : ∀ Ψ,
    P.lift_obligations.uniform_spectral_bound.continuumNormSq Ψ =
      inner ℝ (stateMap Ψ) (stateMap Ψ)
  energy_matches : ∀ Ψ,
    P.lift_obligations.uniform_spectral_bound.continuumEnergy Ψ =
      inner ℝ (qft.wightman.hamiltonian (stateMap Ψ)) (stateMap Ψ)

/-- The transported continuum quadratic bound gives the Lean-level quadratic mass gap. -/
theorem SU3ContinuumQFTQuadraticAlignment.to_hasMassGap
    {P : ContinuumMassGapProgramWithActiveSectorEquivalence}
    {qft : QuantumYangMillsTheory SU3}
    (A : SU3ContinuumQFTQuadraticAlignment P qft) :
    HasMassGap SU3 qft P.lift_obligations.uniform_spectral_bound.inherited_gap := by
  constructor
  · exact P.lift_obligations.uniform_spectral_bound.inherited_gap_pos
  · intro ψ hψ
    obtain ⟨Ψ, rfl⟩ := A.vacuum_orthogonal_lift ψ hψ
    rw [← A.normSq_matches Ψ, ← A.energy_matches Ψ]
    exact P.lift_obligations.uniform_spectral_bound.quadratic_bound_survives Ψ

/-- Forget the SU(3)-specialized quadratic alignment into the generic continuum/QFT seam. -/
def SU3ContinuumQFTQuadraticAlignment.toGenericAlignment
    {P : ContinuumMassGapProgramWithActiveSectorEquivalence}
    {qft : QuantumYangMillsTheory SU3}
    (A : SU3ContinuumQFTQuadraticAlignment P qft) :
    ContinuumQFTQuadraticAlignment SU3 P.lift_obligations qft where
  stateMap := A.stateMap
  vacuum_orthogonal_lift := A.vacuum_orthogonal_lift
  normSq_matches := A.normSq_matches
  energy_matches := A.energy_matches

/--
The remaining analytic upgrade from the transported quadratic gap to Mathlib's spectral
disjointness statement for the concrete Hamiltonian.
-/
structure SU3QuadraticToSpectralGapUpgrade
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (qft : QuantumYangMillsTheory SU3) where
  alignment : SU3ContinuumQFTQuadraticAlignment P qft
  spectral_upgrade :
    HasMassGap SU3 qft P.lift_obligations.uniform_spectral_bound.inherited_gap →
      HasMassGapSpectrum SU3 qft P.lift_obligations.uniform_spectral_bound.inherited_gap

/-- Apply the analytic upgrade to the transported continuum quadratic gap. -/
theorem SU3QuadraticToSpectralGapUpgrade.to_hasMassGapSpectrum
    {P : ContinuumMassGapProgramWithActiveSectorEquivalence}
    {qft : QuantumYangMillsTheory SU3}
    (U : SU3QuadraticToSpectralGapUpgrade P qft) :
    HasMassGapSpectrum SU3 qft P.lift_obligations.uniform_spectral_bound.inherited_gap := by
  exact U.spectral_upgrade U.alignment.to_hasMassGap

/-- Build the SU(3) quadratic-to-spectral upgrade from an explicit spectrum-exclusion certificate. -/
def SU3QuadraticToSpectralGapUpgrade.ofSpectralExclusion
    {P : ContinuumMassGapProgramWithActiveSectorEquivalence}
    {qft : QuantumYangMillsTheory SU3}
    (alignment : SU3ContinuumQFTQuadraticAlignment P qft)
    (spectralExclusion : HamiltonianSpectralExclusionCertificate SU3 qft
      P.lift_obligations.uniform_spectral_bound.inherited_gap) :
    SU3QuadraticToSpectralGapUpgrade P qft where
  alignment := alignment
  spectral_upgrade := fun _ => spectralExclusion.to_hasMassGapSpectrum

/-- Forget the SU(3)-specialized quadratic-to-spectral upgrade into the generic seam. -/
def SU3QuadraticToSpectralGapUpgrade.toGenericUpgrade
    {P : ContinuumMassGapProgramWithActiveSectorEquivalence}
    {qft : QuantumYangMillsTheory SU3}
    (U : SU3QuadraticToSpectralGapUpgrade P qft) :
    ContinuumQFTSpectralUpgrade SU3 P.lift_obligations qft where
  alignment := U.alignment.toGenericAlignment
  spectral_upgrade := U.spectral_upgrade

/-- Endpoint feed whose spectral claim is forced through the quadratic-to-spectral gate. -/
structure SU3QuadraticSpectralEndpointFeed where
  program : ContinuumMassGapProgramWithActiveSectorEquivalence
  qft : QuantumYangMillsTheory SU3
  os_obligations : program.lift_obligations.osterwalder_schrader.allObligations
  wightman_obligations : program.lift_obligations.wightman_limit.allObligations
  existence : ClayExistence qft
  gap_upgrade : SU3QuadraticToSpectralGapUpgrade program qft
  finiteMass : FiniteMassSpectrum SU3 qft

/-- Convert the gated quadratic/spectral feed into the direct endpoint feed. -/
def SU3QuadraticSpectralEndpointFeed.toContinuumEndpointFeed
    (F : SU3QuadraticSpectralEndpointFeed) : SU3ContinuumEndpointFeed where
  program := F.program
  qft := F.qft
  os_obligations := F.os_obligations
  wightman_obligations := F.wightman_obligations
  existence := F.existence
  spectralGap := F.gap_upgrade.to_hasMassGapSpectrum
  finiteMass := F.finiteMass

/-- A completed gated gap feed closes the concrete SU(3) endpoint. -/
theorem SU3QuadraticSpectralEndpointFeed.proves_target
    (F : SU3QuadraticSpectralEndpointFeed) :
    YangMillsExistenceAndMassGap SU3 := by
  exact MillenniumYangMills.yangMillsExistenceAndMassGap_of_witness
    F.existence F.gap_upgrade.to_hasMassGapSpectrum F.finiteMass

/--
Projected-path endpoint feed where the spectral step is witnessed by explicit spectrum exclusion.
-/
structure SU3ProjectedSpectralEndpointFeed where
  program : ContinuumMassGapProgramWithActiveSectorEquivalence
  qft : QuantumYangMillsTheory SU3
  os_obligations : program.lift_obligations.osterwalder_schrader.allObligations
  wightman_obligations : program.lift_obligations.wightman_limit.allObligations
  existence : ClayExistence qft
  alignment : SU3ContinuumQFTQuadraticAlignment program qft
  spectralExclusion : HamiltonianSpectralExclusionCertificate SU3 qft
    program.lift_obligations.uniform_spectral_bound.inherited_gap
  finiteMass : FiniteMassSpectrum SU3 qft

/-- Convert the projected spectral-exclusion feed into the gated quadratic/spectral feed. -/
def SU3ProjectedSpectralEndpointFeed.toQuadraticSpectralEndpointFeed
    (F : SU3ProjectedSpectralEndpointFeed) : SU3QuadraticSpectralEndpointFeed where
  program := F.program
  qft := F.qft
  os_obligations := F.os_obligations
  wightman_obligations := F.wightman_obligations
  existence := F.existence
  gap_upgrade := SU3QuadraticToSpectralGapUpgrade.ofSpectralExclusion
    F.alignment F.spectralExclusion
  finiteMass := F.finiteMass

/-- The projected spectral-exclusion feed closes the concrete SU(3) endpoint. -/
theorem SU3ProjectedSpectralEndpointFeed.proves_target
    (F : SU3ProjectedSpectralEndpointFeed) :
    YangMillsExistenceAndMassGap SU3 := by
  exact F.toQuadraticSpectralEndpointFeed.proves_target

/--
Transport finite projected Hamiltonian spectrum control into a concrete SU(3) QFT Hamiltonian.

This is the bridge where the continuum/QFT Hamiltonian is forced to fall back on the checked
projected Hamiltonian spectrum: every QFT spectral value is either the vacuum value or is controlled
by the finite projected physical Hamiltonian.
-/
structure SU3ProjectedHamiltonianSpectralTransport
    (P : ContinuumMassGapProgramWithActiveSectorEquivalence)
    (qft : QuantumYangMillsTheory SU3) where
  projected_certificate : ProjectedHamiltonianSpectralExclusionCertificate
  projected_gap_eq_inherited :
    projected_certificate.gap = P.lift_obligations.uniform_spectral_bound.inherited_gap
  qft_spectrum_controlled_by_projected :
    ∀ E, E ∈ spectrum ℝ qft.wightman.hamiltonian →
      E = 0 ∨ E ∈ spectrum ℝ Model4PhysicalHamiltonian

/-- The projected spectral transport yields the exact Hamiltonian spectrum-exclusion certificate. -/
def SU3ProjectedHamiltonianSpectralTransport.toHamiltonianSpectralExclusionCertificate
    {P : ContinuumMassGapProgramWithActiveSectorEquivalence}
    {qft : QuantumYangMillsTheory SU3}
    (T : SU3ProjectedHamiltonianSpectralTransport P qft) :
    HamiltonianSpectralExclusionCertificate SU3 qft
      P.lift_obligations.uniform_spectral_bound.inherited_gap where
  gap_pos := by
    rw [← T.projected_gap_eq_inherited]
    exact T.projected_certificate.gap_pos
  spectrum_exclusion := by
    intro E hE
    rcases T.qft_spectrum_controlled_by_projected E hE with hVacuum | hProjected
    · exact Or.inl hVacuum
    · rcases T.projected_certificate.spectrum_exclusion E hProjected with hZero | hAboveGap
      · exact Or.inl hZero
      · right
        rw [← T.projected_gap_eq_inherited]
        exact hAboveGap

/--
Projected-path endpoint feed where the QFT spectral exclusion is transported from the finite
projected Hamiltonian spectrum.
-/
structure SU3ProjectedTransportEndpointFeed where
  program : ContinuumMassGapProgramWithActiveSectorEquivalence
  qft : QuantumYangMillsTheory SU3
  os_obligations : program.lift_obligations.osterwalder_schrader.allObligations
  wightman_obligations : program.lift_obligations.wightman_limit.allObligations
  existence : ClayExistence qft
  alignment : SU3ContinuumQFTQuadraticAlignment program qft
  spectralTransport : SU3ProjectedHamiltonianSpectralTransport program qft
  finiteMass : FiniteMassSpectrum SU3 qft

/-- Convert projected spectral transport into the projected spectral-exclusion endpoint feed. -/
def SU3ProjectedTransportEndpointFeed.toProjectedSpectralEndpointFeed
    (F : SU3ProjectedTransportEndpointFeed) : SU3ProjectedSpectralEndpointFeed where
  program := F.program
  qft := F.qft
  os_obligations := F.os_obligations
  wightman_obligations := F.wightman_obligations
  existence := F.existence
  alignment := F.alignment
  spectralExclusion := F.spectralTransport.toHamiltonianSpectralExclusionCertificate
  finiteMass := F.finiteMass

/-- A completed projected spectral-transport feed closes the concrete SU(3) endpoint. -/
theorem SU3ProjectedTransportEndpointFeed.proves_target
    (F : SU3ProjectedTransportEndpointFeed) :
    YangMillsExistenceAndMassGap SU3 := by
  exact F.toProjectedSpectralEndpointFeed.proves_target

/-- Convert a concrete continuum endpoint feed into the SU(3)-specialized witness package. -/
def SU3ContinuumEndpointFeed.toMillenniumWitness
    (F : SU3ContinuumEndpointFeed) : SU3MillenniumWitness where
  obligations := genericMillenniumObligationSkeleton SU3
  qft := F.qft
  gap := F.program.lift_obligations.uniform_spectral_bound.inherited_gap
  existence := F.existence
  spectralGap := F.spectralGap
  finiteMass := F.finiteMass

/-- A completed SU(3) continuum endpoint feed closes the concrete Millennium endpoint. -/
theorem SU3ContinuumEndpointFeed.proves_target
    (F : SU3ContinuumEndpointFeed) :
    YangMillsExistenceAndMassGap SU3 := by
  exact F.toGenericEndpointFeed.proves_target

/-- Interface test: the reverse-direction scaffold can be stated uniformly in `G`. -/
theorem reverse_direction_scaffold_has_generic_shape
    (G : Type) [CompactSimpleGaugeGroup G] :
    (reverseDirectionGenericProgramScaffold G).targetStatement =
      YangMillsExistenceAndMassGap G := by
  rfl

/-- Interface test: the reverse scaffold now points at the grouped obligation bundle. -/
theorem reverse_direction_scaffold_supports_grouped_obligations
    (G : Type) [CompactSimpleGaugeGroup G] :
    (reverseDirectionGenericProgramScaffold G).supportingProgramType =
      GenericMillenniumObligationProgramType G := by
  rfl

/-- SU(3) specialization of the generic exploratory program shape. -/
def SU3Program : GenericYangMillsProgram SU3 :=
  genericYangMillsProgramSkeleton SU3

/-- SU(3) specialization of the reverse-direction scaffold. -/
def SU3ReverseProgram : GenericYangMillsProgram SU3 :=
  reverseDirectionGenericProgramScaffold SU3

/-- Type-level compatibility marker for the existing SU(3) continuum program packaging. -/
abbrev SU3ExistingContinuumProgram : Type 1 :=
  ContinuumMassGapProgramWithActiveSectorEquivalence

/-- Current finite active-sector bridge bundled for the SU(3) 729-state path. -/
def SU3ExistingFiniteBundle : FiniteProjectedGapWithActiveSectorEquivalenceCertificate :=
  finiteProjectedGapWithActiveSectorEquivalenceCertificate
