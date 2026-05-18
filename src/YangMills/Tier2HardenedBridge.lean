import MassGapBForwardChain

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace Tier2HardenedBridge

/-!
# Tier 2 Hardening Bridge

This file is the no-handwave layer for the merger.  It records which Tier 2
external surfaces are usable as proof fuel, which are only patterns, and which
remain blocked by axioms/sorries.  It also gives a hardened endpoint wrapper
that requires non-template W5/W6 data to be installed in the Wightman-limit
certificate.
-/

/-- Audit status for Tier 2 infrastructure surfaces. -/
inductive Tier2Status where
  | verifiedInterfaceCandidate
  | mixedProofDebt
  | blockedByAxioms
  | patternOnly
deriving DecidableEq, Repr

/-- A concrete Tier 2 surface discovered in the local external repos. -/
structure Tier2Surface where
  repo : String
  file : String
  declaration : String
  status : Tier2Status
  proofUse : String
  caveat : String
deriving Repr

/-- Backend-independent OS-to-Wightman reconstruction interface from `pphi2`. -/
def reconstructionInterfacesEntry : Tier2Surface where
  repo := "mrdouglasny/pphi2"
  file := "Common/QFT/Euclidean/ReconstructionInterfaces.lean"
  declaration := "wightmanExistsOfLinearGrowthAndReconstruction"
  status := .verifiedInterfaceCandidate
  proofUse := "keep OS + linear-growth reconstruction as explicit inputs instead of a slogan"
  caveat := "This is an interface theorem; a concrete 4D Yang-Mills reconstruction backend is still needed."

/-- Gaussian cylinder OS package: useful shape, but the file records axiomatic RP/analyticity inputs. -/
def cylinderGaussianOSEntry : Tier2Surface where
  repo := "mrdouglasny/pphi2"
  file := "future/CylinderContinuumLimit/CylinderOSAxioms.lean"
  declaration := "cylinderGaussian_satisfies_OS"
  status := .mixedProofDebt
  proofUse := "OS0-OS3 packaging pattern for Gaussian measures"
  caveat := "Its own comments mark OS0 analyticity and OS3 lattice RP as axiomatic inputs."

/-- GFF4D/OSforGFF contains the broadest OS/GFF stack and needs declaration-level audit before import. -/
def gff4dOSforGFFEntry : Tier2Surface where
  repo := "GFF4D-main"
  file := "OSforGFF.lean"
  declaration := "GFFmaster / OS0_GFF / OS1_GFF / OS2_GFF / OS3_GFF / OS4_Clustering"
  status := .verifiedInterfaceCandidate
  proofUse := "candidate source for OS reflection positivity, GFF construction, and clustering surfaces"
  caveat := "Root import is promising, but individual declarations must be audited before theorem import."

/-- Markov semigroups gives Dobrushin, LSI, hypercontractivity, and convergence tools. -/
def markovSemigroupsEntry : Tier2Surface where
  repo := "markov-semigroups-main"
  file := "MarkovSemigroups.lean"
  declaration := "Dobrushin.*, LogSobolev, Hypercontractivity, Convergence.SpectralGap"
  status := .mixedProofDebt
  proofUse := "candidate analytic engine for clustering, uniqueness, and convergence estimates"
  caveat := "The root explicitly imports sorry-free concrete instances and work-in-progress instances; use only audited declarations."

/-- Interacting cylinder OS is currently blocked because reflection/time-invariance steps are axiomatized. -/
def interactingCylinderOSEntry : Tier2Surface where
  repo := "mrdouglasny/pphi2"
  file := "future/CylinderContinuumLimit/CylinderInteractingOS.lean"
  declaration := "cylinderInteracting_os2_reflection / CylinderOS3_ReflectionPositivity"
  status := .blockedByAxioms
  proofUse := "pattern for interacting OS inheritance"
  caveat := "Do not use as theorem fuel until the axioms are replaced by proofs."

/-- Provenance options for W5 vacuum uniqueness. Template constructors are intentionally not hardened. -/
inductive W5ProofSource where
  | spanTemplate
  | scalarTemplate
  | jentzschSpectralSimplicity
  | sectorMergeAnalysis
  | ergodicMarkovUniqueness
  | userAnalyticProof
deriving DecidableEq, Repr

namespace W5ProofSource

def hardened : W5ProofSource → Prop
  | .spanTemplate => False
  | .scalarTemplate => False
  | _ => True

end W5ProofSource

/-- Provenance options for W6 regularity. The zero witness is intentionally not hardened. -/
inductive W6ProofSource where
  | zeroTemplate
  | gaussianMomentBounds
  | hypercontractiveBounds
  | osLinearGrowth
  | schwartzNuclearity
  | userAnalyticProof
deriving DecidableEq, Repr

namespace W6ProofSource

def hardened : W6ProofSource → Prop
  | .zeroTemplate => False
  | _ => True

end W6ProofSource

/-- Concrete W5 data whose source is not one of the template witnesses. -/
structure ConcreteVacuumUniquenessData
    (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  source : W5ProofSource
  source_hardened : source.hardened
  vacuum : H
  vacuum_like : H → Prop
  vacuum_like_vacuum : vacuum_like vacuum
  unique_up_to_scaling : ∀ ψ, vacuum_like ψ → ∃ c : ℝ, ψ = c • vacuum

namespace ConcreteVacuumUniquenessData

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Convert hardened W5 analytic data into the existing W5 witness shape. -/
def toVacuumUniqueWitness (D : ConcreteVacuumUniquenessData H) : VacuumUniqueWitness where
  carrier := H
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  vacuum := D.vacuum
  vacuum_like := D.vacuum_like
  unique_up_to_scaling := D.unique_up_to_scaling

theorem holds (D : ConcreteVacuumUniquenessData H) : D.toVacuumUniqueWitness.holds :=
  D.toVacuumUniqueWitness.holds_of_witness

end ConcreteVacuumUniquenessData

/-- Concrete W6 data whose source is not the zero-function template. -/
structure ConcreteRegularityData where
  source : W6ProofSource
  source_hardened : source.hardened
  nPointFunction : ∀ n : ℕ, (Fin n → SchwartzSpace) → ℝ
  regularityBudget : ℕ → ℝ
  regularityBudget_nonneg : ∀ n, 0 ≤ regularityBudget n
  continuous_nPointFunction : ∀ n, Continuous (nPointFunction n)
  bounded_by_budget : ∀ n fs, |nPointFunction n fs| ≤ regularityBudget n

namespace ConcreteRegularityData

/-- Convert hardened W6 analytic data into the existing W6 witness shape. -/
def toRegularityWitness (D : ConcreteRegularityData) : RegularityWitness where
  nPointFunction := D.nPointFunction
  regularityBudget := D.regularityBudget
  continuous_nPointFunction := D.continuous_nPointFunction
  bounded_by_budget := D.bounded_by_budget

theorem holds (D : ConcreteRegularityData) : D.toRegularityWitness.holds :=
  D.toRegularityWitness.holds_of_witness

end ConcreteRegularityData

/--
Endpoint inputs plus installed non-template W5/W6 data.  This wrapper does not
change the endpoint theorem; it prevents us from calling the chain "hardened"
while the Wightman certificate still contains the old span/zero templates.
-/
structure HardenedEndpointInputs (G : Type) [CompactSimpleGaugeGroup G] where
  base : MassGapBForwardChain.EndpointInputs G
  w5_data : ConcreteVacuumUniquenessData base.qft.hilbertSpace
  w6_data : ConcreteRegularityData
  w5_installed : base.lift.wightman_limit.vacuum_unique_in_limit =
    w5_data.toVacuumUniqueWitness
  w6_installed : base.lift.wightman_limit.regularity_in_limit =
    w6_data.toRegularityWitness

namespace HardenedEndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/-- The installed non-template W5/W6 data upgrades the Wightman certificate to extended obligations. -/
theorem extendedWightmanObligations (I : HardenedEndpointInputs G) :
    I.base.lift.wightman_limit.extendedObligations := by
  refine ⟨I.base.h_w, ?_, ?_⟩
  · rw [I.w5_installed]
    exact I.w5_data.holds
  · rw [I.w6_installed]
    exact I.w6_data.holds

/-- The hardened inputs still prove the compact-gauge-group core endpoint. -/
theorem proves_core_endpoint (I : HardenedEndpointInputs G) :
    CoreYangMillsExistenceAndMassGap G :=
  I.base.proves_core_endpoint

/-- The hardened inputs still prove the simple-gauge-group Millennium endpoint. -/
theorem proves_target (I : HardenedEndpointInputs G) :
    YangMillsExistenceAndMassGap G :=
  I.base.proves_target

/-- Optional clustering output is inherited from the base endpoint inputs. -/
theorem yields_clustering (I : HardenedEndpointInputs G)
    (h_implies : MassGapImpliesClustering G I.base.qft) :
    ClusteringProperty G I.base.qft I.base.lift.uniform_spectral_bound.inherited_gap :=
  I.base.yields_clustering h_implies

end HardenedEndpointInputs

end Tier2HardenedBridge
