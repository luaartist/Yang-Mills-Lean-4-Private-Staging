import Tier2HardenedBridge

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace ClayStandardRoute

/-!
# Standard Clay Route Bridge

This file deliberately brackets the speculative 4D kappa-vortex picture and
records the more orthodox route toward a Clay-level Yang--Mills mass-gap proof:

1. Euclidean Schwinger data satisfying OS hypotheses plus linear growth.
2. OS-to-Wightman reconstruction.
3. Exponential clustering or decay estimates from lattice/Markov tools.
4. Jentzsch/Perron-Frobenius spectral separation.
5. Transport of that separation to the Hamiltonian spectrum certificate.
6. Non-template W5/W6 data installed in the endpoint chain.

The module is intentionally a bridge of explicit obligations.  It does not
claim that the external repositories prove 4D continuum Yang--Mills; it tells
Lean exactly what the standard route must supply before the endpoint can be
called Clay-facing.
-/

/-- Audit status for standard-route external proof fuel. -/
inductive StandardRouteStatus where
  | provedExternalCandidate
  | interfaceCandidate
  | needsTransport
  | mixedProofDebt
  | blocked
  | quarantined
deriving DecidableEq, Repr

/-- A route entry names a source, the useful theorem surface, and the remaining caveat. -/
structure StandardRouteEntry where
  routeStep : String
  source : String
  leanSurface : String
  status : StandardRouteStatus
  role : String
  caveat : String
deriving Repr

/-- Douglas `lgt`: a proved strong-coupling exponential-rate theorem on the lattice. -/
def lgtExponentialRateEntry : StandardRouteEntry where
  routeStep := "lattice exponential decay"
  source := "mrdouglasny/lgt"
  leanSurface := "LGT.MassGap.StrongCoupling.ym_mass_gap_rate_exists"
  status := .provedExternalCandidate
  role := "candidate exponential clustering/decay input before continuum transport"
  caveat := "Still a strong-coupling lattice theorem; continuum survival and OS identification remain separate."

/-- Douglas `spectral-positivity`: the cleanest current spectral-separation theorem. -/
def jentzschSpectralEntry : StandardRouteEntry where
  routeStep := "spectral separation"
  source := "mrdouglasny/spectral-positivity"
  leanSurface := "SpectralPositivity.Operator.JentzschProof.jentzsch_theorem_proved"
  status := .provedExternalCandidate
  role := "strict top-eigenvalue simplicity and separation for positivity-improving transfer operators"
  caveat := "Requires transport from transfer operator eigenvalues to the chosen QFT Hamiltonian spectrum."

/-- `pphi2` reconstruction interfaces keep OS + linear growth separate from backend details. -/
def pphi2ReconstructionInterfaceEntry : StandardRouteEntry where
  routeStep := "OS reconstruction interface"
  source := "mrdouglasny/pphi2"
  leanSurface := "Common.QFT.Euclidean.wightmanExistsOfLinearGrowthAndReconstruction"
  status := .interfaceCandidate
  role := "backend-independent OS plus linear-growth to Wightman-data interface"
  caveat := "It is an interface theorem; concrete 4D Yang-Mills OS and growth data are still obligations."

/-- GFF4D is a useful OS laboratory, not a direct interacting Yang-Mills proof. -/
def gff4dOSEntry : StandardRouteEntry where
  routeStep := "OS0-OS4 model laboratory"
  source := "GFF4D-main"
  leanSurface := "OSforGFF.OS0_GFF / OS1_GFF / OS2_GFF / OS3_GFF / OS4_Clustering"
  status := .needsTransport
  role := "source of audited Gaussian OS and clustering patterns for W6 regularity"
  caveat := "Gaussian/free-field results must not be mistaken for interacting 4D Yang-Mills."

/-- Markov/Dobrushin tools supply clean finite-range decay ingredients, with some non-core axioms quarantined. -/
def markovDobrushinEntry : StandardRouteEntry where
  routeStep := "Markov uniqueness and clustering"
  source := "markov-semigroups-main"
  leanSurface := "Dobrushin.NeumannSeries.dobrushin_correlation_decay_nn_direct"
  status := .provedExternalCandidate
  role := "candidate W5 uniqueness and clustering mechanism via Dobrushin contraction"
  caveat := "Use the Dobrushin subtree for theorem fuel; keep WorkInProgress/Euclidean and DZ textbook axioms audited separately."

/-- The old kappa-weave axiom file is excluded from the standard route. -/
def kappaWeaveQuarantineEntry : StandardRouteEntry where
  routeStep := "nonstandard vortex intuition"
  source := "local src/KappaWeaveTopology.lean"
  leanSurface := "ungated_simultaneous_application_blowup"
  status := .quarantined
  role := "intuition only; not part of the standard Clay route"
  caveat := "The axiom `Set.Infinite paths → False` is too strong for the proof chain."

/-- The current ordered standard-route map. -/
def standardRouteEntries : List StandardRouteEntry :=
  [ lgtExponentialRateEntry,
    jentzschSpectralEntry,
    pphi2ReconstructionInterfaceEntry,
    gff4dOSEntry,
    markovDobrushinEntry,
    kappaWeaveQuarantineEntry ]

/-- Abstract OS-to-Wightman route, matching the `pphi2` reconstruction interface shape. -/
structure OSWightmanRoute where
  SchwingerFamily : Type
  OSPackage : Type
  WightmanFamily : Type
  osSchwinger : OSPackage → SchwingerFamily
  LinearGrowth : OSPackage → Prop
  WickRotationPair : OSPackage → WightmanFamily → Prop
  schwingerData : SchwingerFamily
  matching_linear_growth : ∃ OS : OSPackage,
    osSchwinger OS = schwingerData ∧ Nonempty (LinearGrowth OS)
  reconstruct : ∀ OS : OSPackage,
    LinearGrowth OS → ∃ Wfn : WightmanFamily, WickRotationPair OS Wfn

namespace OSWightmanRoute

/-- The standard OS route produces Wightman data once linear growth and reconstruction are supplied. -/
theorem existsWightmanData (R : OSWightmanRoute) :
    ∃ Wfn : R.WightmanFamily,
      ∃ OS : R.OSPackage, R.osSchwinger OS = R.schwingerData ∧
        R.WickRotationPair OS Wfn := by
  rcases R.matching_linear_growth with ⟨OS, hOS, hGrowth⟩
  rcases hGrowth with ⟨hGrowth⟩
  rcases R.reconstruct OS hGrowth with ⟨Wfn, hPair⟩
  exact ⟨Wfn, OS, hOS, hPair⟩

end OSWightmanRoute

/-- Exponential clustering surface abstracted from lattice/Markov decay theorems. -/
structure ExponentialClusteringSurface (Point : Type u) where
  massRate : ℝ
  massRate_pos : 0 < massRate
  prefactor : ℝ
  prefactor_nonneg : 0 ≤ prefactor
  distance : Point → Point → ℕ
  correlation : Point → Point → ℝ
  decay_bound : ∀ p q,
    |correlation p q| ≤ prefactor * Real.exp (-massRate * (distance p q : ℝ))

namespace ExponentialClusteringSurface

variable {Point : Type u} (C : ExponentialClusteringSurface Point)

/-- Feed the positive rate into the project's existing clustering-witness slot. -/
def toClusteringWitness {A : DirectedApproximationSystem}
    (sample_index : A.approximationIndex) : ClusteringWitness A where
  sample_index := sample_index
  clustering_rate := C.massRate
  clustering_rate_pos := C.massRate_pos

@[simp] theorem toClusteringWitness_holds {A : DirectedApproximationSystem}
    (sample_index : A.approximationIndex) :
    (C.toClusteringWitness (A := A) sample_index).holds := by
  exact C.massRate_pos

end ExponentialClusteringSurface

/-- Jentzsch/Perron-Frobenius spectral-separation surface after transport to a usable index set. -/
structure JentzschSpectralSurface (Index : Type u) where
  eigenvalue : Index → ℝ
  top : Index
  top_pos : 0 < eigenvalue top
  top_simple : ∀ i, eigenvalue i = eigenvalue top → i = top
  strict_separation : ∀ i, i ≠ top → |eigenvalue i| < eigenvalue top
  spectralGap : ℝ
  spectralGap_pos : 0 < spectralGap
  spectralGap_le_separation : ∀ i, i ≠ top → spectralGap ≤ eigenvalue top - |eigenvalue i|

namespace JentzschSpectralSurface

variable {Index : Type u} (S : JentzschSpectralSurface Index)

theorem top_is_unique {i : Index} (h : S.eigenvalue i = S.eigenvalue S.top) :
    i = S.top :=
  S.top_simple i h

theorem separation_positive {i : Index} (hi : i ≠ S.top) :
    0 < S.eigenvalue S.top - |S.eigenvalue i| := by
  exact sub_pos.mpr (S.strict_separation i hi)

theorem transported_gap_positive : 0 < S.spectralGap :=
  S.spectralGap_pos

end JentzschSpectralSurface

/-- Type-erased packages for the standard route components. -/
structure StandardClusteringPackage where
  Point : Type
  surface : ExponentialClusteringSurface Point

structure StandardJentzschPackage where
  Index : Type
  surface : JentzschSpectralSurface Index

/-- W5/W6 sources selected for the orthodox route; templates are impossible here. -/
structure StandardAnalyticSources where
  w5_source : Tier2HardenedBridge.W5ProofSource
  w5_hardened : w5_source.hardened
  w6_source : Tier2HardenedBridge.W6ProofSource
  w6_hardened : w6_source.hardened

namespace StandardAnalyticSources

theorem w5_not_spanTemplate (S : StandardAnalyticSources) :
    S.w5_source ≠ .spanTemplate := by
  rcases S with ⟨w5_source, w5_hardened, w6_source, w6_hardened⟩
  intro h
  cases h
  exact w5_hardened

theorem w5_not_scalarTemplate (S : StandardAnalyticSources) :
    S.w5_source ≠ .scalarTemplate := by
  rcases S with ⟨w5_source, w5_hardened, w6_source, w6_hardened⟩
  intro h
  cases h
  exact w5_hardened

theorem w6_not_zeroTemplate (S : StandardAnalyticSources) :
    S.w6_source ≠ .zeroTemplate := by
  rcases S with ⟨w5_source, w5_hardened, w6_source, w6_hardened⟩
  intro h
  cases h
  exact w6_hardened

end StandardAnalyticSources

/--
The standard-route endpoint package: no vortex geometry is needed here.  The
remaining hard fields are exactly the transport links from standard external
mathematics to the endpoint's Hamiltonian/QFT objects.
-/
structure StandardClayRouteInputs (G : Type) [CompactSimpleGaugeGroup G] where
  hardened : Tier2HardenedBridge.HardenedEndpointInputs G
  os_route : OSWightmanRoute
  clustering_route : StandardClusteringPackage
  jentzsch_route : StandardJentzschPackage
  analytic_sources : StandardAnalyticSources
  jentzsch_gap_matches_endpoint :
    jentzsch_route.surface.spectralGap =
      hardened.base.lift.uniform_spectral_bound.inherited_gap
  clustering_rate_matches_endpoint :
    clustering_route.surface.massRate =
      hardened.base.lift.uniform_spectral_bound.inherited_gap

namespace StandardClayRouteInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/-- The OS route has actual Wightman data once the explicit standard assumptions are supplied. -/
theorem existsWightmanData (I : StandardClayRouteInputs G) :
    ∃ Wfn : I.os_route.WightmanFamily,
      ∃ OS : I.os_route.OSPackage,
        I.os_route.osSchwinger OS = I.os_route.schwingerData ∧
          I.os_route.WickRotationPair OS Wfn :=
  I.os_route.existsWightmanData

/-- Jentzsch positivity transports to the endpoint gap through the explicit equality field. -/
theorem endpoint_gap_positive_from_jentzsch (I : StandardClayRouteInputs G) :
    0 < I.hardened.base.lift.uniform_spectral_bound.inherited_gap := by
  rw [← I.jentzsch_gap_matches_endpoint]
  exact I.jentzsch_route.surface.transported_gap_positive

/-- Clustering-rate positivity transports to the endpoint gap through the explicit equality field. -/
theorem endpoint_gap_positive_from_clustering (I : StandardClayRouteInputs G) :
    0 < I.hardened.base.lift.uniform_spectral_bound.inherited_gap := by
  rw [← I.clustering_rate_matches_endpoint]
  exact I.clustering_route.surface.massRate_pos

/-- The standard route inherits the hardened endpoint's extended Wightman obligations. -/
theorem extendedWightmanObligations (I : StandardClayRouteInputs G) :
    I.hardened.base.lift.wightman_limit.extendedObligations :=
  I.hardened.extendedWightmanObligations

/-- The standard route proves the compact-gauge-group core endpoint once all transport fields are supplied. -/
theorem proves_core_endpoint (I : StandardClayRouteInputs G) :
    CoreYangMillsExistenceAndMassGap G :=
  I.hardened.proves_core_endpoint

/-- The standard route proves the simple-gauge-group Millennium endpoint once all transport fields are supplied. -/
theorem proves_target (I : StandardClayRouteInputs G) :
    YangMillsExistenceAndMassGap G :=
  I.hardened.proves_target

end StandardClayRouteInputs

end ClayStandardRoute
