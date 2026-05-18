import ClayStandardRouteBridge
import MassGapB4DVortexBridge
import ProjectedGapCertificates

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace VortexTheoryConnector

/-!
# Vortex Theory Connector

This module connects the current 4D kappa-vortex bridge to proof-shaped material
found in sibling Lean workspaces.  The reusable sibling proof fuel is the
finite 729-state active/stillness split, especially the `707` boundary and the
already-checked projected-gap certificate.

The physics language is recorded as explicit data:

* if a spinning flavor reaches a real-time field with nonzero coupling, an
  effect must be witnessed;
* state `707` is the first contiguous active-sector marker;
* state `11` is a photonic/stillness marker and is zero on the active projected
  subspace unless a separate symmetry-breaking bridge moves it out of stillness.

Nothing here claims that dark matter, photon dissolution, or vortex flattening
is already proved.  Those remain named connector obligations.
-/

/-- Audit status for sibling connector material. -/
inductive ConnectorSourceStatus where
  | importedCurrentAnalog
  | siblingPatternOnly
  | namedObligation
  | quarantined
deriving DecidableEq, Repr

/-- Source note for material discovered in sibling projects. -/
structure ConnectorSourceEntry where
  sourceProject : String
  sourceFile : String
  leanSurface : String
  status : ConnectorSourceStatus
  role : String
  caveat : String
deriving Repr

/-- Prior probe source for the finite projected gap and kappa boundary. -/
def probeProjectedGapEntry : ConnectorSourceEntry where
  sourceProject := "torchlean4physics_probe"
  sourceFile := "src/ProjectedGapCertificates.lean"
  leanSurface := "FiniteProjectedGapCertificate / ProjectedQuadraticBoundary_proven"
  status := .importedCurrentAnalog
  role := "finite 729-state active-sector gap connector"
  caveat := "Used through the current project's `ProjectedGapCertificates`, not by importing the sibling project."

/-- Prior probe source for the 22 active / 707 stillness arithmetic split. -/
def probeProjectionWitnessEntry : ConnectorSourceEntry where
  sourceProject := "torchlean4physics_probe"
  sourceFile := "src/ProjectionWitnessCertificates.lean"
  leanSurface := "vacuumExcludedStillnessCount_eq_707 / vacuumExcludedActivationRate_num_den"
  status := .importedCurrentAnalog
  role := "active/stillness arithmetic for the 729 flavor space"
  caveat := "The finite arithmetic is useful; it is not by itself a continuum or Clay mass-gap proof."

/-- Prior probe addon source for particle-class census constants. -/
def probeForensicsEntry : ConnectorSourceEntry where
  sourceProject := "torchlean4physics_probe"
  sourceFile := "addons/TPHForensicsConstants.lean"
  leanSurface := "ParticleClass.photon / coreGaugeAndMatterCensusNonzero"
  status := .siblingPatternOnly
  role := "candidate source for photonic/subatomic marker labels"
  caveat := "Not imported into this project yet; use only after a declaration-level audit."

/-- The local unsafe kappa-weave axiom stays quarantined for this connector too. -/
def kappaWeaveConnectorQuarantineEntry : ConnectorSourceEntry where
  sourceProject := "torchlean4physics_REPO_PREP"
  sourceFile := "src/KappaWeaveTopology.lean"
  leanSurface := "ungated_simultaneous_application_blowup"
  status := .quarantined
  role := "nonstandard intuition, not theorem fuel"
  caveat := "The axiom `Set.Infinite paths → False` is stronger than the intended finite-gating statement."

/-- The connector source list discovered for this pass. -/
def connectorSourceEntries : List ConnectorSourceEntry :=
  [ probeProjectedGapEntry,
    probeProjectionWitnessEntry,
    probeForensicsEntry,
    kappaWeaveConnectorQuarantineEntry ]

/-- State 707: the first contiguous active-sector marker in the finite model. -/
def higgsLike707 : MassGapB4DVortex.Flavor729 :=
  ⟨707, by norm_num⟩

/-- State 11: a named photonic/mirror stillness marker. -/
def photonicMirror11 : MassGapB4DVortex.Flavor729 :=
  ⟨11, by norm_num⟩

@[simp] theorem higgsLike707_val : higgsLike707.val = 707 := rfl

@[simp] theorem photonicMirror11_val : photonicMirror11.val = 11 := rfl

theorem higgsLike707_is_active_boundary : 707 ≤ higgsLike707.val := by
  norm_num [higgsLike707]

theorem higgsLike707_not_stillness : ¬ higgsLike707.val < 707 := by
  norm_num [higgsLike707]

theorem photonicMirror11_is_stillness : photonicMirror11.val < 707 := by
  norm_num [photonicMirror11]

/-- In the projected active subspace, the photonic mirror state is embargoed to zero. -/
theorem activeSubspace_photonicMirror11_zero (ψ : activePhysicalSubspace) :
    (ψ : EuclideanSpace ℝ (Fin 729)).ofLp photonicMirror11 = 0 :=
  ψ.property photonicMirror11 photonicMirror11_is_stillness

/-- State 707 is outside the stillness-zero restriction. This does not assert nonzero amplitude. -/
theorem activeSubspace_higgsLike707_not_forced_zero_by_stillness :
    ¬ higgsLike707.val < 707 :=
  higgsLike707_not_stillness

/-- Field targets used by the real-time connector layer. -/
inductive FieldTarget where
  | subatomic
  | gauge
  | photonic
  | higgsLike
  | gravitational
  | spacetime
deriving DecidableEq, Repr

/-- Symmetry-breaking status for a marker crossing the boundary. -/
inductive SymmetryBreakingStatus where
  | intact
  | broken
deriving DecidableEq, Repr

/--
Real-time field law: reaching a target field is not enough by itself; Lean also
requires nonzero coupling and nonzero spin before an effect is witnessed.
-/
structure RealTimeFieldEffectLaw where
  reaches : ℝ → MassGapB4DVortex.Flavor729 → FieldTarget → Prop
  coupling : MassGapB4DVortex.Flavor729 → FieldTarget → ℝ
  spin : MassGapB4DVortex.Flavor729 → ℝ
  effect : ℝ → MassGapB4DVortex.Flavor729 → FieldTarget → Prop
  effect_of_reach : ∀ t f target,
    reaches t f target → coupling f target ≠ 0 → spin f ≠ 0 → effect t f target

namespace RealTimeFieldEffectLaw

theorem produces_effect (L : RealTimeFieldEffectLaw)
    {t : ℝ} {f : MassGapB4DVortex.Flavor729} {target : FieldTarget}
    (hReach : L.reaches t f target)
    (hCoupling : L.coupling f target ≠ 0)
    (hSpin : L.spin f ≠ 0) :
    L.effect t f target :=
  L.effect_of_reach t f target hReach hCoupling hSpin

end RealTimeFieldEffectLaw

/--
Boundary-crossing law for subatomic markers: crossing is blocked unless a
symmetry-breaking condition is explicitly supplied.
-/
structure BoundaryEmbargoLaw where
  crossesBoundary : MassGapB4DVortex.Flavor729 → Prop
  symmetryStatus : MassGapB4DVortex.Flavor729 → SymmetryBreakingStatus
  no_cross_without_breaking : ∀ f,
    symmetryStatus f = .intact → ¬ crossesBoundary f

namespace BoundaryEmbargoLaw

theorem photonicMirror11_blocked_if_intact (B : BoundaryEmbargoLaw)
    (hIntact : B.symmetryStatus photonicMirror11 = .intact) :
    ¬ B.crossesBoundary photonicMirror11 :=
  B.no_cross_without_breaking photonicMirror11 hIntact

end BoundaryEmbargoLaw

/-- A concrete real-time event extracted from a field reach plus nonzero spin/coupling. -/
structure RealTimeEffectEvent where
  law : RealTimeFieldEffectLaw
  time : ℝ
  flavor : MassGapB4DVortex.Flavor729
  target : FieldTarget
  reaches_target : law.reaches time flavor target
  coupling_ne_zero : law.coupling flavor target ≠ 0
  spin_ne_zero : law.spin flavor ≠ 0

namespace RealTimeEffectEvent

theorem effect_witnessed (E : RealTimeEffectEvent) :
    E.law.effect E.time E.flavor E.target :=
  E.law.produces_effect E.reaches_target E.coupling_ne_zero E.spin_ne_zero

end RealTimeEffectEvent

/-- Full connector between the 4D vortex package and a real-time field effect. -/
structure VortexRealTimeConnector where
  vortexPackage : MassGapB4DVortex.Vortex4DPackage
  event : RealTimeEffectEvent
  event_flavor_inside_shell :
    MassGapB4DVortex.insideNaturalSphere vortexPackage.vortex.osShell.radius
      (vortexPackage.vortex.phase event.flavor)
  embargo : BoundaryEmbargoLaw

namespace VortexRealTimeConnector

theorem effect_witnessed (C : VortexRealTimeConnector) :
    C.event.law.effect C.event.time C.event.flavor C.event.target :=
  C.event.effect_witnessed

theorem event_flavor_shell_contained (C : VortexRealTimeConnector) :
    MassGapB4DVortex.insideNaturalSphere C.vortexPackage.vortex.osShell.radius
      (C.vortexPackage.vortex.phase C.event.flavor) :=
  C.event_flavor_inside_shell

end VortexRealTimeConnector

/--
Connector to the orthodox Clay route: the standard endpoint remains inherited,
while the real-time effect is a separate witnessed event.
-/
structure StandardRouteWithVortexConnector
    (G : Type) [CompactSimpleGaugeGroup G] where
  standard : ClayStandardRoute.StandardClayRouteInputs G
  realtime : VortexRealTimeConnector
  reverse_gap_matches_standard_gap :
    realtime.vortexPackage.reverse457.reverseGap =
      standard.hardened.base.lift.uniform_spectral_bound.inherited_gap

namespace StandardRouteWithVortexConnector

variable {G : Type} [CompactSimpleGaugeGroup G]

/-- The connector preserves the standard Clay endpoint route. -/
theorem proves_target (C : StandardRouteWithVortexConnector G) :
    YangMillsExistenceAndMassGap G :=
  C.standard.proves_target

/-- The connector also carries a separate real-time field-effect witness. -/
theorem real_time_effect_witnessed (C : StandardRouteWithVortexConnector G) :
    C.realtime.event.law.effect C.realtime.event.time C.realtime.event.flavor
      C.realtime.event.target :=
  C.realtime.effect_witnessed

theorem endpoint_gap_eq_vortex_reverse_gap (C : StandardRouteWithVortexConnector G) :
    C.standard.hardened.base.lift.uniform_spectral_bound.inherited_gap =
      C.realtime.vortexPackage.reverse457.reverseGap :=
  C.reverse_gap_matches_standard_gap.symm

end StandardRouteWithVortexConnector

end VortexTheoryConnector
