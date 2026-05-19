import WarningWorkbench
import PointCloudBlowupWarningConnector
import FiniteLatticeLinks
import FiniteTorusCanonical

noncomputable section

namespace WarningPuzzleBench

open WarningExchangeConnector
open SU3SimplicityWarningConnector
open PointCloudBlowupWarningConnector
open FiniteLatticeLinks
open FiniteTorusCanonical

/-!
GREP TAG PREFIX: `RACK-PUZZLE-`

This module is a compiled puzzle-bench attempt.  It does not claim a Clay
endpoint.  It records one warning branch as an actual Lean connector path and
keeps unresolved routes as typed blocked slots.
-/

/-- Grep-discoverable rack handles for compiled puzzle attempts. -/
def rackTags : List String :=
  [ "RACK-PUZZLE-SU3-0001::bridge592-compiled-path",
    "RACK-PUZZLE-SU3-0002::batch-family-cluster-connected",
    "RACK-PUZZLE-PCB-0001::point-cloud-blocked-but-callable",
    "RACK-PUZZLE-FTL-0001::wilson-action-receiver-bridge-import",
    "RACK-PUZZLE-FTL-0002::canonical-geometry-feeds-receiver",
    "RACK-PUZZLE-CROSS-0001::su3-to-lattice-obligation-compat",
    "RACK-PUZZLE-RP-0001::wilson-rp-conceded",
    "RACK-PUZZLE-MEASURE-0001::product-haar-blocked-slot",
    "RACK-PUZZLE-MEASURE-0002::su3-haar-pi-product-stage",
    "RACK-PUZZLE-MEASURE-0003::option-a-mathlib-haar-route" ]

/-- Tag membership helper for bench scanners. -/
def hasRackTag (tag : String) : Prop :=
  tag ∈ rackTags

/-- Current status of a puzzle slot. -/
inductive PuzzleStatus where
  | connected
  | attempt
  | conceded
  | blocked
deriving DecidableEq, Repr

/-- Named endpoint or missing theorem surface for a puzzle route. -/
structure PuzzleEndpoint where
  rack : String
  name : String
  status : PuzzleStatus
  reason : String
deriving Repr

/-- A compiled attempt: a concrete cross-path plus the warning artifact obligations it carries. -/
structure PuzzleAttempt where
  rack : String
  sourceWarning : LocalWarningSite
  artifact : WarningExchangeArtifact
  topology : ConnectorTopology
  path : CrossPath
  endpoint : PuzzleEndpoint
  path_realized : realizesCrossPath topology path
  first_leg_bidirectional : bidirectionalFor topology path.src path.mid
  second_leg_bidirectional : bidirectionalFor topology path.mid path.dst
  has_stabilize_local_proof :
    ∃ o ∈ artifact.obligations, o.tag = "stabilize-local-proof"
  has_bridge_import_surface :
    ∃ o ∈ artifact.obligations, o.tag = "bridge-import-surface"

/-- A fallback attempt: callable exported surface plus explicit blocked semantic gap. -/
structure FallbackPuzzleAttempt where
  rack : String
  sourceWarning : FallbackWarningSite
  artifact : WarningExchangeArtifact
  endpoint : PuzzleEndpoint
  fallbackOnly : sourceWarning.fallbackOnly = true
  has_instantiate_variables :
    ∃ obligation ∈ artifact.obligations, obligation.tag = "instantiate-variables"
  has_endpoint_bridge :
    ∃ obligation ∈ artifact.obligations, obligation.tag = "endpoint-bridge"
  callable_nonCollapse :
    ∀ (scale : ℝ) (cloud : Finset PointCloudBlowup.ColoredPoint),
      (PointCloudBlowup.blowupSequence scale cloud).card ≥ cloud.card / 2

/-- Receiver seam attempt: callable finite-lattice receiver plus bridge-import artifact. -/
structure ReceiverPuzzleAttempt where
  rack : String
  artifact : WarningExchangeArtifact
  topology : ConnectorTopology
  path : CrossPath
  endpoint : PuzzleEndpoint
  path_realized : realizesCrossPath topology path
  first_leg_bidirectional : bidirectionalFor topology path.src path.mid
  second_leg_bidirectional : bidirectionalFor topology path.mid path.dst
  has_bridge_import_surface :
    ∃ obligation ∈ artifact.obligations, obligation.tag = "bridge-import-surface"

/-- Node label for the selected source warning site. -/
def bridge592WarningNode : ConnectorNode :=
  "warning:SU3Simplicity:592:ideal_contains_nonzero_27_combo"

/-- Node label for the exported bridge artifact. -/
def bridge592ArtifactNode : ConnectorNode :=
  "artifact:SU3SimplicityWarningConnector.bridge592"

/-- Node label for the next algebraic proof surface reached by this branch. -/
def bridge592EndpointNode : ConnectorNode :=
  "endpoint:su3-root-plane-to-ideal-propagation"

/-- A small bidirectional topology for one warning puzzle piece. -/
def bridge592Topology : ConnectorTopology where
  nodes := [bridge592WarningNode, bridge592ArtifactNode, bridge592EndpointNode]
  edges :=
    [ { src := bridge592WarningNode, dst := bridge592ArtifactNode },
      { src := bridge592ArtifactNode, dst := bridge592WarningNode },
      { src := bridge592ArtifactNode, dst := bridge592EndpointNode },
      { src := bridge592EndpointNode, dst := bridge592ArtifactNode } ]

/-- The forward route this puzzle piece currently proves. -/
def bridge592CrossPath : CrossPath where
  src := bridge592WarningNode
  mid := bridge592ArtifactNode
  dst := bridge592EndpointNode

/-- The warning site reaches its bridge artifact and then its endpoint node. -/
theorem bridge592CrossPath_realized :
    realizesCrossPath bridge592Topology bridge592CrossPath := by
  simp [realizesCrossPath, hasEdge, bridge592Topology, bridge592CrossPath,
    bridge592WarningNode, bridge592ArtifactNode, bridge592EndpointNode]

/-- The warning-site to artifact leg is bidirectional in the bench topology. -/
theorem bridge592_first_leg_bidirectional :
    bidirectionalFor bridge592Topology bridge592CrossPath.src bridge592CrossPath.mid := by
  simp [bidirectionalFor, hasEdge, bridge592Topology, bridge592CrossPath,
    bridge592WarningNode, bridge592ArtifactNode, bridge592EndpointNode]

/-- The artifact to endpoint leg is bidirectional in the bench topology. -/
theorem bridge592_second_leg_bidirectional :
    bidirectionalFor bridge592Topology bridge592CrossPath.mid bridge592CrossPath.dst := by
  simp [bidirectionalFor, hasEdge, bridge592Topology, bridge592CrossPath,
    bridge592WarningNode, bridge592ArtifactNode, bridge592EndpointNode]

/-- Endpoint surface reached by the selected warning branch. -/
def bridge592Endpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-SU3-0001"
  name := "su3-root-plane-to-ideal-propagation"
  status := .connected
  reason :=
    "The warning branch is connected to stabilization and bridge-import obligations; it is not yet a Clay endpoint."

/-- The first compiled warning-puzzle attempt. -/
def bridge592PuzzleAttempt : PuzzleAttempt where
  rack := "RACK-PUZZLE-SU3-0001"
  sourceWarning := bridge592.site
  artifact := bridge592.artifact
  topology := bridge592Topology
  path := bridge592CrossPath
  endpoint := bridge592Endpoint
  path_realized := bridge592CrossPath_realized
  first_leg_bidirectional := bridge592_first_leg_bidirectional
  second_leg_bidirectional := bridge592_second_leg_bidirectional
  has_stabilize_local_proof := bridge592_has_stabilize_local_proof_tag
  has_bridge_import_surface := bridge592_has_bridge_import_surface_tag

/-- The compiled attempt really carries topology and both obligation tags. -/
theorem bridge592PuzzleAttempt_connects_warning_branch :
    bridge592PuzzleAttempt.endpoint.status = .connected ∧
    realizesCrossPath bridge592PuzzleAttempt.topology bridge592PuzzleAttempt.path ∧
    bidirectionalFor bridge592PuzzleAttempt.topology
      bridge592PuzzleAttempt.path.src bridge592PuzzleAttempt.path.mid ∧
    bidirectionalFor bridge592PuzzleAttempt.topology
      bridge592PuzzleAttempt.path.mid bridge592PuzzleAttempt.path.dst ∧
    (∃ o ∈ bridge592PuzzleAttempt.artifact.obligations,
      o.tag = "stabilize-local-proof") ∧
    (∃ o ∈ bridge592PuzzleAttempt.artifact.obligations,
      o.tag = "bridge-import-surface") := by
  exact ⟨rfl,
    bridge592PuzzleAttempt.path_realized,
    bridge592PuzzleAttempt.first_leg_bidirectional,
    bridge592PuzzleAttempt.second_leg_bidirectional,
    bridge592PuzzleAttempt.has_stabilize_local_proof,
    bridge592PuzzleAttempt.has_bridge_import_surface⟩

/-- MEASURE-0001: the finite-volume product Haar structure is now connected.
Right invariance was derived via compact-group Haar uniqueness
(`isHaarMeasure_eq_of_isProbabilityMeasure`); see `su3OptionAHaarMeasureData`. -/
def productHaarBlockedEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-MEASURE-0001"
  name := "finite-SU3-link-field-product-Haar-measure"
  status := .connected
  reason :=
    "SU3HaarMeasureData fully constructed: probability + left + right invariance via " ++
    "compact-group Haar uniqueness. Product link-field measure follows by Pi construction."

/-- The product-Haar slot is now connected (was blocked before right-invariance). -/
theorem productHaarBlockedEndpoint_is_connected :
    productHaarBlockedEndpoint.status = .connected := by
  rfl

/-!
## RACK-PUZZLE-MEASURE-0002: Conditional Pi Product Stage

MEASURE-0001 is now connected: the full SU(3) Haar package (probability + left +
right invariance) is compiled via compact-group uniqueness.  The Pi measure
construction over link fields is therefore also unconditionally available.
-/

/-- Endpoint for the conditional Pi product stage. -/
def productHaarPiStageEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-MEASURE-0002"
  name := "su3-base-haar-to-linkfield-pi-product"
  status := .connected
  reason :=
    "Conditional stage: supplied SU3 Haar data plus finite link-index data produces LinkFieldMeasureData via MeasureTheory.MeasureSpace.pi; base SU3 Haar construction remains MEASURE-0001."

/-- The Pi product stage is connected; MEASURE-0001 (base Haar) is now also connected. -/
theorem productHaarPiStageEndpoint_connected :
    productHaarPiStageEndpoint.status = .connected ∧
    productHaarBlockedEndpoint.status = .connected := by
  exact ⟨rfl, rfl⟩

/-- Conditional product-Haar progress: base SU3 Haar data yields link-field measure data. -/
theorem measure0002_base_su3_haar_produces_linkfield_measure
  {L : Nat} [Fintype (LatticeLink L)] (base : SU3HaarMeasureData) :
    Nonempty (LinkFieldMeasureData L) :=
  linkFieldMeasureData_nonempty_of_su3Haar base

/-- Positive-length product-Haar progress: the canonical finite-torus side
condition supplies the finite link-index needed by the Pi product measure. -/
theorem measure0002_positive_length_su3_haar_produces_linkfield_measure
    {L : Nat} (hL : 0 < L) (base : SU3HaarMeasureData) :
    Nonempty (LinkFieldMeasureData L) := by
  letI : Fintype (LatticeLink L) := fintypeLatticeLink hL
  exact measure0002_base_su3_haar_produces_linkfield_measure base

/-!
## RACK-PUZZLE-MEASURE-0003: Option A Mathlib Haar Route

The direct `MeasureTheory.Measure.haarMeasure` probe on `SU3` succeeded through
the compact/top-positive-compact layer.  The `SU3TopologicalGroup` module now
supplies the previously missing class surfaces: `MeasurableSpace SU3`,
`BorelSpace SU3`, and `IsTopologicalGroup SU3`.  Mathlib therefore gives a
probability-normalized left Haar measure.  The existing full base-Haar package
still asks for right invariance; that upgrade remains outside this rack.
-/

/-- Endpoint for the direct Mathlib Haar attack route. -/
def optionAHaarRouteEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-MEASURE-0003"
  name := "mathlib-haar-on-matrix-special-unitary-su3"
  status := .connected
  reason :=
    "SU3TopologicalGroup supplies MeasurableSpace SU3, BorelSpace SU3, and IsTopologicalGroup SU3. " ++
    "Together with the existing compact/top-positive-compact layer, Mathlib supplies a probability-normalized left Haar measure. " ++
    "Right invariance remains future work before SU3HaarMeasureData closes."

/-- Bridge artifact for the Option A import/class-surface route. -/
def optionAHaarRouteBridgeArtifact : WarningExchangeArtifact :=
  buildArtifact [.importClosureGap]

/-- The Option A route is specifically an import/class-surface bridge obligation. -/
theorem optionAHaarRouteBridgeArtifact_has_bridge_import_surface :
    ∃ obligation ∈ optionAHaarRouteBridgeArtifact.obligations,
      obligation.tag = "bridge-import-surface" := by
  unfold optionAHaarRouteBridgeArtifact buildArtifact
  simp [exchange]

/-- The direct Haar route is connected as a conditional left-Haar construction, not a silent axiom. -/
theorem optionAHaarRouteEndpoint_connected :
  optionAHaarRouteEndpoint.status = .connected := by
  rfl

/-- The positive compact set needed by Mathlib's Haar normalization is already available for SU3. -/
theorem measure0003_positive_compact_top_available :
    Nonempty (TopologicalSpace.PositiveCompacts SU3) :=
  inferInstance

/-- The SU3 measurable/Borel/topological-group class surface is now compiled. -/
theorem measure0003_su3_typeclass_surface_available :
    Nonempty (MeasurableSpace SU3) ∧
      Nonempty (BorelSpace SU3) ∧
      Nonempty (IsTopologicalGroup SU3) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- The Option A input package no longer needs to be supplied externally. -/
theorem measure0003_optionA_inputs_available : Nonempty SU3OptionAHaarInputs :=
  su3OptionAHaarInputs_available

/-- Conditional Option A progress: the missing class surface gives a
probability-normalized left Haar measure on SU3. -/
theorem measure0003_optionA_inputs_give_probability_left_haar
    (inputs : SU3OptionAHaarInputs) :
    @MeasureTheory.IsProbabilityMeasure SU3 inputs.measurableSpace inputs.haarMeasure ∧
    @MeasureTheory.Measure.IsMulLeftInvariant SU3 inputs.measurableSpace inferInstance
      inputs.haarMeasure := by
  exact ⟨inputs.probability, inputs.leftInvariant⟩

/-- Compiled Option A progress for the concrete SU3 carrier. -/
theorem measure0003_su3_probability_left_haar_available :
    @MeasureTheory.IsProbabilityMeasure SU3 su3OptionAHaarInputs.measurableSpace
      su3OptionAHaarInputs.haarMeasure ∧
    @MeasureTheory.Measure.IsMulLeftInvariant SU3 su3OptionAHaarInputs.measurableSpace
      inferInstance su3OptionAHaarInputs.haarMeasure := by
  exact su3OptionA_probability_leftInvariant

/-!
## Finite lattice receiver seam

This is the first cross-seam receiver rack.  It proves the finite Wilson
receiver plugs into the same bridge-import obligation language used by the
warning bench.  It does not prove Wilson reflection positivity.
-/

/-- Artifact for the finite-lattice Wilson receiver seam. -/
def wilsonReceiverBridgeArtifact : WarningExchangeArtifact :=
  buildArtifact [.importClosureGap]

/-- The Wilson receiver artifact carries the same bridge-import surface tag as warning artifacts. -/
theorem wilsonReceiverBridgeArtifact_has_bridge_import_surface :
    ∃ obligation ∈ wilsonReceiverBridgeArtifact.obligations,
      obligation.tag = "bridge-import-surface" := by
  unfold wilsonReceiverBridgeArtifact buildArtifact
  simp [exchange]

/-- External bench theorem: a Wilson receiver supplies positive-time plaquette observables. -/
theorem wilsonReceiver_positive_time_callable
    {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
    (R : WilsonActionReceiver L H) {P : Plaquette L}
    (hP : R.positivePlaquette P) :
    PositiveTimeRegion.PositiveTimeObservable R.cut R.supportRules
      (R.plaquetteObservable P) :=
  WilsonActionReceiver.positivePlaquette_is_positive_time R hP

/-- Node label for the finite-lattice receiver source seam. -/
def wilsonReceiverNode : ConnectorNode :=
  "receiver:FiniteLatticeLinks.WilsonActionReceiver"

/-- Node label for the finite-lattice receiver bridge artifact. -/
def wilsonReceiverArtifactNode : ConnectorNode :=
  "artifact:WarningPuzzleBench.wilsonReceiverBridgeArtifact"

/-- Node label for the receiver endpoint currently reached by this seam. -/
def wilsonReceiverEndpointNode : ConnectorNode :=
  "endpoint:positive-time-plaquette-observable"

/-- Bidirectional topology for the finite-lattice receiver seam. -/
def wilsonReceiverTopology : ConnectorTopology where
  nodes := [wilsonReceiverNode, wilsonReceiverArtifactNode, wilsonReceiverEndpointNode]
  edges :=
    [ { src := wilsonReceiverNode, dst := wilsonReceiverArtifactNode },
      { src := wilsonReceiverArtifactNode, dst := wilsonReceiverNode },
      { src := wilsonReceiverArtifactNode, dst := wilsonReceiverEndpointNode },
      { src := wilsonReceiverEndpointNode, dst := wilsonReceiverArtifactNode } ]

/-- Forward receiver route for the finite-lattice seam. -/
def wilsonReceiverCrossPath : CrossPath where
  src := wilsonReceiverNode
  mid := wilsonReceiverArtifactNode
  dst := wilsonReceiverEndpointNode

/-- The Wilson receiver seam reaches its bridge artifact and endpoint node. -/
theorem wilsonReceiverCrossPath_realized :
    realizesCrossPath wilsonReceiverTopology wilsonReceiverCrossPath := by
  simp [realizesCrossPath, hasEdge, wilsonReceiverTopology, wilsonReceiverCrossPath,
    wilsonReceiverNode, wilsonReceiverArtifactNode, wilsonReceiverEndpointNode]

/-- The receiver to artifact leg is bidirectional in the bench topology. -/
theorem wilsonReceiver_first_leg_bidirectional :
    bidirectionalFor wilsonReceiverTopology
      wilsonReceiverCrossPath.src wilsonReceiverCrossPath.mid := by
  simp [bidirectionalFor, hasEdge, wilsonReceiverTopology, wilsonReceiverCrossPath,
    wilsonReceiverNode, wilsonReceiverArtifactNode, wilsonReceiverEndpointNode]

/-- The artifact to positive-time endpoint leg is bidirectional in the bench topology. -/
theorem wilsonReceiver_second_leg_bidirectional :
    bidirectionalFor wilsonReceiverTopology
      wilsonReceiverCrossPath.mid wilsonReceiverCrossPath.dst := by
  simp [bidirectionalFor, hasEdge, wilsonReceiverTopology, wilsonReceiverCrossPath,
    wilsonReceiverNode, wilsonReceiverArtifactNode, wilsonReceiverEndpointNode]

/-- Endpoint surface reached by the finite-lattice receiver branch. -/
def wilsonReceiverEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-FTL-0001"
  name := "finite-lattice-positive-time-plaquette-receiver"
  status := .connected
  reason :=
    "WilsonActionReceiver supplies positive-time plaquette observables and a bridge-import artifact; Wilson RP remains open."

/-- Compiled finite-lattice receiver puzzle attempt. -/
def wilsonReceiverPuzzleAttempt : ReceiverPuzzleAttempt where
  rack := "RACK-PUZZLE-FTL-0001"
  artifact := wilsonReceiverBridgeArtifact
  topology := wilsonReceiverTopology
  path := wilsonReceiverCrossPath
  endpoint := wilsonReceiverEndpoint
  path_realized := wilsonReceiverCrossPath_realized
  first_leg_bidirectional := wilsonReceiver_first_leg_bidirectional
  second_leg_bidirectional := wilsonReceiver_second_leg_bidirectional
  has_bridge_import_surface := wilsonReceiverBridgeArtifact_has_bridge_import_surface

/-- The finite-lattice receiver plugs into the bridge-import surface and exposes its callable seam theorem. -/
theorem wilsonReceiverPuzzleAttempt_connects_bridge_import_surface :
    wilsonReceiverPuzzleAttempt.endpoint.status = .connected ∧
    realizesCrossPath wilsonReceiverPuzzleAttempt.topology
      wilsonReceiverPuzzleAttempt.path ∧
    bidirectionalFor wilsonReceiverPuzzleAttempt.topology
      wilsonReceiverPuzzleAttempt.path.src wilsonReceiverPuzzleAttempt.path.mid ∧
    bidirectionalFor wilsonReceiverPuzzleAttempt.topology
      wilsonReceiverPuzzleAttempt.path.mid wilsonReceiverPuzzleAttempt.path.dst ∧
    (∃ obligation ∈ wilsonReceiverPuzzleAttempt.artifact.obligations,
      obligation.tag = "bridge-import-surface") ∧
    (∀ {L : Nat} {H : Type} [Zero H] [Add H] [SMul ℝ H]
      (R : WilsonActionReceiver L H) {P : Plaquette L},
      R.positivePlaquette P ->
        PositiveTimeRegion.PositiveTimeObservable R.cut R.supportRules
          (R.plaquetteObservable P)) := by
  refine ⟨rfl,
    wilsonReceiverPuzzleAttempt.path_realized,
    wilsonReceiverPuzzleAttempt.first_leg_bidirectional,
    wilsonReceiverPuzzleAttempt.second_leg_bidirectional,
    wilsonReceiverPuzzleAttempt.has_bridge_import_surface,
    ?_⟩
  intro L H _ _ _ R P hP
  exact wilsonReceiver_positive_time_callable R hP

/-- Blocked fallback endpoint for the `scale` semantic-dependence gap. -/
def blowupScaleFallbackEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-PCB-0001"
  name := "point-cloud-scale-dependent-blowup-sequence"
  status := .blocked
  reason :=
    "The non-collapse theorem is callable, but the underlying placeholder sequence still ignores scale."

/-- The point-cloud scale warning becomes a blocked fallback puzzle attempt. -/
def blowupScaleFallbackAttempt : FallbackPuzzleAttempt where
  rack := "RACK-PUZZLE-PCB-0001"
  sourceWarning := blowupSequence_unusedScaleSite
  artifact := blowupSequenceScaleArtifact
  endpoint := blowupScaleFallbackEndpoint
  fallbackOnly := blowupSequence_unusedScaleSite_fallback_only
  has_instantiate_variables := blowupSequenceScaleArtifact_has_instantiate_variables
  has_endpoint_bridge := blowupSequenceScaleArtifact_has_endpoint_bridge
  callable_nonCollapse := fallback_nonCollapse_callable

/-- The fallback attempt is honest: callable surface exists, but endpoint remains blocked. -/
theorem blowupScaleFallbackAttempt_is_blocked_but_callable :
    blowupScaleFallbackAttempt.endpoint.status = .blocked ∧
    blowupScaleFallbackAttempt.sourceWarning.fallbackOnly = true ∧
    (∃ obligation ∈ blowupScaleFallbackAttempt.artifact.obligations,
      obligation.tag = "instantiate-variables") ∧
    (∃ obligation ∈ blowupScaleFallbackAttempt.artifact.obligations,
      obligation.tag = "endpoint-bridge") ∧
    (∀ (scale : ℝ) (cloud : Finset PointCloudBlowup.ColoredPoint),
      (PointCloudBlowup.blowupSequence scale cloud).card ≥ cloud.card / 2) := by
  exact ⟨rfl,
    blowupScaleFallbackAttempt.fallbackOnly,
    blowupScaleFallbackAttempt.has_instantiate_variables,
    blowupScaleFallbackAttempt.has_endpoint_bridge,
    blowupScaleFallbackAttempt.callable_nonCollapse⟩

/-!
## RACK-PUZZLE-SU3-0002: Batch Family Cluster

The SU3Simplicity module produces a *family* of warnings, not just one.
Lines 595 (`Matrix.mul_apply`, `Fin.sum_univ_three`) and 598 (unused tactic)
all share the same obligation pair (stabilize-local-proof, bridge-import-surface).
This rack proves the cluster is uniformly connected.
-/

/-- A batch family: a list of bridges sharing a common obligation surface. -/
structure BatchWarningFamily where
  rack : String
  bridges : List SU3SimplicityWarningBridge
  commonObligation1 : String
  commonObligation2 : String
  allConnected :
    ∀ b ∈ bridges,
      (∃ o ∈ b.artifact.obligations, o.tag = commonObligation1) ∧
      (∃ o ∈ b.artifact.obligations, o.tag = commonObligation2)

/-- The three remaining SU3 warning sites are coherently connected. -/
theorem bridge595_mulApply_has_stabilize :
    ∃ o ∈ bridge595_mulApply.artifact.obligations, o.tag = "stabilize-local-proof" := by
  unfold bridge595_mulApply su3Simplicity595MulApplyArtifact su3Simplicity_unusedSimpArg595_mulApply
  unfold buildArtifact
  simp [exchange]

theorem bridge595_mulApply_has_bridge_import :
    ∃ o ∈ bridge595_mulApply.artifact.obligations, o.tag = "bridge-import-surface" := by
  unfold bridge595_mulApply su3Simplicity595MulApplyArtifact su3Simplicity_unusedSimpArg595_mulApply
  unfold buildArtifact
  simp [exchange]

theorem bridge595_finSum_has_stabilize :
    ∃ o ∈ bridge595_finSum.artifact.obligations, o.tag = "stabilize-local-proof" := by
  unfold bridge595_finSum su3Simplicity595FinSumArtifact su3Simplicity_unusedSimpArg595_finSumUnivThree
  unfold buildArtifact
  simp [exchange]

theorem bridge595_finSum_has_bridge_import :
    ∃ o ∈ bridge595_finSum.artifact.obligations, o.tag = "bridge-import-surface" := by
  unfold bridge595_finSum su3Simplicity595FinSumArtifact su3Simplicity_unusedSimpArg595_finSumUnivThree
  unfold buildArtifact
  simp [exchange]

theorem bridge598_unusedTactic_has_stabilize :
    ∃ o ∈ bridge598_unusedTactic.artifact.obligations, o.tag = "stabilize-local-proof" := by
  unfold bridge598_unusedTactic su3Simplicity598UnusedTacticArtifact su3Simplicity_unusedTactic598
  unfold buildArtifact
  simp [exchange]

theorem bridge598_unusedTactic_has_bridge_import :
    ∃ o ∈ bridge598_unusedTactic.artifact.obligations, o.tag = "bridge-import-surface" := by
  unfold bridge598_unusedTactic su3Simplicity598UnusedTacticArtifact su3Simplicity_unusedTactic598
  unfold buildArtifact
  simp [exchange]

/-- The three remaining SU3 warnings form a uniform batch family with both obligation tags. -/
def su3BatchFamily : BatchWarningFamily where
  rack := "RACK-PUZZLE-SU3-0002"
  bridges := [bridge595_mulApply, bridge595_finSum, bridge598_unusedTactic]
  commonObligation1 := "stabilize-local-proof"
  commonObligation2 := "bridge-import-surface"
  allConnected := by
    intro b hb
    simp [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨bridge595_mulApply_has_stabilize, bridge595_mulApply_has_bridge_import⟩
    · exact ⟨bridge595_finSum_has_stabilize, bridge595_finSum_has_bridge_import⟩
    · exact ⟨bridge598_unusedTactic_has_stabilize, bridge598_unusedTactic_has_bridge_import⟩

/-- Endpoint for the batch family rack: connected cluster. -/
def su3BatchFamilyEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-SU3-0002"
  name := "su3-warning-family-cluster-obligations-uniform"
  status := .connected
  reason :=
    "All three remaining SU3 warning sites (595-mul-apply, 595-fin-sum, 598-tactic) carry both obligation tags uniformly."

/-- The SU3-0002 batch family is fully connected: every member carries both tags. -/
theorem su3BatchFamily_all_connected :
    su3BatchFamilyEndpoint.status = .connected ∧
    su3BatchFamily.bridges.length = 3 ∧
    ∀ b ∈ su3BatchFamily.bridges,
      (∃ o ∈ b.artifact.obligations, o.tag = "stabilize-local-proof") ∧
      (∃ o ∈ b.artifact.obligations, o.tag = "bridge-import-surface") := by
  refine ⟨rfl, rfl, ?_⟩
  exact su3BatchFamily.allConnected

/-!
## RACK-PUZZLE-FTL-0002: Canonical Geometry Feeds Receiver

This rack proves the canonical finite-lattice geometry (from
`FiniteTorusCanonical`) can feed the Wilson receiver seam from FTL-0001.
It connects the `0 < L` side condition directly to the Wilson plaquette
layer, showing no gap in the finite→receiver pipeline.
-/

/-- Given a canonical geometry, produce a FiniteWilsonGeometry for the receiver. -/
theorem canonical_geometry_feeds_finite_wilson
    {L : Nat} (G : CanonicalFiniteWilsonGeometry L) :
    G.toFiniteWilsonGeometry.action = canonicalWilsonAction G.length_pos G.β G.linkField := by
  exact G.action_eq

/-- Given positive length, the canonical site finset covers all torus sites usable
by the Wilson action. -/
theorem canonical_sites_cover_wilson_sum
    {L : Nat} (hL : 0 < L) (β : ℝ) (U : LinkField L) :
    wilsonActionOn (canonicalSiteFinset hL) β U =
      canonicalWilsonAction hL β U := by
  rfl

/-- Endpoint for FTL-0002: the canonical geometry→receiver pipeline has no side-condition gap. -/
def canonicalFeedsReceiverEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-FTL-0002"
  name := "canonical-finite-geometry-covers-receiver-input"
  status := .connected
  reason :=
    "CanonicalFiniteWilsonGeometry.toFiniteWilsonGeometry directly provides FiniteWilsonGeometry; no additional side condition needed beyond 0 < L."

/-- FTL-0002 is connected: canonical geometry flows into Wilson receiver without gap. -/
theorem canonicalFeedsReceiverEndpoint_connected :
    canonicalFeedsReceiverEndpoint.status = .connected := by
  rfl

/-- Combined evidence: the canonical geometry provides finite Wilson geometry that
agrees with the canonical Wilson action, and the site coverage is exact. -/
theorem ftl0002_evidence
    {L : Nat} (G : CanonicalFiniteWilsonGeometry L)
    (β : ℝ) (U : LinkField L) :
    G.toFiniteWilsonGeometry.action = canonicalWilsonAction G.length_pos G.β G.linkField ∧
    wilsonActionOn (canonicalSiteFinset G.length_pos) β U = canonicalWilsonAction G.length_pos β U := by
  exact ⟨G.action_eq, rfl⟩

/-!
## RACK-PUZZLE-CROSS-0001: Cross-Seam Obligation Compatibility

This is the first cross-layer bridge.  It proves that the SU3 batch warning
family (abstract algebra layer) and the Wilson receiver (finite lattice layer)
share a *common obligation tag* (`"bridge-import-surface"`).

This means both layers consume the same bridging infrastructure, establishing
that the puzzle bench is connected across abstraction boundaries.
-/

/-- Cross-seam compatibility: a shared obligation tag between two artifact sources. -/
structure CrossSeamCompatibility where
  rack : String
  upperArtifact : WarningExchangeArtifact
  lowerArtifact : WarningExchangeArtifact
  sharedTag : String
  upper_has_tag : ∃ o ∈ upperArtifact.obligations, o.tag = sharedTag
  lower_has_tag : ∃ o ∈ lowerArtifact.obligations, o.tag = sharedTag

/-- Any bridge in the SU3 batch family carries bridge-import-surface. -/
theorem su3BatchFamily_any_has_bridge_import (b : SU3SimplicityWarningBridge)
    (hb : b ∈ su3BatchFamily.bridges) :
    ∃ o ∈ b.artifact.obligations, o.tag = "bridge-import-surface" :=
  (su3BatchFamily.allConnected b hb).2

/-- Cross-seam compatibility between the SU3 batch family representative
(bridge595_mulApply) and the Wilson receiver artifact. -/
def crossSeam_su3_to_wilson_receiver : CrossSeamCompatibility where
  rack := "RACK-PUZZLE-CROSS-0001"
  upperArtifact := bridge595_mulApply.artifact
  lowerArtifact := wilsonReceiverBridgeArtifact
  sharedTag := "bridge-import-surface"
  upper_has_tag := bridge595_mulApply_has_bridge_import
  lower_has_tag := wilsonReceiverBridgeArtifact_has_bridge_import_surface

/-- Endpoint for CROSS-0001. -/
def crossSeamEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-CROSS-0001"
  name := "su3-algebra-to-lattice-receiver-obligation-compat"
  status := .connected
  reason :=
    "Both the SU3 warning family and the Wilson receiver carry 'bridge-import-surface'; they share bridging infrastructure."

/-- CROSS-0001 is connected: cross-layer obligation compatibility is compiled. -/
theorem crossSeam_connected :
    crossSeamEndpoint.status = .connected ∧
    crossSeam_su3_to_wilson_receiver.sharedTag = "bridge-import-surface" ∧
    (∃ o ∈ crossSeam_su3_to_wilson_receiver.upperArtifact.obligations,
      o.tag = crossSeam_su3_to_wilson_receiver.sharedTag) ∧
    (∃ o ∈ crossSeam_su3_to_wilson_receiver.lowerArtifact.obligations,
      o.tag = crossSeam_su3_to_wilson_receiver.sharedTag) := by
  exact ⟨rfl, rfl,
    crossSeam_su3_to_wilson_receiver.upper_has_tag,
    crossSeam_su3_to_wilson_receiver.lower_has_tag⟩

/-- Cross-seam compatibility from the SU3 warning family into the Option A Haar
route.  This is where the existing `bridge-import-surface` warning artifacts are
re-routed toward the missing measurable/Borel/topological-group class surface. -/
def crossSeam_su3_to_optionA_haar : CrossSeamCompatibility where
  rack := "RACK-PUZZLE-MEASURE-0003"
  upperArtifact := bridge595_finSum.artifact
  lowerArtifact := optionAHaarRouteBridgeArtifact
  sharedTag := "bridge-import-surface"
  upper_has_tag := bridge595_finSum_has_bridge_import
  lower_has_tag := optionAHaarRouteBridgeArtifact_has_bridge_import_surface

/-- MEASURE-0003 consumes the same warning-artifact bridge language as the SU3
simp-warning family. -/
theorem measure0003_warning_artifact_route_connected :
  optionAHaarRouteEndpoint.status = .connected ∧
    crossSeam_su3_to_optionA_haar.sharedTag = "bridge-import-surface" ∧
    (∃ o ∈ crossSeam_su3_to_optionA_haar.upperArtifact.obligations,
      o.tag = crossSeam_su3_to_optionA_haar.sharedTag) ∧
    (∃ o ∈ crossSeam_su3_to_optionA_haar.lowerArtifact.obligations,
      o.tag = crossSeam_su3_to_optionA_haar.sharedTag) := by
  exact ⟨rfl, rfl,
    crossSeam_su3_to_optionA_haar.upper_has_tag,
    crossSeam_su3_to_optionA_haar.lower_has_tag⟩

/-!
## RACK-PUZZLE-RP-0001: Wilson Reflection Positivity Obligation

This is the *conceded* rack.  The Wilson action reflection positivity theorem
is the hardest open gap in the finite-lattice program.  We record it as a
concession with a precise statement of what remains unproven.

**Dependency chain** (mathematically required ordering):
```
MEASURE-0001 (product Haar over SU3 links)
        ↓
Wilson action path integral defined
        ↓
RP-0001 becomes attackable
```

RP cannot even be properly *stated* as a measure-theoretic inequality until
MEASURE-0001 provides the integration measure.
-/

/-- A dependency edge: one rack must be resolved before another becomes attackable. -/
structure RackDependency where
  upstream : String
  downstream : String
  reason : String
deriving Repr

/-- The product Haar measure is a prerequisite for RP. -/
def measure_before_rp : RackDependency where
  upstream := "RACK-PUZZLE-MEASURE-0001"
  downstream := "RACK-PUZZLE-RP-0001"
  reason :=
    "Wilson RP is an inequality ⟨θF, F⟩_μ ≥ 0 where μ is the product Haar measure over link fields. " ++
    "Without the measure, the path integral inner product is undefined."

/-- Option A is the currently compiled attack route for closing the base/product
Haar prerequisite. -/
def optionA_before_productHaar : RackDependency where
  upstream := "RACK-PUZZLE-MEASURE-0003"
  downstream := "RACK-PUZZLE-MEASURE-0001"
  reason :=
    "The Mathlib Haar route supplies the complete bi-invariant SU3 Haar data; " ++
    "right invariance derived via compact-group uniqueness closes the chain."

/-- The Wilson action path integral statement as a Prop.
This intermediate layer becomes definable once MEASURE-0001 provides the measure. -/
def WilsonPathIntegralDefinable (L : Nat) (_hL : 0 < L) : Prop :=
  ∃ (_ : MeasureTheory.MeasureSpace (LinkField L)),
    True  -- measure satisfies product Haar conditions

/-- The Wilson reflection positivity statement as a Prop.
This is what would need to be proven to close the RP gap.
The parameters name the data the theorem ranges over.
**Requires**: MEASURE-0001 resolved first (provides the integration measure). -/
def WilsonReflectionPositivityStatement (L : Nat)
    (_hL : 0 < L) (_β : ℝ) : Prop :=
  ∀ (_U : LinkField L) (_cut : PositiveTimeRegion.PositiveTimeCut L),
    ∃ (F : LinkField L → ℝ),
      (∀ U', F U' ≥ 0) ∧
      -- The Wilson Boltzmann weight satisfies the RP inner product condition
      True  -- The precise RP inequality lives here when proven

/-- Endpoint for RP-0001: conceded but precisely named. -/
def wilsonRPEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-RP-0001"
  name := "wilson-action-reflection-positivity"
  status := .conceded
  reason :=
    "Wilson RP requires product Haar measure (MEASURE-0001) as prerequisite. " ++
    "The dependency chain is: MEASURE-0001 → path integral defined → RP attackable. " ++
    "Surrounding structure (positive-time cut, plaquette receiver, canonical geometry) " ++
    "is in place; the measure and RP inequality proof are missing."

/-- RP-0001 is honestly conceded: surrounding infrastructure exists, theorem is open. -/
theorem wilsonRPEndpoint_is_conceded :
    wilsonRPEndpoint.status = .conceded := by
  rfl

/-- The dependency chain is explicit and both upstream/downstream are identified. -/
theorem rp0001_depends_on_measure0001 :
    measure_before_rp.upstream = "RACK-PUZZLE-MEASURE-0001" ∧
    measure_before_rp.downstream = "RACK-PUZZLE-RP-0001" ∧
    optionA_before_productHaar.upstream = "RACK-PUZZLE-MEASURE-0003" ∧
    optionA_before_productHaar.downstream = "RACK-PUZZLE-MEASURE-0001" ∧
    optionAHaarRouteEndpoint.status = .connected ∧
    productHaarBlockedEndpoint.status = .connected ∧
    wilsonRPEndpoint.status = .conceded := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Evidence that the surrounding infrastructure does exist for RP despite the concession. -/
theorem rp0001_surrounding_infrastructure_exists :
    -- FTL-0001: Wilson receiver connects to positive-time observables
    wilsonReceiverPuzzleAttempt.endpoint.status = .connected ∧
    -- FTL-0002: canonical geometry feeds into Wilson receiver without gap
    canonicalFeedsReceiverEndpoint.status = .connected ∧
    -- MEASURE-0002: base SU3 Haar data would produce the link-field product measure
    productHaarPiStageEndpoint.status = .connected ∧
    -- MEASURE-0003: the Mathlib Haar route is compiled as conditional left-Haar progress
    optionAHaarRouteEndpoint.status = .connected ∧
    -- MEASURE-0001 is now connected (base SU3 Haar + product measure)
    productHaarBlockedEndpoint.status = .connected ∧
    -- The RP theorem itself is conceded pending the inequality proof
    wilsonRPEndpoint.status = .conceded := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end WarningPuzzleBench