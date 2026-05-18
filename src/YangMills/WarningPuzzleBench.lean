import WarningWorkbench
import PointCloudBlowupWarningConnector
import FiniteLatticeLinks

noncomputable section

namespace WarningPuzzleBench

open WarningExchangeConnector
open SU3SimplicityWarningConnector
open PointCloudBlowupWarningConnector
open FiniteLatticeLinks

/-!
GREP TAG PREFIX: `RACK-PUZZLE-`

This module is a compiled puzzle-bench attempt.  It does not claim a Clay
endpoint.  It records one warning branch as an actual Lean connector path and
keeps unresolved routes as typed blocked slots.
-/

/-- Grep-discoverable rack handles for compiled puzzle attempts. -/
def rackTags : List String :=
  [ "RACK-PUZZLE-SU3-0001::bridge592-compiled-path",
    "RACK-PUZZLE-SU3-0002::warning-artifact-obligations-called",
    "RACK-PUZZLE-PCB-0001::point-cloud-blocked-but-callable",
    "RACK-PUZZLE-FTL-0001::wilson-action-receiver-bridge-import",
    "RACK-PUZZLE-MEASURE-0001::product-haar-blocked-slot" ]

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

/-- Blocked slot for the finite-volume product Haar structure. -/
def productHaarBlockedEndpoint : PuzzleEndpoint where
  rack := "RACK-PUZZLE-MEASURE-0001"
  name := "finite-SU3-link-field-product-Haar-measure"
  status := .blocked
  reason :=
    "A concrete product Haar measure over finite SU3 link fields has not yet been constructed."

/-- The product-Haar slot is deliberately blocked, not silently assumed. -/
theorem productHaarBlockedEndpoint_is_blocked :
    productHaarBlockedEndpoint.status = .blocked := by
  rfl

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

end WarningPuzzleBench