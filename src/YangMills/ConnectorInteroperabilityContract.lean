import WarningExchangeConnector

noncomputable section

namespace ConnectorInteroperabilityContract

open MillenniumYangMills
open MillenniumYangMillsDefs
open WarningExchangeConnector

/-!
GREP TAG PREFIX: `CONNECTOR_TAG::`
-/

/-- Grep-discoverable tags for interoperability and unopened-set onboarding. -/
def connectorTags : List String :=
  [ "CONNECTOR_TAG::interoperability-contract",
    "CONNECTOR_TAG::via-bridge",
    "CONNECTOR_TAG::external-set-shape",
    "CONNECTOR_TAG::pending-slot",
    "CONNECTOR_TAG::activation-gate",
    "CONNECTOR_TAG::local-first",
    "CONNECTOR_TAG::no-ingestion-default",
    "CONNECTOR_TAG::cross-over-ready" ]

/-- Tag membership helper used by future cross-repo scanners. -/
def hasConnectorTag (tag : String) : Prop :=
  tag ∈ connectorTags

/-!
# Connector Interoperability Contract

This module is the handshake layer for Lean sets that are not opened yet.
It gives them a stable "via" structure to target once they become available,
so integration does not depend on ad-hoc rewrites.
-/

/-- Opaque key naming an external theorem set not yet integrated in this workspace. -/
abbrev ExternalSetKey := String

/--
Policy status for external references. We keep these as non-structural unless
explicitly promoted under local-first governance.
-/
inductive ExternalReferenceStatus where
  | conversationOnly
  | localMirrorReady
  | licensedForIntegration
deriving DecidableEq, Repr

/-- Expected structural shape declared by an unopened external set. -/
structure ExternalSetShape where
  key : ExternalSetKey
  status : ExternalReferenceStatus
  providesNodes : List ConnectorNode
  providesEdges : List ConnectorEdge
  providesFoundationTags : List String
deriving Repr

/--
Stable "via" contract: any future set can join by providing this shape and
showing compatibility with the local connector topology.
-/
structure ViaBridgeContract where
  localTopology : ConnectorTopology
  localRequiredFoundationTags : List String
  externalShape : ExternalSetShape
  localInputComesFirst : Prop
  bridgeNode : ConnectorNode
  bridgeNode_in_local : bridgeNode ∈ localTopology.nodes
  external_nodes_nonempty : externalShape.providesNodes ≠ []
  external_edges_nonempty : externalShape.providesEdges ≠ []
  no_ingestion_by_default : externalShape.status = .conversationOnly
  foundational_overlap :
    ∀ tag, tag ∈ localRequiredFoundationTags -> tag ∈ externalShape.providesFoundationTags

/--
Usable structural mode for integration. Conversation-only references are
explicitly excluded from structural derivations.
-/
def ExternalSetShape.isStructurallyUsable (S : ExternalSetShape) : Prop :=
  S.status = .localMirrorReady ∨ S.status = .licensedForIntegration

/--
Activation record once an unopened set is available and can satisfy the local
mixture-compatibility checks.
-/
structure ExternalSetActivation where
  contract : ViaBridgeContract
  threshold : Nat
  structurally_usable : contract.externalShape.isStructurallyUsable
  cross_path_bidirectional :
    ∀ p, realizesCrossPath contract.localTopology p ->
      bidirectionalFor contract.localTopology p.src p.mid ∧
        bidirectionalFor contract.localTopology p.mid p.dst
  no_threshold_breach :
    ∀ n, n ∈ contract.localTopology.nodes ->
      ¬ branchThresholdBreached contract.localTopology threshold n

/--
Pending slot for a set that is not opened yet. This keeps an explicit bridge
placeholder in the graph instead of dropping the dependency silently.
-/
structure PendingConnectorSlot where
  key : ExternalSetKey
  status : ExternalReferenceStatus
  expectedFoundationTags : List String
  expectedBridgeNode : ConnectorNode
  activationReady : Prop

/-- A pending slot becomes active once an activation witness is supplied. -/
def PendingConnectorSlot.activate
    (slot : PendingConnectorSlot) (A : ExternalSetActivation) : Prop :=
  slot.key = A.contract.externalShape.key ∧
  slot.status = A.contract.externalShape.status ∧
  slot.expectedBridgeNode = A.contract.bridgeNode ∧
  (∀ tag, tag ∈ slot.expectedFoundationTags ->
    tag ∈ A.contract.externalShape.providesFoundationTags)

/--
Grand-outcome adapter: once an external set is activated, it can be attached to
the same endpoint discipline used by local connector artifacts.
-/
structure ActivatedGrandOutcome
    (G : Type) [CompactSimpleGaugeGroup G] where
  activation : ExternalSetActivation
  endpointWitness : YangMillsExistenceAndMassGap G

theorem ActivatedGrandOutcome.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (A : ActivatedGrandOutcome G) :
    YangMillsExistenceAndMassGap G :=
  A.endpointWitness

end ConnectorInteroperabilityContract
