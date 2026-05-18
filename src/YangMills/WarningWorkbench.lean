import SU3SimplicityWarningConnector

noncomputable section

namespace WarningWorkbench

open WarningExchangeConnector
open SU3SimplicityWarningConnector

/-!
GREP TAG PREFIX: `RACK-WB-`

This module records the operational rule for the warning workbench:
external Lean modules can call exported theorem and connector surfaces, but
origin-local linter warnings are still emitted where the unused tactic,
unused simp argument, or unused variable occurs.
-/

/-- Grep-discoverable rack handles for warning-workbench semantics. -/
def rackTags : List String :=
  [ "RACK-WB-0001::external-connector-can-prove",
    "RACK-WB-0002::origin-local-warning-persists",
    "RACK-WB-0003::unnamed-proof-internals-need-origin-surface",
    "RACK-WB-0004::semantic-body-dependence-required",
    "RACK-WB-0005::mermaid-design-to-lean-connector" ]

/-- Tag membership helper for grep/scanner tooling. -/
def hasRackTag (tag : String) : Prop :=
  tag ∈ rackTags

/-- Modes for turning a warning into workbench proof material. -/
inductive WarningUseMode where
  | externalConnectorUse
  | originLocalLinter
  | requiresNamedOriginSurface
  | requiresSemanticBodyDependence
deriving DecidableEq, Repr

/-- A workbench edge from a warning handle to a proof endpoint or obligation. -/
structure WarningWorkbenchEdge where
  rack : String
  sourceWarning : String
  connectorModule : String
  endpoint : String
  mode : WarningUseMode
  status : String
deriving Repr

/-- External connector calls can prove connector facts in a separate module. -/
def externalConnectorCanProve : WarningWorkbenchEdge where
  rack := "RACK-WB-0001"
  sourceWarning := "SU3Simplicity local warning site"
  connectorModule := "SU3SimplicityWarningConnector"
  endpoint := "warning site has stabilization and bridge-import obligations"
  mode := .externalConnectorUse
  status := "connected"

/-- Origin-local linter warnings are not silenced by downstream imports. -/
def originLocalWarningPersists : WarningWorkbenchEdge where
  rack := "RACK-WB-0002"
  sourceWarning := "unused tactic / unused simp argument / unused variable"
  connectorModule := "external workbench module"
  endpoint := "the origin warning remains until the origin proof/body changes"
  mode := .originLocalLinter
  status := "semantic rule"

/-- Proof-internal tactic steps cannot be called from outside unless surfaced. -/
def unnamedProofInternalsNeedOriginSurface : WarningWorkbenchEdge where
  rack := "RACK-WB-0003"
  sourceWarning := "unnamed in-proof step"
  connectorModule := "external workbench module"
  endpoint := "create a named lemma or connector theorem before downstream use"
  mode := .requiresNamedOriginSurface
  status := "blocked-until-named"

/-- Unused parameters become semantic only when a definition/theorem actually depends on them. -/
def semanticBodyDependenceRequired : WarningWorkbenchEdge where
  rack := "RACK-WB-0004"
  sourceWarning := "unused variable warning"
  connectorModule := "external workbench module"
  endpoint := "make the body depend on the parameter or record it as an obligation"
  mode := .requiresSemanticBodyDependence
  status := "requires-origin-or-wrapper-change"

/-- Mermaid/spec designs become useful once they emit named Lean connectors. -/
def mermaidDesignToLeanConnector : WarningWorkbenchEdge where
  rack := "RACK-WB-0005"
  sourceWarning := "diagram-level formula or proof route"
  connectorModule := "generated or hand-written Lean connector"
  endpoint := "compiled theorem edge, failed attempt, concession, or endpoint record"
  mode := .externalConnectorUse
  status := "workbench-policy"

/-- This external module really can call the existing SU3 warning connector proof. -/
theorem external_su3_connector_calls_bridge592 :
    bridge592.site.warningClass = .tacticFragility ∧
    (∃ o ∈ bridge592.artifact.obligations, o.tag = "stabilize-local-proof") ∧
    (∃ o ∈ bridge592.artifact.obligations, o.tag = "bridge-import-surface") := by
  exact bridge592_warning_to_coherence

/-- The external workbench edge records external connector use. -/
theorem externalConnectorCanProve_mode :
    externalConnectorCanProve.mode = .externalConnectorUse ∧
    externalConnectorCanProve.status = "connected" := by
  exact ⟨rfl, rfl⟩

/-- The origin-local warning rule is deliberately separate from external proof use. -/
theorem originLocalWarningPersists_mode :
    originLocalWarningPersists.mode = .originLocalLinter := by
  rfl

/-- Unnamed proof internals must be surfaced before a downstream module can target them. -/
theorem unnamedProofInternalsNeedOriginSurface_mode :
    unnamedProofInternalsNeedOriginSurface.mode = .requiresNamedOriginSurface := by
  rfl

/-- A parameter ignored by the body is not made semantic merely by downstream calls. -/
theorem semanticBodyDependenceRequired_mode :
    semanticBodyDependenceRequired.mode = .requiresSemanticBodyDependence := by
  rfl

/-- Diagram routes are part of the workbench only when they become named connector edges. -/
theorem mermaidDesignToLeanConnector_mode :
    mermaidDesignToLeanConnector.mode = .externalConnectorUse := by
  rfl

end WarningWorkbench