import WarningExchangeConnector
import SU3Simplicity

noncomputable section

namespace SU3SimplicityWarningConnector

open WarningExchangeConnector

/-!
GREP TAG PREFIX: `CONNECTOR_TAG::`
-/

/-- Grep-discoverable tags for the SU3Simplicity warning bridge. -/
def connectorTags : List String :=
  [ "CONNECTOR_TAG::su3simp-warning-bridge",
    "CONNECTOR_TAG::warning-site-src-SU3Simplicity-592",
    "CONNECTOR_TAG::warning-site-src-SU3Simplicity-595-mul-apply",
    "CONNECTOR_TAG::warning-site-src-SU3Simplicity-595-fin-sum-univ-three",
    "CONNECTOR_TAG::warning-site-src-SU3Simplicity-598-unused-tactic",
    "CONNECTOR_TAG::unused-simp-argument",
    "CONNECTOR_TAG::unused-tactic",
    "CONNECTOR_TAG::coherence-obligation" ]

/-- Tag membership helper for warning-site scanners. -/
def hasConnectorTag (tag : String) : Prop :=
  tag ∈ connectorTags

/-- Concrete warning-site descriptor used by coherence connectors. -/
structure LocalWarningSite where
  file : String
  line : Nat
  symbol : String
  warningClass : WarningClass
  message : String
deriving Repr

/--
The concrete warning currently observed in `SU3Simplicity`:
unused simp argument `Submodule.coe_smul_of_tower` at line 592.
-/
def su3Simplicity_unusedSimpArg592 : LocalWarningSite where
  file := "src/SU3Simplicity.lean"
  line := 592
  symbol := "ideal_contains_nonzero_27_combo"
  warningClass := .tacticFragility
  message := "This simp argument is unused: Submodule.coe_smul_of_tower"

/-- Next-batch warning at line 595: unused simp argument `Matrix.mul_apply`. -/
def su3Simplicity_unusedSimpArg595_mulApply : LocalWarningSite where
  file := "src/SU3Simplicity.lean"
  line := 595
  symbol := "ideal_contains_nonzero_27_combo"
  warningClass := .tacticFragility
  message := "This simp argument is unused: Matrix.mul_apply"

/-- Next-batch warning at line 595: unused simp argument `Fin.sum_univ_three`. -/
def su3Simplicity_unusedSimpArg595_finSumUnivThree : LocalWarningSite where
  file := "src/SU3Simplicity.lean"
  line := 595
  symbol := "ideal_contains_nonzero_27_combo"
  warningClass := .tacticFragility
  message := "This simp argument is unused: Fin.sum_univ_three"

/-- Next-batch warning at line 598: local tactic does nothing / is unreachable. -/
def su3Simplicity_unusedTactic598 : LocalWarningSite where
  file := "src/SU3Simplicity.lean"
  line := 598
  symbol := "ideal_contains_nonzero_27_combo"
  warningClass := .tacticFragility
  message := "Unused tactic at line 598 (simp/ring no-op or unreachable)"

/--
For this warning site, we intentionally mix local tactic stabilization with
import-closure bridging to produce coherence obligations.
-/
def su3Simplicity592Artifact : WarningExchangeArtifact :=
  buildArtifact [su3Simplicity_unusedSimpArg592.warningClass, .importClosureGap]

/-- Mixed artifact for the line-595 `Matrix.mul_apply` warning. -/
def su3Simplicity595MulApplyArtifact : WarningExchangeArtifact :=
  buildArtifact [su3Simplicity_unusedSimpArg595_mulApply.warningClass, .importClosureGap]

/-- Mixed artifact for the line-595 `Fin.sum_univ_three` warning. -/
def su3Simplicity595FinSumArtifact : WarningExchangeArtifact :=
  buildArtifact [su3Simplicity_unusedSimpArg595_finSumUnivThree.warningClass, .importClosureGap]

/-- Mixed artifact for the line-598 unused-tactic warning. -/
def su3Simplicity598UnusedTacticArtifact : WarningExchangeArtifact :=
  buildArtifact [su3Simplicity_unusedTactic598.warningClass, .importClosureGap]

/-- Minimal connector object for this warning site. -/
structure SU3SimplicityWarningBridge where
  site : LocalWarningSite
  artifact : WarningExchangeArtifact
  anchorLemma : String

/-- Canonical bridge object for the current SU3 warning site. -/
def bridge592 : SU3SimplicityWarningBridge where
  site := su3Simplicity_unusedSimpArg592
  artifact := su3Simplicity592Artifact
  anchorLemma := "ideal_contains_nonzero_27_combo"

/-- Canonical bridge for the line-595 `Matrix.mul_apply` warning. -/
def bridge595_mulApply : SU3SimplicityWarningBridge where
  site := su3Simplicity_unusedSimpArg595_mulApply
  artifact := su3Simplicity595MulApplyArtifact
  anchorLemma := "ideal_contains_nonzero_27_combo"

/-- Canonical bridge for the line-595 `Fin.sum_univ_three` warning. -/
def bridge595_finSum : SU3SimplicityWarningBridge where
  site := su3Simplicity_unusedSimpArg595_finSumUnivThree
  artifact := su3Simplicity595FinSumArtifact
  anchorLemma := "ideal_contains_nonzero_27_combo"

/-- Canonical bridge for the line-598 unused-tactic warning. -/
def bridge598_unusedTactic : SU3SimplicityWarningBridge where
  site := su3Simplicity_unusedTactic598
  artifact := su3Simplicity598UnusedTacticArtifact
  anchorLemma := "ideal_contains_nonzero_27_combo"

/-- The connector points to the intended file/line warning location. -/
theorem bridge592_targets_expected_site :
    bridge592.site.file = "src/SU3Simplicity.lean" ∧ bridge592.site.line = 592 := by
  exact ⟨rfl, rfl⟩

/-- The mixed artifact includes the local-proof stabilization obligation. -/
theorem bridge592_has_stabilize_local_proof_tag :
    ∃ o ∈ bridge592.artifact.obligations, o.tag = "stabilize-local-proof" := by
  unfold bridge592 su3Simplicity592Artifact su3Simplicity_unusedSimpArg592
  unfold buildArtifact
  simp [exchange]

/-- The mixed artifact also includes bridge/import coherence obligations. -/
theorem bridge592_has_bridge_import_surface_tag :
    ∃ o ∈ bridge592.artifact.obligations, o.tag = "bridge-import-surface" := by
  unfold bridge592 su3Simplicity592Artifact su3Simplicity_unusedSimpArg592
  unfold buildArtifact
  simp [exchange]

/--
Coherence theorem: this warning site is connected to both local stabilization
and cross-lean bridge obligations in the exchange artifact.
-/
theorem bridge592_warning_to_coherence :
    bridge592.site.warningClass = .tacticFragility ∧
    (∃ o ∈ bridge592.artifact.obligations, o.tag = "stabilize-local-proof") ∧
    (∃ o ∈ bridge592.artifact.obligations, o.tag = "bridge-import-surface") := by
  refine ⟨rfl, ?_, ?_⟩
  · exact bridge592_has_stabilize_local_proof_tag
  · exact bridge592_has_bridge_import_surface_tag

/-- The line-595 `Matrix.mul_apply` warning is coherently connected. -/
theorem bridge595_mulApply_warning_to_coherence :
    bridge595_mulApply.site.warningClass = .tacticFragility ∧
    (∃ o ∈ bridge595_mulApply.artifact.obligations, o.tag = "stabilize-local-proof") ∧
    (∃ o ∈ bridge595_mulApply.artifact.obligations, o.tag = "bridge-import-surface") := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold bridge595_mulApply su3Simplicity595MulApplyArtifact su3Simplicity_unusedSimpArg595_mulApply
    unfold buildArtifact
    simp [exchange]
  · unfold bridge595_mulApply su3Simplicity595MulApplyArtifact su3Simplicity_unusedSimpArg595_mulApply
    unfold buildArtifact
    simp [exchange]

/-- The line-595 `Fin.sum_univ_three` warning is coherently connected. -/
theorem bridge595_finSum_warning_to_coherence :
    bridge595_finSum.site.warningClass = .tacticFragility ∧
    (∃ o ∈ bridge595_finSum.artifact.obligations, o.tag = "stabilize-local-proof") ∧
    (∃ o ∈ bridge595_finSum.artifact.obligations, o.tag = "bridge-import-surface") := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold bridge595_finSum su3Simplicity595FinSumArtifact su3Simplicity_unusedSimpArg595_finSumUnivThree
    unfold buildArtifact
    simp [exchange]
  · unfold bridge595_finSum su3Simplicity595FinSumArtifact su3Simplicity_unusedSimpArg595_finSumUnivThree
    unfold buildArtifact
    simp [exchange]

/-- The line-598 unused-tactic warning is coherently connected. -/
theorem bridge598_unusedTactic_warning_to_coherence :
    bridge598_unusedTactic.site.warningClass = .tacticFragility ∧
    (∃ o ∈ bridge598_unusedTactic.artifact.obligations, o.tag = "stabilize-local-proof") ∧
    (∃ o ∈ bridge598_unusedTactic.artifact.obligations, o.tag = "bridge-import-surface") := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold bridge598_unusedTactic su3Simplicity598UnusedTacticArtifact su3Simplicity_unusedTactic598
    unfold buildArtifact
    simp [exchange]
  · unfold bridge598_unusedTactic su3Simplicity598UnusedTacticArtifact su3Simplicity_unusedTactic598
    unfold buildArtifact
    simp [exchange]

end SU3SimplicityWarningConnector
