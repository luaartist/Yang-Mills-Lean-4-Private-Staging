import WarningPuzzleBench
import SU3NormalSubgroupLieIdeal
import SU3Simplicity

noncomputable section

namespace SU3WarningLieIdealBridge

open WarningExchangeConnector
open WarningPuzzleBench
open SU3SimplicityWarningConnector

/-!
GREP TAG PREFIX: `RACK-SU3-LIEIDEAL-`

This module wires the SU3 warning-workbench branch to the proof-bearing Lie
algebra artifacts that now exist downstream of `SU3.lean`:

* `SU3Simplicity.su3_is_simple`, exported as an instance for
  `LieAlgebra.IsSimple ℝ SU3LieAlgebraModel`;
* `SU3NormalSubgroupLieIdeal.lieIdealOfNormalConnectedSubgroup`.

It deliberately does **not** claim to close the subgroup reflection fields
`lieIdeal = ⊥ → H = ⊥` and `lieIdeal = ⊤ → H = ⊤`; those remain the next
mathematical bridge obligations.  The point of this file is to give the warning
artifact a compiled, non-cyclic support path to the real theorem surfaces.
-/

/-- Grep-discoverable handles for the warning-to-Lie-ideal bridge. -/
def rackTags : List String :=
  [ "RACK-SU3-LIEIDEAL-0001::warning-branch-to-lieideal-constructor",
    "RACK-SU3-LIEIDEAL-0002::warning-branch-to-su3-simplicity",
    "RACK-SU3-LIEIDEAL-0003::reflection-gap-still-explicit" ]

/-- Tag membership helper for scanner tooling. -/
def hasRackTag (tag : String) : Prop :=
  tag ∈ rackTags

/-- Endpoint for the warning branch after the Lie-ideal constructor and simplicity
theorem are available as compiled downstream surfaces. -/
def warningLieIdealEndpoint : PuzzleEndpoint where
  rack := "RACK-SU3-LIEIDEAL-0001"
  name := "su3-warning-branch-reaches-lieideal-and-simplicity-surfaces"
  status := .connected
  reason :=
    "The warning artifact reaches compiled theorem surfaces: " ++
    "LieAlgebra.IsSimple ℝ SU3LieAlgebraModel and " ++
    "lieIdealOfNormalConnectedSubgroup. Subgroup reflection remains separate."

/-- The reflection obligations are kept as a first-class blocked endpoint rather
than hidden behind the warning connector. -/
def subgroupReflectionEndpoint : PuzzleEndpoint where
  rack := "RACK-SU3-LIEIDEAL-0003"
  name := "lieideal-bottom-top-reflects-to-subgroup-bottom-top"
  status := .blocked
  reason :=
    "Lie-algebra simplicity gives ideal = ⊥ or ⊤. The remaining missing bridge is " ++
    "reflection back to H = ⊥ or H = ⊤ for connected normal subgroups."

/-- The warning branch can now construct the normal-connected subgroup Lie ideal
in the concrete `su(3)` model. -/
theorem warning_branch_constructs_lieIdeal
    (H : Subgroup SU3) (hH : H.Normal)
    (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)) :
    Nonempty (LieIdeal ℝ SU3LieAlgebraModel) := by
  letI : H.Normal := hH
  exact ⟨SU3NormalSubgroupLieIdeal.lieIdealOfNormalConnectedSubgroup H h_connected⟩

/-- The warning branch reaches the compiled simplicity instance for the concrete
`su(3)` Lie algebra model. -/
theorem warning_branch_reaches_su3_simplicity :
    LieAlgebra.IsSimple ℝ SU3LieAlgebraModel :=
  inferInstance

/-- The selected SU3 warning artifact is connected to both warning obligations
and the proof-bearing Lie-ideal/simplicity surfaces. -/
theorem warning_branch_carries_lieIdeal_support :
    bridge592PuzzleAttempt.endpoint.status = .connected ∧
    (∃ o ∈ bridge592PuzzleAttempt.artifact.obligations,
      o.tag = "bridge-import-surface") ∧
    warningLieIdealEndpoint.status = .connected ∧
    subgroupReflectionEndpoint.status = .blocked ∧
    LieAlgebra.IsSimple ℝ SU3LieAlgebraModel := by
  exact ⟨rfl,
    bridge592PuzzleAttempt.has_bridge_import_surface,
    rfl,
    rfl,
    warning_branch_reaches_su3_simplicity⟩

end SU3WarningLieIdealBridge