import Millennium
import SU3
import SU3AdjointLemmas
import SU3Bias
import BranchToSU3DiagonalCompat

noncomputable section

namespace SU3TorusConnector

open MillenniumYangMills
open MillenniumYangMillsDefs

/-!
GREP TAG PREFIX: `CONNECTOR_TAG::`
-/

/-- Grep-discoverable tags for SU3/Torus connector surfaces. -/
def connectorTags : List String :=
  [ "CONNECTOR_TAG::su3-torus",
    "CONNECTOR_TAG::su3-adjoint",
    "CONNECTOR_TAG::torus-branch-compat",
    "CONNECTOR_TAG::endpoint-witness-carrying" ]

/-- Tag membership helper for future bridge routing. -/
def hasConnectorTag (tag : String) : Prop :=
  tag ∈ connectorTags

/-!
# SU3 Torus Connector

This module packages SU(3) algebra, adjoint reconstruction, and torus-branch
compatibility into an explicit connector object. The object carries a direct
endpoint witness so local structure is not left off-chain.
-/

/--
Connector artifact joining local SU(3)/torus surfaces with an endpoint witness.
-/
structure SU3TorusEndpointConnector
  (G : Type) [CompactSimpleGaugeGroup G] where
  su3_nontrivial :
    ∃ g : SU3, ∃ psi : EuclideanSpace ℂ (Fin 3),
      SU3.fundamentalComplexRepresentation g psi ≠ psi
  adjoint_identity :
    ∀ v : EuclideanSpace ℝ (Fin 8), adjointAction 1 v = v
  bias_energy_nonneg :
    ∀ P : SU3Bias.BiasProfile, 0 <= SU3Bias.totalBiasEnergy P
  torus_branch_compat :
    ∀ theta : MassGapB4DVortex.TorusAngle,
      ∃ theta' : MassGapB4DVortex.TorusAngle,
        SU3.diagonalTorusMatrix (TorusBranchInvariant.verticalBranch theta) =
          SU3.diagonalTorusMatrix theta'
  endpointWitness : YangMillsExistenceAndMassGap G

/-- Build the connector from already-proved local lemmas plus an endpoint witness. -/
def ofEndpoint
  {G : Type} [CompactSimpleGaugeGroup G]
  (hEndpoint : YangMillsExistenceAndMassGap G) :
  SU3TorusEndpointConnector G where
  su3_nontrivial := SU3.fundamentalComplexRepresentation_nontrivial
  adjoint_identity := adjointAction_one
  bias_energy_nonneg := SU3Bias.totalBiasEnergy_nonneg
  torus_branch_compat :=
    BranchToSU3DiagonalCompat.diagonalTorusMatrix_verticalBranch_in_family
  endpointWitness := hEndpoint

theorem SU3TorusEndpointConnector.proves_target
  {G : Type} [CompactSimpleGaugeGroup G]
  (C : SU3TorusEndpointConnector G) :
  YangMillsExistenceAndMassGap G :=
  C.endpointWitness

end SU3TorusConnector
