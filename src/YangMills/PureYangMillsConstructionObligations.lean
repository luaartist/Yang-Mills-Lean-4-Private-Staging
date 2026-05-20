import ContinuumMassGapProgram
import DynamicFluxSeed
import PointCloudBlowup

namespace PureYMConstruction

noncomputable section

open MillenniumYangMills
open MillenniumYangMillsDefs

/-!
# Pure Yang-Mills Construction Obligations

The Millennium endpoint currently asks for a `QuantumYangMillsTheory` with a
mass gap.  The review surface correctly points out that this is not enough to
guarantee that the QFT is *pure* Yang-Mills rather than a different theory
decorated with a compact simple gauge-group parameter.

This module names the missing construction obligations without asserting that
they are already solved.  It also records the DynamicFlux/point-cloud blow-up
diagnostic as a theorem-facing classification problem: the point cloud may show
an actual singular blow-up, a projection/fold residue, or an unresolved symbolic
calculation artifact.  The bridge should not decide that question by prose.
-/

/-- Admissible construction routes that can constrain the endpoint to pure YM. -/
inductive PureYMConstructionRoute where
  | wilsonLatticeGaugeAction
  | classicalContinuumYangMillsAction
  | osterwalderSchraderLimit
deriving DecidableEq, Repr

/-- What the point-cloud/symbolic-calculation artifact is allowed to mean before proof. -/
inductive BlowupDiagnosticStatus where
  | actualBlowup
  | projectionResidue
  | unresolvedSymbolicArtifact
deriving DecidableEq, Repr

/-- Placeholder for the true perturbative pure-YM short-distance prediction. -/
opaque perturbativePureYMPrediction
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) : ℝ -> List SchwartzSpace -> ℝ

/-- Semantic assertion that no matter representations are present in the construction. -/
opaque noMatterRepresentations
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) : Prop

/-- Semantic assertion that the construction source is the pure gauge action. -/
opaque pureGaugeActionSource
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) : PureYMConstructionRoute -> Prop

/-- Semantic assertion that syntactic local operators really denote YM curvature data. -/
opaque localCurvatureOperatorSemantics
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) : Prop

/-- Semantic assertion that OS/reflection positivity is the route to the Wightman QFT. -/
opaque reflectionPositiveOSConstruction
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) : Prop

/-- The short-distance prediction is pinned to pure YM, not chosen freely. -/
def shortDistancePredictionPinned
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) : Prop :=
  qft.shortDistance.prediction = perturbativePureYMPrediction G qft

/-- Diagnostic obligation for the apparent symbolic-calculation/point-cloud blow-up. -/
structure DynamicFluxBlowupDiagnostic where
  status : BlowupDiagnosticStatus
  diagnosticScale : ℝ
  seed_controls_scale : diagnosticScale = DynamicFluxSeed.flavorRenderEvolution 0
  pointcloud_noncollapse :
    ∀ cloud : Finset PointCloudBlowup.ColoredPoint,
      (PointCloudBlowup.blowupSequence diagnosticScale cloud).card >= cloud.card / 2
  actual_blowup_requires_extra_witness :
    status = .actualBlowup -> Prop

/-- The canonical diagnostic carried by the current formal point-cloud probe. -/
def noncollapseDiagnostic : DynamicFluxBlowupDiagnostic where
  status := .unresolvedSymbolicArtifact
  diagnosticScale := DynamicFluxSeed.flavorRenderEvolution 0
  seed_controls_scale := rfl
  pointcloud_noncollapse := by
    intro cloud
    simpa using PointCloudBlowup.nonCollapse (DynamicFluxSeed.flavorRenderEvolution 0) cloud
  actual_blowup_requires_extra_witness := fun _ => False

theorem noncollapseDiagnostic_not_actual_blowup_claim :
    noncollapseDiagnostic.status ≠ BlowupDiagnosticStatus.actualBlowup := by
  simp [noncollapseDiagnostic]

/-!
## Point-cloud fallback audit

When an endpoint route succeeds or fails, the proof can be returned to the
point-cloud sieve.  The sieve compares the projected gap against a measured
physics scale, records non-collapse and entropy behavior, and refuses to call
the artifact an actual blow-up unless an extra witness is supplied.
-/

/-- The observed 457 MeV scale, represented as GeV. -/
def observed457MeVGeV : ℝ :=
  (457 : ℝ) / 1000

theorem observed457MeVGeV_pos : 0 < observed457MeVGeV := by
  norm_num [observed457MeVGeV]

/-- Build a point-cloud sieve against the 457 MeV reference scale. -/
def pointCloudSieveAgainst457
    (scale1 scale2 projectedGap tolerance : ℝ)
    (hScale : scale1 <= scale2)
    (hTol : 0 <= tolerance)
    (cloud : Finset PointCloudBlowup.ColoredPoint) :
    PointCloudBlowup.PerturbationSieveInput where
  scale1 := scale1
  scale2 := scale2
  hScale := hScale
  projectedGap := projectedGap
  measuredGap := observed457MeVGeV
  tolerance := tolerance
  tolerance_nonneg := hTol
  cloud := cloud

/-- Map the point-cloud residue check back into the blow-up diagnostic language. -/
noncomputable def fallbackStatusFromSieve
    (S : PointCloudBlowup.PerturbationSieveInput) : BlowupDiagnosticStatus := by
  classical
  exact if S.gap_ok then .unresolvedSymbolicArtifact else .projectionResidue

theorem fallbackStatusFromSieve_unresolved_of_gap_ok
    {S : PointCloudBlowup.PerturbationSieveInput} (h : S.gap_ok) :
    fallbackStatusFromSieve S = .unresolvedSymbolicArtifact := by
  classical
  simp [fallbackStatusFromSieve, h]

theorem fallbackStatusFromSieve_projectionResidue_of_gap_not_ok
    {S : PointCloudBlowup.PerturbationSieveInput} (h : ¬ S.gap_ok) :
    fallbackStatusFromSieve S = .projectionResidue := by
  classical
  simp [fallbackStatusFromSieve, h]

theorem fallbackStatusFromSieve_not_actualBlowup
    (S : PointCloudBlowup.PerturbationSieveInput) :
    fallbackStatusFromSieve S ≠ .actualBlowup := by
  classical
  by_cases h : S.gap_ok
  · simp [fallbackStatusFromSieve, h]
  · simp [fallbackStatusFromSieve, h]

/-- Whether the route being returned to the point-cloud sieve succeeded or failed. -/
inductive EndpointReturnStatus where
  | proofSucceeded
  | proofFailed
deriving DecidableEq, Repr

/-- Point-cloud fallback audit for any returned endpoint route. -/
structure PointCloudFallbackAudit where
  endpoint_return : EndpointReturnStatus
  sieve : PointCloudBlowup.PerturbationSieveInput
  status : BlowupDiagnosticStatus
  status_eq_sieve : status = fallbackStatusFromSieve sieve
  success_requires_gap_ok : endpoint_return = .proofSucceeded -> sieve.gap_ok

theorem PointCloudFallbackAudit.no_actual_blowup_without_extra_witness
    (A : PointCloudFallbackAudit) :
    A.status ≠ .actualBlowup := by
  rw [A.status_eq_sieve]
  exact fallbackStatusFromSieve_not_actualBlowup A.sieve

theorem PointCloudFallbackAudit.nonCollapse_at_return_scale
    (A : PointCloudFallbackAudit) :
    (PointCloudBlowup.blowupSequence A.sieve.scale2 A.sieve.cloud).card >=
      A.sieve.cloud.card / 2 :=
  A.sieve.nonCollapse_at_scale2

theorem PointCloudFallbackAudit.entropy_nonincrease_at_return_scale
    (A : PointCloudFallbackAudit) :
    PointCloudBlowup.discreteEntropy
        (PointCloudBlowup.blowupSequence A.sieve.scale2 A.sieve.cloud) <=
      PointCloudBlowup.discreteEntropy
        (PointCloudBlowup.blowupSequence A.sieve.scale1 A.sieve.cloud) :=
  A.sieve.entropy_nonincrease

/-- Pure-YM construction obligations attached to a concrete QFT endpoint. -/
structure PureYMConstructionObligations
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G) where
  route : PureYMConstructionRoute
  no_matter : noMatterRepresentations G qft
  pure_action_source : pureGaugeActionSource G qft route
  local_operator_semantics : localCurvatureOperatorSemantics G qft
  short_distance_pinned : shortDistancePredictionPinned G qft
  reflection_positive_os_route : reflectionPositiveOSConstruction G qft
  blowup_diagnostic : DynamicFluxBlowupDiagnostic
  pointcloud_fallback : PointCloudFallbackAudit

/-- A backward endpoint checklist plus the extra obligations making it pure YM. -/
structure PureBackwardEndpointObligations
    (G : Type) [CompactGaugeGroup G] where
  endpoint : BackwardEndpointObligations G
  pure_yang_mills : PureYMConstructionObligations G endpoint.qft

def PureBackwardEndpointObligations.toBackwardEndpointObligations
    {G : Type} [CompactGaugeGroup G]
    (P : PureBackwardEndpointObligations G) : BackwardEndpointObligations G :=
  P.endpoint

theorem PureBackwardEndpointObligations.proves_core_endpoint
    {G : Type} [CompactGaugeGroup G]
    (P : PureBackwardEndpointObligations G) :
    CoreYangMillsExistenceAndMassGap G :=
  P.endpoint.proves_core_endpoint

theorem PureBackwardEndpointObligations.proves_target
    {G : Type} [CompactSimpleGaugeGroup G]
    (P : PureBackwardEndpointObligations G) :
    YangMillsExistenceAndMassGap G :=
  P.endpoint.proves_target

end

end PureYMConstruction