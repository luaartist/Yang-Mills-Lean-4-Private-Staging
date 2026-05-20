import A1ProjectedGapEndpointBridge

open MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace MassGapBMethodology

/-!
# A1 Physics-Derived Q Bridge

This module names the remaining production frontier after the Phase 4d projected-gap
scaffold.  It does not construct the production `Q`; instead it records the
precise data a physics-derived extractor must provide before the already-proved
projected-gap A1 route can be used.

The important distinction is that `gap_value` is no longer accepted as a free
calibrated scalar.  A production witness must tie it to the finite Wilson-style
action carried by the `Z3TernaryInvariant` itself, and then prove either projected
gap dominance or exact projected-gap reporting for that action value.
-/

/--
Finite action-gap witness for a single extracted `Z3TernaryInvariant`.

The witness says that the reported `gap_value` is realized by a vacuum-to-excited
configuration pair for the installed Wilson-style action, and is minimal among
all such finite action transitions.  This is the local contract that prevents a
future physics-derived `Q` from merely hand-calibrating the `gap_value` field.
-/
structure GaugeActionGapWitness {N : ℕ} (q : Z3TernaryInvariant N) where
  sTop_eq_wilson : q.sTop = Z3Ternary.sTop q.links
  vacuum_config : Fin N → Fin 3
  excited_config : Fin N → Fin 3
  vacuum_is_vacuum : Z3Ternary.vacuum vacuum_config
  excited_is_excited : Z3Ternary.excited excited_config
  gap_value_eq_action : q.gap_value = q.sTop vacuum_config excited_config
  gap_value_minimal :
    ∀ Φv Φe,
      Z3Ternary.vacuum Φv → Z3Ternary.excited Φe → q.gap_value ≤ q.sTop Φv Φe

namespace GaugeActionGapWitness

variable {N : ℕ} {q : Z3TernaryInvariant N}

/-- The realized action value is positive because it is the reported finite gap. -/
theorem action_value_pos (W : GaugeActionGapWitness q) :
    0 < q.sTop W.vacuum_config W.excited_config := by
  rw [← W.gap_value_eq_action]
  exact q.gap_pos

/-- The reported gap is exactly the Wilson-style action on the realizing pair. -/
theorem gap_value_eq_wilson_action (W : GaugeActionGapWitness q) :
    q.gap_value =
      Z3Ternary.sTop q.links W.vacuum_config W.excited_config := by
  rw [W.gap_value_eq_action, W.sTop_eq_wilson]

/-- The realizing Wilson-style action value is positive. -/
theorem wilson_action_pos (W : GaugeActionGapWitness q) :
    0 < Z3Ternary.sTop q.links W.vacuum_config W.excited_config := by
  rw [← W.gap_value_eq_wilson_action]
  exact q.gap_pos

end GaugeActionGapWitness

/--
Family-level production `Q` contract: every finite invariant is accompanied by a
finite action-gap witness.  This is still not enough to close A1; it only records
that `Q` is action-derived rather than a neutral calibrated scaffold.
-/
structure PhysicsDerivedQFamily where
  Q : ∀ N, Z3TernaryInvariant N
  action_witness : ∀ N, GaugeActionGapWitness (Q N)

namespace PhysicsDerivedQFamily

/-- The family reports the Wilson-style action value certified by its extractor. -/
theorem gap_value_eq_wilson_action (P : PhysicsDerivedQFamily) (N : ℕ) :
    (P.Q N).gap_value =
      Z3Ternary.sTop (P.Q N).links (P.action_witness N).vacuum_config
        (P.action_witness N).excited_config :=
  GaugeActionGapWitness.gap_value_eq_wilson_action (P.action_witness N)

end PhysicsDerivedQFamily

/--
Projected-gap dominance route for a physics-derived `Q`: the Wilson-style action
realizing each finite gap dominates the checked finite projected Hamiltonian gap.
-/
structure PhysicsDerivedQFiniteProjectionDominance
    (P : PhysicsDerivedQFamily) where
  projected_gap_le_wilson_action :
    ∀ N, finiteProjectedGapCertificate.gap ≤
      Z3Ternary.sTop (P.Q N).links (P.action_witness N).vacuum_config
        (P.action_witness N).excited_config

namespace PhysicsDerivedQFiniteProjectionDominance

variable {P : PhysicsDerivedQFamily}

/-- A physics-derived projected-gap dominance certificate closes the generic A1 route. -/
def toA1FiniteProjectionDominance
    (D : PhysicsDerivedQFiniteProjectionDominance P) :
    A1FiniteProjectionDominance P.Q where
  gap_value_dominates_projected_gap := fun N => by
    rw [P.gap_value_eq_wilson_action N]
    exact D.projected_gap_le_wilson_action N

/-- The endpoint-ready A1 object obtained from a physics-derived dominance certificate. -/
def toA1PrimeAtProjectedGap
    (D : PhysicsDerivedQFiniteProjectionDominance P) :
    A1PrimeMethodologyObligations P.Q :=
  D.toA1FiniteProjectionDominance.toA1PrimeAtProjectedGap

end PhysicsDerivedQFiniteProjectionDominance

/--
Exact projected-gap route for a physics-derived `Q`: the Wilson-style action
realizing each finite gap is exactly the checked finite projected Hamiltonian gap.
-/
structure PhysicsDerivedQProjectedGapValueFamily
    (P : PhysicsDerivedQFamily) where
  wilson_action_eq_projected_gap :
    ∀ N,
      Z3Ternary.sTop (P.Q N).links (P.action_witness N).vacuum_config
          (P.action_witness N).excited_config = finiteProjectedGapCertificate.gap

namespace PhysicsDerivedQProjectedGapValueFamily

variable {P : PhysicsDerivedQFamily}

/-- Exact action-gap reporting is the projected-gap value route for the underlying `Q`. -/
def toA1ProjectedGapValueFamily
    (E : PhysicsDerivedQProjectedGapValueFamily P) :
    A1ProjectedGapValueFamily P.Q where
  gap_value_eq_projected_gap := fun N => by
    rw [P.gap_value_eq_wilson_action N]
    exact E.wilson_action_eq_projected_gap N

/-- Exact action-gap reporting implies physics-derived projected-gap dominance. -/
def toFiniteProjectionDominance
    (E : PhysicsDerivedQProjectedGapValueFamily P) :
    PhysicsDerivedQFiniteProjectionDominance P where
  projected_gap_le_wilson_action := fun N =>
    le_of_eq (E.wilson_action_eq_projected_gap N).symm

/-- Exact action-gap reporting gives the endpoint-ready projected-gap A1 object. -/
def toA1PrimeAtProjectedGap
    (E : PhysicsDerivedQProjectedGapValueFamily P) :
    A1PrimeMethodologyObligations P.Q :=
  E.toA1ProjectedGapValueFamily.toA1PrimeAtProjectedGap

end PhysicsDerivedQProjectedGapValueFamily

/--
Named production frontier: once the extractor proves Wilson-action dominance,
the existing A1 finite-projection route is closed.
-/
def physicsDerivedQ_satisfies_A1FiniteProjectionDominance
    (P : PhysicsDerivedQFamily)
    (D : PhysicsDerivedQFiniteProjectionDominance P) :
    A1FiniteProjectionDominance P.Q :=
  D.toA1FiniteProjectionDominance

/--
Stronger named production frontier: exact Wilson-action reporting closes the
existing projected-gap value route.
-/
def physicsDerivedQ_satisfies_A1ProjectedGapValueFamily
    (P : PhysicsDerivedQFamily)
    (E : PhysicsDerivedQProjectedGapValueFamily P) :
    A1ProjectedGapValueFamily P.Q :=
  E.toA1ProjectedGapValueFamily

end MassGapBMethodology

namespace MassGapBForwardChain
namespace EndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

/-- Feed endpoint inputs from a physics-derived `Q` once projected-gap dominance is proved. -/
def ofPhysicsDerivedQ
    (R : BackwardReconstructionSeam)
    (P : MassGapBMethodology.PhysicsDerivedQFamily)
    (D : MassGapBMethodology.PhysicsDerivedQFiniteProjectionDominance P)
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G R.lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      R.lift.uniform_spectral_bound.inherited_gap)
    (psi₁ : qft.hilbertSpace)
    (psi₂ : qft.hilbertSpace)
    (states_distinct : psi₁ ≠ psi₂)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    EndpointInputs G :=
  ofProjectedGapA1 R P.Q D.toA1FiniteProjectionDominance qft alignment
    spectral_port psi₁ psi₂ states_distinct mass_bound mass_bound_pos
    mass_bound_dominates

@[simp] theorem ofPhysicsDerivedQ_Q
    (R : BackwardReconstructionSeam)
    (P : MassGapBMethodology.PhysicsDerivedQFamily)
    (D : MassGapBMethodology.PhysicsDerivedQFiniteProjectionDominance P)
    (qft : QuantumYangMillsTheory G)
    (alignment : ContinuumQFTQuadraticAlignment G R.lift qft)
    (spectral_port : SpectralExclusionPortSurface G qft
      R.lift.uniform_spectral_bound.inherited_gap)
    (psi₁ : qft.hilbertSpace)
    (psi₂ : qft.hilbertSpace)
    (states_distinct : psi₁ ≠ psi₂)
    (mass_bound : ℝ)
    (mass_bound_pos : 0 < mass_bound)
    (mass_bound_dominates :
      ∀ Delta : ℝ, HasMassGapSpectrum G qft Delta → Delta ≤ mass_bound) :
    (ofPhysicsDerivedQ R P D qft alignment spectral_port psi₁ psi₂ states_distinct
        mass_bound mass_bound_pos mass_bound_dominates).Q = P.Q :=
  rfl

end EndpointInputs
end MassGapBForwardChain

namespace QuantumYangMillsTheoryAxioms

variable {G : Type} [CompactSimpleGaugeGroup G]
variable {R : BackwardReconstructionSeam}

/-- Feed Branch-B data through a physics-derived `Q` dominance certificate. -/
def toEndpointInputsOfPhysicsDerivedQ
    (B : QuantumYangMillsTheoryAxioms G R)
    (P : MassGapBMethodology.PhysicsDerivedQFamily)
    (D : MassGapBMethodology.PhysicsDerivedQFiniteProjectionDominance P) :
    MassGapBForwardChain.EndpointInputs G :=
  B.toEndpointInputsOfProjectedGap P.Q D.toA1FiniteProjectionDominance

@[simp] theorem toEndpointInputsOfPhysicsDerivedQ_qft
    (B : QuantumYangMillsTheoryAxioms G R)
    (P : MassGapBMethodology.PhysicsDerivedQFamily)
    (D : MassGapBMethodology.PhysicsDerivedQFiniteProjectionDominance P) :
    (B.toEndpointInputsOfPhysicsDerivedQ P D).qft = B.qft :=
  rfl

end QuantumYangMillsTheoryAxioms

end