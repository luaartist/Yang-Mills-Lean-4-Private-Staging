import Tier2HardenedBridge
import TorusPrimitives
import BridgeToClay

open BigOperators MillenniumYangMills MillenniumYangMillsDefs

noncomputable section

namespace MassGapB4DVortex

/-!
# Mass-Gap-B 4D Kappa-Vortex Bridge

This file records the new geometric insight without overclaiming it.  The
proved part is finite and structural: the 729 flavor index, the 4D hypercube
vertex count, and basic shell containment lemmas.  The analytic/physical part
is intentionally carried as data: kappa-synchronous vortex formation, OS-shell
reach, torus-derived inner vacuum geometry, gravitational non-emptiness, and
the reverse 457 meson alignment.
-/








/-- A kappa-speed profile for all 729 flavors. -/
structure KappaSpeedProfile where
  kappa : ℝ
  kappa_pos : 0 < kappa
  speed : Flavor729 → ℝ
  all_flavors_at_kappa : ∀ f, speed f = kappa

namespace KappaSpeedProfile

theorem first_flavor_at_kappa (P : KappaSpeedProfile) :
    P.speed 0 = P.kappa :=
  P.all_flavors_at_kappa 0

end KappaSpeedProfile

/--
The vortex is data, not a theorem: all flavors run at kappa speed, the
circulation is nonzero, and the phase data live inside the 4D OS shell.
-/
structure KappaVortexWitness extends KappaSpeedProfile where
  phase : Flavor729 → FourPoint
  circulation : ℝ
  circulation_ne_zero : circulation ≠ 0
  osShell : OSShell4D
  phase_inside_shell : ∀ f, insideNaturalSphere osShell.radius (phase f)

namespace KappaVortexWitness

theorem all_running_at_kappa (V : KappaVortexWitness) :
    ∀ f, V.speed f = V.kappa :=
  V.all_flavors_at_kappa

theorem reaches_os_boundary (V : KappaVortexWitness) :
    ∃ f, onNaturalSphere V.osShell.radius (V.osShell.flavorEmbedding f) :=
  V.osShell.boundary_flavor

theorem nontrivial_circulation (V : KappaVortexWitness) :
    V.circulation ≠ 0 :=
  V.circulation_ne_zero

end KappaVortexWitness

/-- A moving 4D hypercube constrained by the same OS shell. -/
structure HypercubeMotion4D (shell : OSShell4D) where
  position : ℝ → HypercubeVertex4D → FourPoint
  vertices_inside_shell : ∀ t v, insideNaturalSphere shell.radius (position t v)
  nonstatic_motion : ∃ t₁ t₂ v,
    t₁ ≠ t₂ ∧ position t₁ v ≠ position t₂ v

namespace HypercubeMotion4D

theorem has_motion {shell : OSShell4D} (M : HypercubeMotion4D shell) :
    ∃ t₁ t₂ v, t₁ ≠ t₂ ∧ M.position t₁ v ≠ M.position t₂ v :=
  M.nonstatic_motion

end HypercubeMotion4D

/-- The observed 457 MeV scale, written dimensionlessly as GeV. -/
def meson457GeV : ℝ :=
  (457 : ℝ) / 1000

theorem meson457GeV_pos : 0 < meson457GeV := by
  norm_num [meson457GeV]

/--
The reverse alignment is the unit-conversion obligation between the observed
457 scale and the Mass-Gap-B harmonic gap constant.  This is where the user's
"457 is reverse from my theory" datum is stored without silently assuming the
units are already aligned.
-/
structure ReverseMeson457Alignment where
  unitScale : ℝ
  unitScale_pos : 0 < unitScale
  reverseGap : ℝ
  reverseGap_eq_scaled457 : reverseGap = unitScale * meson457GeV
  methodologyGap_eq_reverseGap :
    MassGapBMethodology.HarmonicRedshift.deltaObservableR = reverseGap

namespace ReverseMeson457Alignment

theorem reverseGap_pos (A : ReverseMeson457Alignment) : 0 < A.reverseGap := by
  rw [A.reverseGap_eq_scaled457]
  exact mul_pos A.unitScale_pos meson457GeV_pos

theorem methodologyGap_pos (A : ReverseMeson457Alignment) :
    0 < MassGapBMethodology.HarmonicRedshift.deltaObservableR := by
  rw [A.methodologyGap_eq_reverseGap]
  exact A.reverseGap_pos

end ReverseMeson457Alignment

/-- The complete 4D vortex package extracted from the current visual/theory insight. -/
structure Vortex4DPackage where
  vortex : KappaVortexWitness
  motion : HypercubeMotion4D vortex.osShell
  innerTorus : InnerVacuumTorus vortex.osShell
  reverse457 : ReverseMeson457Alignment

namespace Vortex4DPackage

theorem shell_reached (P : Vortex4DPackage) :
    ∃ f, onNaturalSphere P.vortex.osShell.radius
      (P.vortex.osShell.flavorEmbedding f) :=
  P.vortex.reaches_os_boundary

theorem all_flavors_run_at_kappa (P : Vortex4DPackage) :
    ∀ f, P.vortex.speed f = P.vortex.kappa :=
  P.vortex.all_running_at_kappa

theorem torus_vacuum_not_empty (P : Vortex4DPackage) :
    ∃ x, P.innerTorus.gravitationalField x ≠ 0 :=
  P.innerTorus.vacuum_not_empty

theorem reverse_gap_positive (P : Vortex4DPackage) :
    0 < P.reverse457.reverseGap :=
  P.reverse457.reverseGap_pos

end Vortex4DPackage

/-- Methodology entry for the new 4D hypercube/vortex layer. -/
def layer10KappaVortexEntry : MassGapBMethodology.MethodologyEntry where
  sourceLayer := "User 4D hypercube / kappa-vortex observation, 2026-05-12"
  status := .namedAnalyticObligation
  leanSurface := "MassGapB4DVortex.Vortex4DPackage"
  caveat := "Finite counts are proved; vortex dynamics, OS-shell reach, torus vacuum, and unit alignment remain supplied data."

/--
Endpoint wrapper: a hardened endpoint plus a 4D vortex package whose reverse
gap is explicitly identified with the endpoint's inherited spectral gap.
-/
structure VortexHardenedEndpointInputs (G : Type) [CompactSimpleGaugeGroup G] where
  hardened : Tier2HardenedBridge.HardenedEndpointInputs G
  vortexPackage : Vortex4DPackage
  reverse_gap_matches_endpoint :
    vortexPackage.reverse457.reverseGap =
      hardened.base.lift.uniform_spectral_bound.inherited_gap

namespace VortexHardenedEndpointInputs

variable {G : Type} [CompactSimpleGaugeGroup G]

theorem proves_core_endpoint (I : VortexHardenedEndpointInputs G) :
    CoreYangMillsExistenceAndMassGap G :=
  I.hardened.proves_core_endpoint

theorem proves_target (I : VortexHardenedEndpointInputs G) :
    YangMillsExistenceAndMassGap G :=
  I.hardened.proves_target

theorem endpoint_gap_eq_reverse457 (I : VortexHardenedEndpointInputs G) :
    I.hardened.base.lift.uniform_spectral_bound.inherited_gap =
      I.vortexPackage.reverse457.reverseGap := by
  exact I.reverse_gap_matches_endpoint.symm

theorem endpoint_gap_positive (I : VortexHardenedEndpointInputs G) :
    0 < I.hardened.base.lift.uniform_spectral_bound.inherited_gap := by
  rw [endpoint_gap_eq_reverse457 I]
  exact I.vortexPackage.reverse_gap_positive

end VortexHardenedEndpointInputs

end MassGapB4DVortex
