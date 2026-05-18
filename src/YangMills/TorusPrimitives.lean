import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open BigOperators

noncomputable section

namespace MassGapB4DVortex

/-- The Mass-Gap-B flavor index used by the existing finite model. -/
abbrev Flavor729 := Fin 729

/-- A minimal coordinate model for the 4D OS shell geometry. -/
abbrev FourPoint := Fin 4 → ℝ

/-- The 16-vertex combinatorial 4D hypercube. -/
abbrev HypercubeVertex4D := Fin 4 → Fin 2

/-- Two angular coordinates for the inner torus chart. -/
abbrev TorusAngle := Fin 2 → ℝ

/-- The finite flavor count is exactly the 729-sector count. -/
theorem flavor_cardinality : Fintype.card Flavor729 = 729 := by
  simp [Flavor729]

/-- The moving 4D hypercube has 16 vertices before any dynamics are attached. -/
theorem hypercube4D_vertex_cardinality : Fintype.card HypercubeVertex4D = 16 := 
by
  rfl

/-- Squared Euclidean radius in the explicit four-coordinate shell model. -/
def sqNorm4 (x : FourPoint) : ℝ :=
  ∑ i : Fin 4, x i ^ 2

/-- Closed natural-sphere shell bound. -/
def insideNaturalSphere (radius : ℝ) (x : FourPoint) : Prop :=
  sqNorm4 x ≤ radius ^ 2

/-- Boundary of the natural-sphere shell. -/
def onNaturalSphere (radius : ℝ) (x : FourPoint) : Prop :=
  sqNorm4 x = radius ^ 2

theorem onNaturalSphere.inside {radius : ℝ} {x : FourPoint} (h : onNaturalSphere radius x) : insideNaturalSphere radius x := by
  unfold onNaturalSphere at h
  unfold insideNaturalSphere
  linarith

/-- A concrete representation of points existing on an Osterwalder-Schrader evaluation shell. -/
structure OSShell4D where
  radius : ℝ
  radius_pos : 0 < radius
  flavorEmbedding : Flavor729 → FourPoint
  flavor_inside_shell : ∀ f, insideNaturalSphere radius (flavorEmbedding f)
  boundary_flavor : ∃ f, onNaturalSphere radius (flavorEmbedding f)

namespace OSShell4D

theorem boundary_is_inside (S : OSShell4D) :
    ∃ f, insideNaturalSphere S.radius (S.flavorEmbedding f) := by
  rcases S.boundary_flavor with ⟨f, hf⟩
  exact ⟨f, hf.inside⟩

end OSShell4D

structure InnerVacuumTorus (shell : OSShell4D) where
  majorRadius : ℝ
  minorRadius : ℝ
  majorRadius_pos : 0 < majorRadius
  minorRadius_pos : 0 < minorRadius
  minor_lt_major : minorRadius < majorRadius
  chart : TorusAngle → FourPoint
  chart_inside_shell : ∀ theta, insideNaturalSphere shell.radius (chart theta)
  flatVacuumChart : TorusAngle → FourPoint
  gravitationalField : FourPoint → ℝ
  gravitational_nonempty : ∃ x, gravitationalField x ≠ 0

namespace InnerVacuumTorus

theorem vacuum_not_empty {shell : OSShell4D} (T : InnerVacuumTorus shell) :
    ∃ x, T.gravitationalField x ≠ 0 :=
  T.gravitational_nonempty

theorem major_radius_positive {shell : OSShell4D} (T : InnerVacuumTorus shell) :
    0 < T.majorRadius :=
  T.majorRadius_pos

end InnerVacuumTorus

end MassGapB4DVortex
