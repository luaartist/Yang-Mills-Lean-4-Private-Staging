import SU3
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section

/-!
# SU(3) Topological Group Surface

This module supplies the measurable/Borel/topological-group class surface for
the concrete local carrier
`SU3 = Matrix.specialUnitaryGroup (Fin 3) ℂ`.
-/

/-- Use the Borel σ-algebra induced by the existing subtype topology on SU(3). -/
noncomputable instance : MeasurableSpace SU3 :=
  borel SU3

/-- The measurable space on SU(3) is definitionally the Borel σ-algebra. -/
noncomputable instance : BorelSpace SU3 :=
  ⟨rfl⟩

/-- Multiplication on SU(3) is continuous because coercion to matrices is
inducing and matrix multiplication is continuous. -/
theorem SU3.continuous_mul : Continuous fun p : SU3 × SU3 => p.1 * p.2 := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun p : SU3 × SU3 =>
    ((p.1 * p.2 : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
  simpa using ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd))

/-- Inversion on SU(3) is continuous because it is implemented by matrix
conjugate-transpose on the subtype. -/
theorem SU3.continuous_inv : Continuous fun A : SU3 => A⁻¹ := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun A : SU3 =>
    ((A⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
  simpa using continuous_subtype_val.matrix_conjTranspose

/-- The concrete SU(3) carrier is a topological group. -/
instance : IsTopologicalGroup SU3 where
  continuous_mul := SU3.continuous_mul
  continuous_inv := SU3.continuous_inv
