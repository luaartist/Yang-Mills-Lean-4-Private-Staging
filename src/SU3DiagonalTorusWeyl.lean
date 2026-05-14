import SU3DiagonalTorus
import TorusAddCircleBridge

open Matrix
open MassGapB4DVortex

noncomputable section

namespace SU3

/-!
# Weyl Witnesses For The Diagonal SU(3) Torus

This file packages the Weyl-group generators on the diagonal maximal torus in a
way that is compatible with both the raw two-angle chart and the quotient torus
`AddCircleTorus2`.

The key point is that the Weyl action is represented by permutations of the
three diagonal entries, while the induced action on the two torus coordinates is
an explicit linear action. For the transposition `(0 1)` this is a literal
coordinate swap; for `(1 2)` and `(0 2)` it is not merely a coordinate swap.
-/

/-- Swap the first two diagonal entries. -/
def weylSwap01Perm : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Swap the last two diagonal entries. -/
def weylSwap12Perm : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Swap the first and last diagonal entries. -/
def weylSwap02Perm : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/--
The six-element Weyl surface for the diagonal maximal torus of `SU(3)`.

This is the finite `S₃` data carried explicitly in the current project: identity,
the three transpositions, and the two 3-cycles.
-/
inductive WeylS3
  | id
  | swap01
  | swap12
  | swap02
  | cycle012
  | cycle021
  deriving DecidableEq, Repr

/-- The underlying permutation of diagonal entries for a Weyl element. -/
def WeylS3.perm : WeylS3 → Equiv.Perm (Fin 3)
  | .id => Equiv.refl _
  | .swap01 => weylSwap01Perm
  | .swap12 => weylSwap12Perm
  | .swap02 => weylSwap02Perm
  | .cycle012 => ⟨fun
      | 0 => 1
      | 1 => 2
      | 2 => 0,
    fun
      | 0 => 2
      | 1 => 0
      | 2 => 1,
    by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
  | .cycle021 => ⟨fun
      | 0 => 2
      | 1 => 0
      | 2 => 1,
    fun
      | 0 => 1
      | 1 => 2
      | 2 => 0,
    by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

/-- Weyl action on raw torus coordinates induced by swapping entries `0` and `1`. -/
def weylSwap01Angle (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => theta 1
  | 1 => theta 0

/-- Weyl action on raw torus coordinates induced by swapping entries `1` and `2`. -/
def weylSwap12Angle (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => theta 0
  | 1 => -(theta 0 + theta 1)

/-- Weyl action on raw torus coordinates induced by swapping entries `0` and `2`. -/
def weylSwap02Angle (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => -(theta 0 + theta 1)
  | 1 => theta 1

/-- Weyl action on raw torus coordinates induced by the 3-cycle `(0 1 2)`. -/
def weylCycle012Angle (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => theta 1
  | 1 => -(theta 0 + theta 1)

/-- Weyl action on raw torus coordinates induced by the 3-cycle `(0 2 1)`. -/
def weylCycle021Angle (theta : TorusAngle) : TorusAngle :=
  fun
  | 0 => -(theta 0 + theta 1)
  | 1 => theta 0

/-- Uniform raw torus action for the explicit Weyl surface. -/
def WeylS3.onAngle : WeylS3 → TorusAngle → TorusAngle
  | .id => fun theta => theta
  | .swap01 => weylSwap01Angle
  | .swap12 => weylSwap12Angle
  | .swap02 => weylSwap02Angle
  | .cycle012 => weylCycle012Angle
  | .cycle021 => weylCycle021Angle

/-- Quotient-torus action induced by swapping entries `0` and `1`. -/
def weylSwap01Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (q.2, q.1)

/-- Quotient-torus action induced by swapping entries `1` and `2`. -/
def weylSwap12Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (q.1, -(q.1 + q.2))

/-- Quotient-torus action induced by swapping entries `0` and `2`. -/
def weylSwap02Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (-(q.1 + q.2), q.2)

/-- Quotient-torus action induced by the 3-cycle `(0 1 2)`. -/
def weylCycle012Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (q.2, -(q.1 + q.2))

/-- Quotient-torus action induced by the 3-cycle `(0 2 1)`. -/
def weylCycle021Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (-(q.1 + q.2), q.1)

/-- Uniform quotient-torus action for the explicit Weyl surface. -/
def WeylS3.onTorus : WeylS3 → AddCircleTorus2 → AddCircleTorus2
  | .id => fun q => q
  | .swap01 => weylSwap01Torus
  | .swap12 => weylSwap12Torus
  | .swap02 => weylSwap02Torus
  | .cycle012 => weylCycle012Torus
  | .cycle021 => weylCycle021Torus

@[simp] theorem toAddCircleTorus2_weylCycle012Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylCycle012Angle theta) = weylCycle012Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylCycle012Angle, weylCycle012Torus]

@[simp] theorem toAddCircleTorus2_weylCycle021Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylCycle021Angle theta) = weylCycle021Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylCycle021Angle, weylCycle021Torus]

@[simp] theorem toAddCircleTorus2_weyl_id (theta : TorusAngle) :
    toAddCircleTorus2 ((WeylS3.id).onAngle theta) = (WeylS3.id).onTorus (toAddCircleTorus2 theta) := by
  simp [WeylS3.onAngle, WeylS3.onTorus]

@[simp] theorem toAddCircleTorus2_weylSwap01Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylSwap01Angle theta) = weylSwap01Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylSwap01Angle, weylSwap01Torus]

@[simp] theorem toAddCircleTorus2_weylSwap12Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylSwap12Angle theta) = weylSwap12Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylSwap12Angle, weylSwap12Torus]

@[simp] theorem toAddCircleTorus2_weylSwap02Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylSwap02Angle theta) = weylSwap02Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylSwap02Angle, weylSwap02Torus]

/-- Uniform quotient-torus compatibility for the six-element Weyl surface. -/
theorem toAddCircleTorus2_weylS3_onAngle (w : WeylS3) (theta : TorusAngle) :
    toAddCircleTorus2 (w.onAngle theta) = w.onTorus (toAddCircleTorus2 theta) := by
  cases w <;> simp [WeylS3.onAngle, WeylS3.onTorus]

theorem diagonalTorusMatrix_submatrix_weylSwap01 (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix weylSwap01Perm weylSwap01Perm =
      diagonalTorusMatrix (weylSwap01Angle theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTorusMatrix, weylSwap01Perm, weylSwap01Angle, Equiv.swap_apply_def]
  · congr 1
    ring

theorem diagonalTorusMatrix_submatrix_weylSwap12 (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix weylSwap12Perm weylSwap12Perm =
      diagonalTorusMatrix (weylSwap12Angle theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTorusMatrix, weylSwap12Perm, weylSwap12Angle, Equiv.swap_apply_def]

theorem diagonalTorusMatrix_submatrix_weylSwap02 (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix weylSwap02Perm weylSwap02Perm =
      diagonalTorusMatrix (weylSwap02Angle theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTorusMatrix, weylSwap02Perm, weylSwap02Angle, Equiv.swap_apply_def]

theorem diagonalTorusMatrix_submatrix_weylCycle012 (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix (WeylS3.perm .cycle012) (WeylS3.perm .cycle012) =
      diagonalTorusMatrix (weylCycle012Angle theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTorusMatrix, WeylS3.perm, weylCycle012Angle]

theorem diagonalTorusMatrix_submatrix_weylCycle021 (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix (WeylS3.perm .cycle021) (WeylS3.perm .cycle021) =
      diagonalTorusMatrix (weylCycle021Angle theta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTorusMatrix, WeylS3.perm, weylCycle021Angle]

theorem diagonalTorusMatrix_weylSwap01_conjugacy_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylSwap01Angle theta) := by
  exact ⟨weylSwap01Perm, diagonalTorusMatrix_submatrix_weylSwap01 theta⟩

theorem diagonalTorusMatrix_weylSwap12_conjugacy_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylSwap12Angle theta) := by
  exact ⟨weylSwap12Perm, diagonalTorusMatrix_submatrix_weylSwap12 theta⟩

theorem diagonalTorusMatrix_weylSwap02_conjugacy_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylSwap02Angle theta) := by
  exact ⟨weylSwap02Perm, diagonalTorusMatrix_submatrix_weylSwap02 theta⟩

theorem diagonalTorusMatrix_weylCycle012_conjugacy_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylCycle012Angle theta) := by
  exact ⟨WeylS3.perm .cycle012, diagonalTorusMatrix_submatrix_weylCycle012 theta⟩

theorem diagonalTorusMatrix_weylCycle021_conjugacy_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylCycle021Angle theta) := by
  exact ⟨WeylS3.perm .cycle021, diagonalTorusMatrix_submatrix_weylCycle021 theta⟩

/-- Uniform diagonal-entry permutation witness for the six-element Weyl surface. -/
theorem diagonalTorusMatrix_weylS3_witness (w : WeylS3) (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix (w.perm) (w.perm) = diagonalTorusMatrix (w.onAngle theta) := by
  cases w
  · ext i j
    rfl
  · exact diagonalTorusMatrix_submatrix_weylSwap01 theta
  · exact diagonalTorusMatrix_submatrix_weylSwap12 theta
  · exact diagonalTorusMatrix_submatrix_weylSwap02 theta
  · exact diagonalTorusMatrix_submatrix_weylCycle012 theta
  · exact diagonalTorusMatrix_submatrix_weylCycle021 theta

/--
Step 2 packaged for the `(0 1)` Weyl generator: the same raw two-angle parameter
controls both the diagonal-entry permutation witness and the quotient-torus action.

This is the precise point where Step 1 matters: after descending to
`AddCircleTorus2`, the torus-side action and the diagonal-matrix-side witness now
live over the same typed object.
-/
theorem weylSwap01_shared_parameter_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylSwap01Angle theta) ∧
      toAddCircleTorus2 (weylSwap01Angle theta) = weylSwap01Torus (toAddCircleTorus2 theta) := by
  refine ⟨weylSwap01Perm, diagonalTorusMatrix_submatrix_weylSwap01 theta, ?_⟩
  exact toAddCircleTorus2_weylSwap01Angle theta

/--
Step 2 packaged for the `(1 2)` Weyl generator. The diagonal-entry permutation is
still a genuine `Equiv.Perm (Fin 3)`, while the induced action on
`AddCircleTorus2` is the explicit linear torus action `q ↦ (q.1, -(q.1 + q.2))`.
-/
theorem weylSwap12_shared_parameter_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (diagonalTorusMatrix theta).submatrix σ σ = diagonalTorusMatrix (weylSwap12Angle theta) ∧
      toAddCircleTorus2 (weylSwap12Angle theta) = weylSwap12Torus (toAddCircleTorus2 theta) := by
  refine ⟨weylSwap12Perm, diagonalTorusMatrix_submatrix_weylSwap12 theta, ?_⟩
  exact toAddCircleTorus2_weylSwap12Angle theta

/-- The descended torus chart is compatible with the `(0 1)` Weyl action. -/
theorem descendedStandardTorusChart_weylSwap01
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    descendedStandardTorusChart majorRadius minorRadius
        (weylSwap01Torus (toAddCircleTorus2 theta)) =
      standardTorusChart majorRadius minorRadius (weylSwap01Angle theta) := by
  rw [← toAddCircleTorus2_weylSwap01Angle]
  exact descendedStandardTorusChart_toAddCircleTorus2 majorRadius minorRadius (weylSwap01Angle theta)

/-- The descended torus chart is compatible with the `(1 2)` Weyl action. -/
theorem descendedStandardTorusChart_weylSwap12
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    descendedStandardTorusChart majorRadius minorRadius
        (weylSwap12Torus (toAddCircleTorus2 theta)) =
      standardTorusChart majorRadius minorRadius (weylSwap12Angle theta) := by
  rw [← toAddCircleTorus2_weylSwap12Angle]
  exact descendedStandardTorusChart_toAddCircleTorus2 majorRadius minorRadius (weylSwap12Angle theta)

/-- The descended torus chart is compatible with the `(0 2)` Weyl action. -/
theorem descendedStandardTorusChart_weylSwap02
    (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    descendedStandardTorusChart majorRadius minorRadius
        (weylSwap02Torus (toAddCircleTorus2 theta)) =
      standardTorusChart majorRadius minorRadius (weylSwap02Angle theta) := by
  rw [← toAddCircleTorus2_weylSwap02Angle]
  exact descendedStandardTorusChart_toAddCircleTorus2 majorRadius minorRadius (weylSwap02Angle theta)

/-- Uniform descended-chart compatibility for the six-element Weyl surface. -/
theorem descendedStandardTorusChart_weylS3
    (majorRadius minorRadius : ℝ) (w : WeylS3) (theta : TorusAngle) :
    descendedStandardTorusChart majorRadius minorRadius (w.onTorus (toAddCircleTorus2 theta)) =
      standardTorusChart majorRadius minorRadius (w.onAngle theta) := by
  rw [← toAddCircleTorus2_weylS3_onAngle]
  exact descendedStandardTorusChart_toAddCircleTorus2 majorRadius minorRadius (w.onAngle theta)

/--
Bundled explicit Weyl surface: one finite Weyl element controls the diagonal-entry
permutation witness, the raw torus action, the quotient-torus action, and the
descended-chart compatibility all at once.
-/
theorem weylS3_shared_surface (w : WeylS3) (majorRadius minorRadius : ℝ) (theta : TorusAngle) :
    (diagonalTorusMatrix theta).submatrix (w.perm) (w.perm) = diagonalTorusMatrix (w.onAngle theta) ∧
      toAddCircleTorus2 (w.onAngle theta) = w.onTorus (toAddCircleTorus2 theta) ∧
      descendedStandardTorusChart majorRadius minorRadius (w.onTorus (toAddCircleTorus2 theta)) =
        standardTorusChart majorRadius minorRadius (w.onAngle theta) := by
  exact ⟨diagonalTorusMatrix_weylS3_witness w theta,
    toAddCircleTorus2_weylS3_onAngle w theta,
    descendedStandardTorusChart_weylS3 majorRadius minorRadius w theta⟩

end SU3