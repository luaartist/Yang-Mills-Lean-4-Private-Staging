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

/-- Quotient-torus action induced by swapping entries `0` and `1`. -/
def weylSwap01Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (q.2, q.1)

/-- Quotient-torus action induced by swapping entries `1` and `2`. -/
def weylSwap12Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (q.1, -(q.1 + q.2))

/-- Quotient-torus action induced by swapping entries `0` and `2`. -/
def weylSwap02Torus (q : AddCircleTorus2) : AddCircleTorus2 :=
  (-(q.1 + q.2), q.2)

@[simp] theorem toAddCircleTorus2_weylSwap01Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylSwap01Angle theta) = weylSwap01Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylSwap01Angle, weylSwap01Torus]

@[simp] theorem toAddCircleTorus2_weylSwap12Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylSwap12Angle theta) = weylSwap12Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylSwap12Angle, weylSwap12Torus]

@[simp] theorem toAddCircleTorus2_weylSwap02Angle (theta : TorusAngle) :
    toAddCircleTorus2 (weylSwap02Angle theta) = weylSwap02Torus (toAddCircleTorus2 theta) := by
  ext <;> simp [toAddCircleTorus2, weylSwap02Angle, weylSwap02Torus]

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

end SU3