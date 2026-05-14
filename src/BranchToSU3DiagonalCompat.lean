import SU3DiagonalTorusWeyl
import TorusBranchInvariant

open Matrix
open MassGapB4DVortex
open TorusBranchInvariant

noncomputable section

/-!
# Branch To SU(3) Diagonal Compatibility

This file records the first honest compatibility layer between the torus branch
operations and the diagonal maximal torus decoder in `SU(3)`.

At this stage we keep two surfaces separate.

1. The branch-generated angle transforms still land in the same diagonal torus
  family, and therefore inherit unitarity, determinant-one, and
  norm-preservation.
2. The genuine Weyl generators on the diagonal torus are packaged explicitly in
  `SU3DiagonalTorusWeyl`, where the permutation witness on diagonal entries is
  separated from the induced action on the two torus coordinates.

We do not identify the current `verticalBranch` and `horizontalBranch` maps with
Weyl-group permutations.
-/

namespace BranchToSU3DiagonalCompat

/-- The vertical branch transform still decodes to a diagonal-torus matrix. -/
theorem diagonalTorusMatrix_verticalBranch_in_family (theta : TorusAngle) :
    ∃ theta' : TorusAngle,
      SU3.diagonalTorusMatrix (verticalBranch theta) = SU3.diagonalTorusMatrix theta' := by
  exact ⟨verticalBranch theta, rfl⟩

/-- The horizontal branch transform still decodes to a diagonal-torus matrix. -/
theorem diagonalTorusMatrix_horizontalBranch_in_family (theta : TorusAngle) :
    ∃ theta' : TorusAngle,
      SU3.diagonalTorusMatrix (horizontalBranch theta) = SU3.diagonalTorusMatrix theta' := by
  exact ⟨horizontalBranch theta, rfl⟩

theorem diagonalTorusMatrix_verticalBranch_mem_unitaryGroup (theta : TorusAngle) :
    SU3.diagonalTorusMatrix (verticalBranch theta) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  exact SU3.diagonalTorusMatrix_mem_unitaryGroup (verticalBranch theta)

theorem diagonalTorusMatrix_horizontalBranch_mem_unitaryGroup (theta : TorusAngle) :
    SU3.diagonalTorusMatrix (horizontalBranch theta) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  exact SU3.diagonalTorusMatrix_mem_unitaryGroup (horizontalBranch theta)

theorem diagonalTorusMatrix_verticalBranch_det (theta : TorusAngle) :
    (SU3.diagonalTorusMatrix (verticalBranch theta)).det = 1 := by
  exact SU3.diagonalTorusMatrix_det (verticalBranch theta)

theorem diagonalTorusMatrix_horizontalBranch_det (theta : TorusAngle) :
    (SU3.diagonalTorusMatrix (horizontalBranch theta)).det = 1 := by
  exact SU3.diagonalTorusMatrix_det (horizontalBranch theta)

theorem diagonalTorus_verticalBranch_norm_preserving
    (theta : TorusAngle) (ψ : EuclideanSpace ℂ (Fin 3)) :
    ‖SU3.fundamentalComplexLinearIsometryEquiv (SU3.diagonalTorus (verticalBranch theta)) ψ‖ = ‖ψ‖ := by
  exact SU3.diagonalTorus_norm_preserving (verticalBranch theta) ψ

theorem diagonalTorus_horizontalBranch_norm_preserving
    (theta : TorusAngle) (ψ : EuclideanSpace ℂ (Fin 3)) :
    ‖SU3.fundamentalComplexLinearIsometryEquiv (SU3.diagonalTorus (horizontalBranch theta)) ψ‖ = ‖ψ‖ := by
  exact SU3.diagonalTorus_norm_preserving (horizontalBranch theta) ψ

/-- Explicit Weyl witness for swapping the first two diagonal entries. -/
theorem diagonalTorusMatrix_weylSwap01_has_perm_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (SU3.diagonalTorusMatrix theta).submatrix σ σ =
        SU3.diagonalTorusMatrix (SU3.weylSwap01Angle theta) := by
  exact SU3.diagonalTorusMatrix_weylSwap01_conjugacy_witness theta

/-- Explicit Weyl witness for swapping the last two diagonal entries. -/
theorem diagonalTorusMatrix_weylSwap12_has_perm_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (SU3.diagonalTorusMatrix theta).submatrix σ σ =
        SU3.diagonalTorusMatrix (SU3.weylSwap12Angle theta) := by
  exact SU3.diagonalTorusMatrix_weylSwap12_conjugacy_witness theta

/-- The quotient-torus coordinates transform compatibly with the `(0 1)` Weyl generator. -/
theorem toAddCircleTorus2_weylSwap01Angle (theta : TorusAngle) :
    toAddCircleTorus2 (SU3.weylSwap01Angle theta) =
      SU3.weylSwap01Torus (toAddCircleTorus2 theta) := by
  exact SU3.toAddCircleTorus2_weylSwap01Angle theta

/-- The quotient-torus coordinates transform compatibly with the `(1 2)` Weyl generator. -/
theorem toAddCircleTorus2_weylSwap12Angle (theta : TorusAngle) :
    toAddCircleTorus2 (SU3.weylSwap12Angle theta) =
      SU3.weylSwap12Torus (toAddCircleTorus2 theta) := by
  exact SU3.toAddCircleTorus2_weylSwap12Angle theta

/-- Bundled Step-2 witness for `(0 1)`: diagonal permutation and quotient-torus action. -/
theorem weylSwap01_shared_parameter_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (SU3.diagonalTorusMatrix theta).submatrix σ σ =
        SU3.diagonalTorusMatrix (SU3.weylSwap01Angle theta) ∧
      toAddCircleTorus2 (SU3.weylSwap01Angle theta) =
        SU3.weylSwap01Torus (toAddCircleTorus2 theta) := by
  rcases diagonalTorusMatrix_weylSwap01_has_perm_witness theta with ⟨σ, hσ⟩
  refine ⟨σ, hσ, ?_⟩
  exact toAddCircleTorus2_weylSwap01Angle theta

/-- Bundled Step-2 witness for `(1 2)`: diagonal permutation and quotient-torus action. -/
theorem weylSwap12_shared_parameter_witness (theta : TorusAngle) :
    ∃ σ : Equiv.Perm (Fin 3),
      (SU3.diagonalTorusMatrix theta).submatrix σ σ =
        SU3.diagonalTorusMatrix (SU3.weylSwap12Angle theta) ∧
      toAddCircleTorus2 (SU3.weylSwap12Angle theta) =
        SU3.weylSwap12Torus (toAddCircleTorus2 theta) := by
  rcases diagonalTorusMatrix_weylSwap12_has_perm_witness theta with ⟨σ, hσ⟩
  refine ⟨σ, hσ, ?_⟩
  exact toAddCircleTorus2_weylSwap12Angle theta

end BranchToSU3DiagonalCompat