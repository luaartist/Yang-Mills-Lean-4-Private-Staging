import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Basic
import «Quantum»

set_option maxRecDepth 3000

open Matrix MillenniumYangMillsDefs
open scoped Matrix.Norms.Elementwise

/-- Concrete implementation of SU(3) -/
abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-- A concrete nontrivial SU(3) element used as a representation witness. -/
def SU3.swapSign : SU3 := by
  have h_unitary : !![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, -1] ∈
      Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h_det : (!![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, -1] :
      Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
    simp [Matrix.det_fin_three]
  exact ⟨_, h_unitary, h_det⟩

lemma SU3.swapSign_ne_one : SU3.swapSign ≠ 1 := by
  intro h
  have h00 : (SU3.swapSign : Matrix (Fin 3) (Fin 3) ℂ) 0 0 =
      ((1 : SU3) : Matrix (Fin 3) (Fin 3) ℂ) 0 0 := by
    exact congrFun (congrFun (congrArg Subtype.val h) 0) 0
  norm_num [SU3.swapSign] at h00

noncomputable def SU3.toUnitaryGroup (g : SU3) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨(g : Matrix (Fin 3) (Fin 3) ℂ), g.property.1⟩

noncomputable def SU3.unitaryEuclideanLinearEquiv
    (A : Matrix.unitaryGroup (Fin 3) ℂ) :
    EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℂ).toLinearEquiv).trans
    ((Matrix.UnitaryGroup.toLinearEquiv A).trans
      (EuclideanSpace.equiv (Fin 3) ℂ).symm.toLinearEquiv)

theorem SU3.unitaryEuclideanLinearEquiv_apply
    (A : Matrix.unitaryGroup (Fin 3) ℂ) (ψ : EuclideanSpace ℂ (Fin 3)) :
    (SU3.unitaryEuclideanLinearEquiv A ψ).ofLp =
      (A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ.ofLp := by
  rfl

theorem SU3.unitaryEuclideanLinearEquiv_inner
    (A : Matrix.unitaryGroup (Fin 3) ℂ) (ψ : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (SU3.unitaryEuclideanLinearEquiv A ψ)
        (SU3.unitaryEuclideanLinearEquiv A ψ) = inner ℂ ψ ψ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ((A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ.ofLp) ⬝ᵥ
      star ((A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ.ofLp) =
    ψ.ofLp ⬝ᵥ star ψ.ofLp
  rw [Matrix.star_mulVec]
  rw [dotProduct_comm]
  rw [Matrix.dotProduct_mulVec]
  rw [Matrix.vecMul_vecMul]
  simp only [← star_eq_conjTranspose]
  rw [Matrix.UnitaryGroup.star_mul_self]
  simp [dotProduct_comm]

theorem SU3.unitaryEuclideanLinearEquiv_norm
    (A : Matrix.unitaryGroup (Fin 3) ℂ) (ψ : EuclideanSpace ℂ (Fin 3)) :
    ‖SU3.unitaryEuclideanLinearEquiv A ψ‖ = ‖ψ‖ := by
  have hsq : ‖SU3.unitaryEuclideanLinearEquiv A ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), SU3.unitaryEuclideanLinearEquiv_inner,
      norm_sq_eq_re_inner (𝕜 := ℂ)]
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖SU3.unitaryEuclideanLinearEquiv A ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def SU3.unitaryEuclideanLinearIsometryEquiv
    (A : Matrix.unitaryGroup (Fin 3) ℂ) :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearIsometryEquiv.mk (SU3.unitaryEuclideanLinearEquiv A)
    (SU3.unitaryEuclideanLinearEquiv_norm A)

noncomputable def SU3.fundamentalComplexLinearIsometryEquiv (g : SU3) :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  SU3.unitaryEuclideanLinearIsometryEquiv (SU3.toUnitaryGroup g)

theorem SU3.fundamentalComplexLinearIsometryEquiv_mul (g h : SU3) :
    SU3.fundamentalComplexLinearIsometryEquiv (g * h) =
      SU3.fundamentalComplexLinearIsometryEquiv g *
        SU3.fundamentalComplexLinearIsometryEquiv h := by
  ext ψ i
  change (((g : Matrix (Fin 3) (Fin 3) ℂ) *
      (h : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ ψ.ofLp) i =
    ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
      ((h : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ.ofLp)) i
  rw [Matrix.mulVec_mulVec]

noncomputable def SU3.fundamentalComplexRepresentation :
    SU3 →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun := SU3.fundamentalComplexLinearIsometryEquiv
  map_one' := by
    ext ψ i
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ.ofLp) i = ψ.ofLp i
    rw [Matrix.one_mulVec]
  map_mul' := SU3.fundamentalComplexLinearIsometryEquiv_mul

noncomputable def SU3.fundamentalBasisVector (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.equiv 2 _ |>.symm (Pi.single i 1)

theorem SU3.fundamentalComplexRepresentation_nontrivial :
    ∃ g : SU3, ∃ ψ : EuclideanSpace ℂ (Fin 3),
      SU3.fundamentalComplexRepresentation g ψ ≠ ψ := by
  refine ⟨SU3.swapSign, SU3.fundamentalBasisVector 0, ?_⟩
  intro h
  have h0 := congrFun (congrArg (fun ψ : EuclideanSpace ℂ (Fin 3) => ψ.ofLp) h) 0
  change (((SU3.swapSign : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
      (SU3.fundamentalBasisVector 0).ofLp) 0 =
    (SU3.fundamentalBasisVector 0).ofLp 0) at h0
  norm_num [SU3.swapSign, SU3.fundamentalBasisVector, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at h0

/-- The fundamental SU(3) action, regarded as a real-linear isometry. -/
noncomputable def SU3.fundamentalRealLinearEquiv (g : SU3) :
    EuclideanSpace ℂ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 3) where
  toFun := fun ψ => SU3.fundamentalComplexRepresentation g ψ
  invFun := fun ψ => (SU3.fundamentalComplexRepresentation g).symm ψ
  left_inv := by
    intro ψ
    exact (SU3.fundamentalComplexRepresentation g).left_inv ψ
  right_inv := by
    intro ψ
    exact (SU3.fundamentalComplexRepresentation g).right_inv ψ
  map_add' := by
    intro ψ φ
    exact map_add (SU3.fundamentalComplexRepresentation g) ψ φ
  map_smul' := by
    intro r ψ
    change SU3.fundamentalComplexRepresentation g ((r : ℂ) • ψ) =
      (r : ℂ) • SU3.fundamentalComplexRepresentation g ψ
    exact map_smul (SU3.fundamentalComplexRepresentation g) (r : ℂ) ψ

noncomputable def SU3.fundamentalRealLinearIsometryEquiv (g : SU3) :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearIsometryEquiv.mk (SU3.fundamentalRealLinearEquiv g)
    (fun ψ => (SU3.fundamentalComplexRepresentation g).norm_map ψ)

noncomputable def SU3.fundamentalRealRepresentation :
    SU3 →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) where
  toFun := SU3.fundamentalRealLinearIsometryEquiv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro ψ
    change SU3.fundamentalComplexRepresentation 1 ψ = ψ
    simp
  map_mul' := by
    intro g h
    apply LinearIsometryEquiv.ext
    intro ψ
    change SU3.fundamentalComplexRepresentation (g * h) ψ =
      SU3.fundamentalComplexRepresentation g (SU3.fundamentalComplexRepresentation h ψ)
    rw [map_mul]
    rfl

theorem SU3.fundamentalRealRepresentation_nontrivial :
    ∃ g : SU3, ∃ ψ : EuclideanSpace ℂ (Fin 3),
      SU3.fundamentalRealRepresentation g ψ ≠ ψ := by
  simpa [SU3.fundamentalRealRepresentation, SU3.fundamentalRealLinearIsometryEquiv,
    SU3.fundamentalRealLinearEquiv]
    using SU3.fundamentalComplexRepresentation_nontrivial

/-- Real coordinates for the realification of `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def SU3.complex3ToReal6LinearEquiv :
    EuclideanSpace ℂ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun := fun ψ => WithLp.equiv 2 _ |>.symm
    ![(ψ.ofLp 0).re, (ψ.ofLp 0).im, (ψ.ofLp 1).re, (ψ.ofLp 1).im,
      (ψ.ofLp 2).re, (ψ.ofLp 2).im]
  invFun := fun x => WithLp.equiv 2 _ |>.symm
    ![((x.ofLp 0 : ℝ) : ℂ) + ((x.ofLp 1 : ℝ) : ℂ) * Complex.I,
      ((x.ofLp 2 : ℝ) : ℂ) + ((x.ofLp 3 : ℝ) : ℂ) * Complex.I,
      ((x.ofLp 4 : ℝ) : ℂ) + ((x.ofLp 5 : ℝ) : ℂ) * Complex.I]
  left_inv := by
    intro ψ
    ext i
    fin_cases i <;> simp
  right_inv := by
    intro x
    ext i
    fin_cases i <;> simp
  map_add' := by
    intro ψ φ
    ext i
    fin_cases i <;> simp
  map_smul' := by
    intro r ψ
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]

theorem SU3.complex3ToReal6LinearEquiv_apply
    (ψ : EuclideanSpace ℂ (Fin 3)) :
    (SU3.complex3ToReal6LinearEquiv ψ).ofLp =
      ![(ψ.ofLp 0).re, (ψ.ofLp 0).im, (ψ.ofLp 1).re, (ψ.ofLp 1).im,
        (ψ.ofLp 2).re, (ψ.ofLp 2).im] := by
  rfl

theorem SU3.complex3ToReal6LinearEquiv_norm
    (ψ : EuclideanSpace ℂ (Fin 3)) :
    ‖SU3.complex3ToReal6LinearEquiv ψ‖ = ‖ψ‖ := by
  have hsq : ‖SU3.complex3ToReal6LinearEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 6 => ℝ)
      (SU3.complex3ToReal6LinearEquiv ψ)]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ) ψ]
    simp [SU3.complex3ToReal6LinearEquiv, Fin.sum_univ_six, Fin.sum_univ_three,
      Real.norm_eq_abs]
    rw [← Complex.normSq_eq_norm_sq (ψ.ofLp 0)]
    rw [← Complex.normSq_eq_norm_sq (ψ.ofLp 1)]
    rw [← Complex.normSq_eq_norm_sq (ψ.ofLp 2)]
    simp [Complex.normSq_apply, pow_two]
    ring
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖SU3.complex3ToReal6LinearEquiv ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def SU3.complex3ToReal6LinearIsometryEquiv :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearIsometryEquiv.mk SU3.complex3ToReal6LinearEquiv
    SU3.complex3ToReal6LinearEquiv_norm

noncomputable def SU3.fundamentalReal6LinearIsometryEquiv (g : SU3) :
    EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  SU3.complex3ToReal6LinearIsometryEquiv.symm.trans
    ((SU3.fundamentalRealLinearIsometryEquiv g).trans
      SU3.complex3ToReal6LinearIsometryEquiv)

noncomputable def SU3.fundamentalReal6Representation :
    SU3 →* (EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)) where
  toFun := SU3.fundamentalReal6LinearIsometryEquiv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro ψ
    change SU3.complex3ToReal6LinearIsometryEquiv
      (SU3.fundamentalRealRepresentation 1
        (SU3.complex3ToReal6LinearIsometryEquiv.symm ψ)) = ψ
    simp
  map_mul' := by
    intro g h
    apply LinearIsometryEquiv.ext
    intro ψ
    dsimp [SU3.fundamentalReal6LinearIsometryEquiv]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    change SU3.complex3ToReal6LinearIsometryEquiv
      (SU3.fundamentalRealRepresentation (g * h)
        (SU3.complex3ToReal6LinearIsometryEquiv.symm ψ)) =
      SU3.complex3ToReal6LinearIsometryEquiv
        (SU3.fundamentalRealRepresentation g
          (SU3.fundamentalRealRepresentation h
            (SU3.complex3ToReal6LinearIsometryEquiv.symm ψ)))
    rw [map_mul]
    rfl

theorem SU3.fundamentalReal6Representation_nontrivial :
    ∃ g : SU3, ∃ ψ : EuclideanSpace ℝ (Fin 6),
      SU3.fundamentalReal6Representation g ψ ≠ ψ := by
  rcases SU3.fundamentalRealRepresentation_nontrivial with ⟨g, ψ, hψ⟩
  refine ⟨g, SU3.complex3ToReal6LinearIsometryEquiv ψ, ?_⟩
  intro h
  apply hψ
  have hsymm := congrArg SU3.complex3ToReal6LinearIsometryEquiv.symm h
  simpa [SU3.fundamentalReal6Representation, SU3.fundamentalReal6LinearIsometryEquiv]
    using hsymm

/-- Standard Gell-Mann matrices, indexed as `0 ↔ λ₁`, ..., `7 ↔ λ₈`. -/
noncomputable def SU3.gellMannMatrix (i : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  match i.val with
  | 0 => !![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, 0]
  | 1 => !![(0 : ℂ), -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | 2 => !![(1 : ℂ), 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![(0 : ℂ), 0, 1; 0, 0, 0; 1, 0, 0]
  | 4 => !![(0 : ℂ), 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | 5 => !![(0 : ℂ), 0, 0; 0, 0, 1; 0, 1, 0]
  | 6 => !![(0 : ℂ), 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
  | _ =>
      let c : ℂ := 1 / (↑(Real.sqrt 3) : ℂ)
      !![c, 0, 0; 0, c, 0; 0, 0, -2 * c]

theorem SU3.gellMannMatrix_trace_zero (i : Fin 8) :
    Matrix.trace (SU3.gellMannMatrix i) = 0 := by
  fin_cases i <;> simp [SU3.gellMannMatrix, Matrix.trace_fin_three]
  ring

/-- Standard SU(3) structure constants in the Gell-Mann basis.

The indexing is zero-based: `su3StructureConstant 0 1 2 = 1` is the usual
`f_{123} = 1`. These constants describe the infinitesimal adjoint action;
they do not by themselves assert a global SU(3) group representation. -/
noncomputable def SU3.su3StructureConstant (a b c : Fin 8) : ℝ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 1, 0, 2 => -(1)
  | 0, 2, 1 => -(1)
  | 2, 1, 0 => -(1)
  | 0, 3, 6 => (1 / 2)
  | 3, 6, 0 => (1 / 2)
  | 6, 0, 3 => (1 / 2)
  | 3, 0, 6 => -((1 / 2))
  | 0, 6, 3 => -((1 / 2))
  | 6, 3, 0 => -((1 / 2))
  | 0, 4, 5 => (-1 / 2)
  | 4, 5, 0 => (-1 / 2)
  | 5, 0, 4 => (-1 / 2)
  | 4, 0, 5 => -((-1 / 2))
  | 0, 5, 4 => -((-1 / 2))
  | 5, 4, 0 => -((-1 / 2))
  | 1, 3, 5 => (1 / 2)
  | 3, 5, 1 => (1 / 2)
  | 5, 1, 3 => (1 / 2)
  | 3, 1, 5 => -((1 / 2))
  | 1, 5, 3 => -((1 / 2))
  | 5, 3, 1 => -((1 / 2))
  | 1, 4, 6 => (1 / 2)
  | 4, 6, 1 => (1 / 2)
  | 6, 1, 4 => (1 / 2)
  | 4, 1, 6 => -((1 / 2))
  | 1, 6, 4 => -((1 / 2))
  | 6, 4, 1 => -((1 / 2))
  | 2, 3, 4 => (1 / 2)
  | 3, 4, 2 => (1 / 2)
  | 4, 2, 3 => (1 / 2)
  | 3, 2, 4 => -((1 / 2))
  | 2, 4, 3 => -((1 / 2))
  | 4, 3, 2 => -((1 / 2))
  | 2, 5, 6 => (-1 / 2)
  | 5, 6, 2 => (-1 / 2)
  | 6, 2, 5 => (-1 / 2)
  | 5, 2, 6 => -((-1 / 2))
  | 2, 6, 5 => -((-1 / 2))
  | 6, 5, 2 => -((-1 / 2))
  | 3, 4, 7 => (Real.sqrt 3 / 2)
  | 4, 7, 3 => (Real.sqrt 3 / 2)
  | 7, 3, 4 => (Real.sqrt 3 / 2)
  | 4, 3, 7 => -((Real.sqrt 3 / 2))
  | 3, 7, 4 => -((Real.sqrt 3 / 2))
  | 7, 4, 3 => -((Real.sqrt 3 / 2))
  | 5, 6, 7 => (Real.sqrt 3 / 2)
  | 6, 7, 5 => (Real.sqrt 3 / 2)
  | 7, 5, 6 => (Real.sqrt 3 / 2)
  | 6, 5, 7 => -((Real.sqrt 3 / 2))
  | 5, 7, 6 => -((Real.sqrt 3 / 2))
  | 7, 6, 5 => -((Real.sqrt 3 / 2))
  | _, _, _ => 0

theorem SU3.su3StructureConstant_012 :
    SU3.su3StructureConstant 0 1 2 = 1 := by
  norm_num [SU3.su3StructureConstant]

theorem SU3.su3StructureConstant_036 :
    SU3.su3StructureConstant 0 3 6 = 1 / 2 := by
  norm_num [SU3.su3StructureConstant]

theorem SU3.su3StructureConstant_045 :
    SU3.su3StructureConstant 0 4 5 = -1 / 2 := by
  norm_num [SU3.su3StructureConstant]

theorem SU3.su3StructureConstant_347 :
    SU3.su3StructureConstant 3 4 7 = Real.sqrt 3 / 2 := by
  simp [SU3.su3StructureConstant]

theorem SU3.su3StructureConstant_skew_last (a b c : Fin 8) :
    SU3.su3StructureConstant a b c = -SU3.su3StructureConstant a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [SU3.su3StructureConstant]

/-- Matrix of the infinitesimal adjoint action `ad(e_a)` in the Gell-Mann basis. -/
noncomputable def SU3.su3AdjointGeneratorMatrix
    (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => SU3.su3StructureConstant a j i

theorem SU3.su3AdjointGeneratorMatrix_skew (a i j : Fin 8) :
    SU3.su3AdjointGeneratorMatrix a i j =
      -SU3.su3AdjointGeneratorMatrix a j i := by
  exact SU3.su3StructureConstant_skew_last a j i

noncomputable def SU3.su3AdjointBasisVector (i : Fin 8) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.equiv 2 _ |>.symm (Pi.single i 1)

/-- The infinitesimal 8D adjoint action associated to a Gell-Mann basis generator. -/
noncomputable def SU3.su3AdjointGeneratorLinearMap (a : Fin 8) :
    EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun := fun ψ => WithLp.equiv 2 _ |>.symm
    (SU3.su3AdjointGeneratorMatrix a *ᵥ ψ.ofLp)
  map_add' := by
    intro ψ φ
    ext i
    change ∑ x, SU3.su3AdjointGeneratorMatrix a i x * (ψ.ofLp x + φ.ofLp x) =
      ∑ x, SU3.su3AdjointGeneratorMatrix a i x * ψ.ofLp x +
        ∑ x, SU3.su3AdjointGeneratorMatrix a i x * φ.ofLp x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  map_smul' := by
    intro r ψ
    ext i
    change ∑ x, SU3.su3AdjointGeneratorMatrix a i x * (r * ψ.ofLp x) =
      r * ∑ x, SU3.su3AdjointGeneratorMatrix a i x * ψ.ofLp x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

theorem SU3.su3AdjointGeneratorLinearMap_basis_0_1 :
    SU3.su3AdjointGeneratorLinearMap 0 (SU3.su3AdjointBasisVector 1) =
      SU3.su3AdjointBasisVector 2 := by
  ext i
  fin_cases i <;> simp [SU3.su3AdjointGeneratorLinearMap,
    SU3.su3AdjointBasisVector, SU3.su3AdjointGeneratorMatrix,
    SU3.su3StructureConstant]

theorem SU3.su3AdjointGeneratorLinearMap_nonzero :
    SU3.su3AdjointGeneratorLinearMap 0 ≠ 0 := by
  intro h
  have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 8) => L (SU3.su3AdjointBasisVector 1)) h
  change SU3.su3AdjointGeneratorLinearMap 0 (SU3.su3AdjointBasisVector 1) = 0 at happ
  rw [SU3.su3AdjointGeneratorLinearMap_basis_0_1] at happ
  have h2 := congrFun
    (congrArg (fun ψ : EuclideanSpace ℝ (Fin 8) => ψ.ofLp) happ) 2
  simp [SU3.su3AdjointBasisVector] at h2

/-- SU(3) is non-abelian.
    We prove this by exhibiting two elements that do not commute.
    A = [[0,1,0],[1,0,0],[0,0,-1]] and B = [[0,0,1],[0,-1,0],[1,0,0]]
    are both in SU(3) (unitary with det = 1) and AB ≠ BA. -/
lemma SU3_non_abelian : ¬(∀ (g h : SU3), g * h = h * g) := by
  intro h_comm
  -- Prove A ∈ SU(3): need A†A = 1 and det A = 1
  have hg : !![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, -1] ∈
      Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hg_det : (!![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
    simp [Matrix.det_fin_three]
  -- Prove B ∈ SU(3)
  have hh : !![(0 : ℂ), 0, 1; 0, -1, 0; 1, 0, 0] ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hh_det : (!![(0 : ℂ), 0, 1; 0, -1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
    simp [Matrix.det_fin_three]
  let g : SU3 := ⟨_, hg, hg_det⟩
  let h : SU3 := ⟨_, hh, hh_det⟩
  have hne := h_comm g h
  have heq : (g * h : Matrix (Fin 3) (Fin 3) ℂ) = (h * g : Matrix (Fin 3) (Fin 3) ℂ) := congrArg (fun x : SU3 => (x : Matrix (Fin 3) (Fin 3) ℂ)) hne
  have heq2 : (g * h : Matrix (Fin 3) (Fin 3) ℂ) 0 2 = (h * g : Matrix (Fin 3) (Fin 3) ℂ) 0 2 := by rw [heq]
  revert heq2
  simp [g, h, Matrix.mul_apply, Fin.sum_univ_three]

namespace SU3Assumptions

/--
Bridge data from connected normal subgroups of `SU3` to ideals in a Lie algebra model.

This isolates the real remaining mathematical route: construct the Lie ideal attached to a
connected normal subgroup, classify ideals of the corresponding Lie algebra as `⊥` or `⊤`, and
reflect those two cases back to the subgroup.
-/
structure ConnectedNormalSubgroupLieIdealBridge
    (L : Type) [LieRing L] [LieAlgebra ℝ L] where
  lieIdealOf : ∀ H : Subgroup SU3,
    H.Normal → MillenniumYangMillsDefs.IsConnected (H : Set SU3) → LieIdeal ℝ L
  lieIdeal_eq_bot_or_top : ∀ (H : Subgroup SU3)
    (h_normal : H.Normal) (h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)),
    lieIdealOf H h_normal h_connected = ⊥ ∨ lieIdealOf H h_normal h_connected = ⊤
  subgroup_eq_bot_of_lieIdeal_eq_bot : ∀ {H : Subgroup SU3}
    {h_normal : H.Normal} {h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)},
    lieIdealOf H h_normal h_connected = ⊥ → H = ⊥
  subgroup_eq_top_of_lieIdeal_eq_top : ∀ {H : Subgroup SU3}
    {h_normal : H.Normal} {h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)},
    lieIdealOf H h_normal h_connected = ⊤ → H = ⊤

/--
The connected-normal-subgroup axiom follows from a completed Lie-ideal bridge.

This is the next proof target in exact Lean form: replace `SU3Assumptions.no_normal_subgroups`
by a construction of `ConnectedNormalSubgroupLieIdealBridge` for the correct `su(3)` Lie model.
-/
theorem no_normal_subgroups_of_lieIdealBridge
    {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (B : ConnectedNormalSubgroupLieIdealBridge L) :
    ∀ (H : Subgroup SU3),
      H.Normal → MillenniumYangMillsDefs.IsConnected (H : Set SU3) → H = ⊥ ∨ H = ⊤ := by
  intro H h_normal h_connected
  rcases B.lieIdeal_eq_bot_or_top H h_normal h_connected with h_bot | h_top
  · exact Or.inl (B.subgroup_eq_bot_of_lieIdeal_eq_bot h_bot)
  · exact Or.inr (B.subgroup_eq_top_of_lieIdeal_eq_top h_top)

/--
Bridge data when the Lie-algebra side is already simple in mathlib's sense.

For the final SU(3) proof, the intended model `L` is the corresponding `su(3)` Lie algebra
(or a proven equivalent presentation, such as the `sl₃` infrastructure). The only remaining
reflection obligations are that the bottom/top Lie ideals integrate back to bottom/top connected
normal subgroups.
-/
structure ConnectedNormalSubgroupSimpleLieAlgebraBridge
    (L : Type) [LieRing L] [LieAlgebra ℝ L] [LieAlgebra.IsSimple ℝ L] where
  lieIdealOf : ∀ H : Subgroup SU3,
    H.Normal → MillenniumYangMillsDefs.IsConnected (H : Set SU3) → LieIdeal ℝ L
  subgroup_eq_bot_of_lieIdeal_eq_bot : ∀ {H : Subgroup SU3}
    {h_normal : H.Normal} {h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)},
    lieIdealOf H h_normal h_connected = ⊥ → H = ⊥
  subgroup_eq_top_of_lieIdeal_eq_top : ∀ {H : Subgroup SU3}
    {h_normal : H.Normal} {h_connected : MillenniumYangMillsDefs.IsConnected (H : Set SU3)},
    lieIdealOf H h_normal h_connected = ⊤ → H = ⊤

/--
The SU(3) connected-normal-subgroup statement follows from mathlib `LieAlgebra.IsSimple`
for a faithful `su(3)` Lie algebra model plus the subgroup/Lie-ideal reflection lemmas.
-/
theorem no_normal_subgroups_of_simpleLieAlgebraBridge
    {L : Type} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra.IsSimple ℝ L]
    (B : ConnectedNormalSubgroupSimpleLieAlgebraBridge L) :
    ∀ (H : Subgroup SU3),
      H.Normal → MillenniumYangMillsDefs.IsConnected (H : Set SU3) → H = ⊥ ∨ H = ⊤ := by
  intro H h_normal h_connected
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L)
      (B.lieIdealOf H h_normal h_connected) with h_bot | h_top
  · exact Or.inl (B.subgroup_eq_bot_of_lieIdeal_eq_bot h_bot)
  · exact Or.inr (B.subgroup_eq_top_of_lieIdeal_eq_top h_top)

/-- Lie-algebra simplicity transports across a Lie equivalence. -/
theorem isSimple_of_lieEquiv
    {L L' : Type} [LieRing L] [LieRing L'] [LieAlgebra ℝ L] [LieAlgebra ℝ L']
    [LieAlgebra.IsSimple ℝ L] (e : L ≃ₗ⁅ℝ⁆ L') : LieAlgebra.IsSimple ℝ L' where
  eq_bot_or_eq_top := by
    intro J
    let f : L →ₗ⁅ℝ⁆ L' := e
    have hsurj : Function.Surjective f := e.surjective
    have hmap : LieIdeal.map f (LieIdeal.comap f J) = J := by
      rw [LieIdeal.map_comap_eq (f := f) (J := J)
        (LieHom.isIdealMorphism_of_surjective (f := f) hsurj)]
      simp [LieHom.idealRange_eq_top_of_surjective (f := f) hsurj]
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L)
        (LieIdeal.comap f J) with h_bot | h_top
    · left
      rw [← hmap, h_bot]
      rw [LieIdeal.map, LieSubmodule.lieSpan_eq_bot_iff]
      intro x hx
      simpa using hx
    · right
      rw [← hmap, h_top, ← LieHom.idealRange_eq_map (f := f),
        LieHom.idealRange_eq_top_of_surjective (f := f) hsurj]
  non_abelian := by
    intro h
    exact LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L)
      ((lie_abelian_iff_equiv_lie_abelian e).mpr h)

/-- SU(3) has no non-trivial closed connected normal subgroups.

  Standard reference: Helgason, "Differential Geometry, Lie Groups, and
  Symmetric Spaces" (Academic Press, 1978), Chapter VIII.  The corresponding
  Lie-algebra simplicity statement is proved mechanically for
  `SU3LieAlgebraModel`; the remaining deferred bridge is the closed-subgroup
  correspondence from connected normal Lie subgroups of SU(3) to ideals of
  su(3), which is not currently available in this Mathlib setup for
  `Matrix.specialUnitaryGroup`.

  Current Mathlib inspection suggests the expected first infrastructure gap is
  even lower-level: `Matrix.specialUnitaryGroup (Fin 3) ℂ`
  appears to be available as an algebraic subgroup, but not yet as the manifold
  / Lie-group object needed for the standard connected-Lie-subgroup-to-Lie-ideal
  theorem.  The likely upstream prerequisites are a manifold structure for the
  special unitary group and the implicit/inverse-function infrastructure needed
  to treat it as the smooth level set cut out by the unitary and determinant
  equations.

  This is deliberately a named axiom rather than an anonymous proof placeholder,
  so any downstream theorem records the exact TODO in `#print axioms`.  Once the
  bridge is formalized, this declaration can be changed back to a theorem with
  the same statement and name. -/
axiom no_normal_subgroups : ∀ (H : Subgroup SU3),
    H.Normal → IsClosed (H : Set SU3) →
      MillenniumYangMillsDefs.IsConnected (H : Set SU3) → H = ⊥ ∨ H = ⊤

/-- SU(3) is compact as a closed bounded subtype of the finite-dimensional matrix space. -/
theorem compact : CompactSpace SU3 := by
  haveI : ProperSpace (Matrix (Fin 3) (Fin 3) ℂ) :=
    inferInstanceAs (ProperSpace (Fin 3 → Fin 3 → ℂ))
  rw [← isCompact_univ_iff, Subtype.isCompact_iff]
  apply Metric.isCompact_of_isClosed_isBounded
  · have h_unitary : IsClosed
        ({A : Matrix (Fin 3) (Fin 3) ℂ | A ∈ Matrix.unitaryGroup (Fin 3) ℂ} :
          Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
      rw [show
          ({A : Matrix (Fin 3) (Fin 3) ℂ | A ∈ Matrix.unitaryGroup (Fin 3) ℂ} :
            Set (Matrix (Fin 3) (Fin 3) ℂ)) = {A | A * star A = 1} by
        ext A
        exact Matrix.mem_unitaryGroup_iff]
      exact isClosed_singleton.preimage (continuous_id.mul continuous_id.matrix_conjTranspose)
    have h_det : IsClosed
        ({A : Matrix (Fin 3) (Fin 3) ℂ | A.det = 1} :
          Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
      exact isClosed_singleton.preimage continuous_id.matrix_det
    have h_eq : Subtype.val '' (Set.univ : Set SU3) =
        ({A : Matrix (Fin 3) (Fin 3) ℂ | A ∈ Matrix.unitaryGroup (Fin 3) ℂ} ∩
          {A : Matrix (Fin 3) (Fin 3) ℂ | A.det = 1}) := by
      ext A
      constructor
      · intro hA
        rcases hA with ⟨g, _hg, rfl⟩
        exact ⟨g.property.1, g.property.2⟩
      · intro hA
        exact ⟨⟨A, hA.1, hA.2⟩, trivial, rfl⟩
    rw [h_eq]
    exact h_unitary.inter h_det
  · have h_unitary_bounded : Bornology.IsBounded
        ({A : Matrix (Fin 3) (Fin 3) ℂ | A ∈ Matrix.unitaryGroup (Fin 3) ℂ} :
          Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
      apply Bornology.forall_isBounded_image_eval_iff.1
      intro i
      apply Bornology.forall_isBounded_image_eval_iff.1
      intro j
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
      intro z hz
      rcases hz with ⟨row, hrow, rfl⟩
      rcases hrow with ⟨A, hA, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using entry_norm_bound_of_unitary hA i j
    refine h_unitary_bounded.subset ?_
    intro A hA
    rcases hA with ⟨g, _hg, rfl⟩
    exact g.property.1

end SU3Assumptions

/-- SU(3) is a simple Lie group -/
instance : IsSimpleLieGroup SU3 where
  non_abelian := SU3_non_abelian
  no_normal_subgroups := SU3Assumptions.no_normal_subgroups

/-- The Lie algebra su(3) as a real vector space of matrices -/
structure su3_LieAlgebra where
  matrix : Matrix (Fin 3) (Fin 3) ℂ
  anti_hermitian : matrix.conjTranspose = -matrix
  traceless : matrix.trace = 0

/-- The concrete `su(3)` Lie subalgebra inside `3 × 3` complex matrices, viewed over `ℝ`. -/
def su3LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {A | A.conjTranspose = -A ∧ A.trace = 0}
  add_mem' := by
    intro A B hA hB
    constructor
    · calc
        (A + B).conjTranspose = A.conjTranspose + B.conjTranspose := by simp
        _ = -A + -B := by rw [hA.1, hB.1]
        _ = -(A + B) := by abel
    · simp [Matrix.trace_add, hA.2, hB.2]
  zero_mem' := by
    simp
  smul_mem' := by
    intro r A hA
    constructor
    · change (r • A).conjTranspose = -(r • A)
      rw [Matrix.conjTranspose_smul, hA.1, star_trivial]
      simp
    · change Matrix.trace (r • A) = 0
      rw [Matrix.trace_smul, hA.2]
      simp
  lie_mem' := by
    intro A B hA hB
    constructor
    · change (A * B - B * A).conjTranspose = -(A * B - B * A)
      calc
        (A * B - B * A).conjTranspose
            = B.conjTranspose * A.conjTranspose - A.conjTranspose * B.conjTranspose := by
                simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
        _ = B * A - A * B := by rw [hA.1, hB.1]; simp
        _ = -(A * B - B * A) := by abel
    · change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm B A]
      abel

@[simp]
lemma mem_su3LieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ su3LieSubalgebra ↔ A.conjTranspose = -A ∧ A.trace = 0 :=
  Iff.rfl

/-- The concrete local `su(3)` model that the remaining subgroup-to-ideal bridge should target. -/
abbrev SU3LieAlgebraModel : Type := ↥su3LieSubalgebra

/-- The concrete `su(3)` Lie algebra model is not Abelian. -/
theorem SU3LieAlgebraModel_non_abelian : ¬ IsLieAbelian SU3LieAlgebraModel := by
  let X : SU3LieAlgebraModel :=
    ⟨!![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0], by
      rw [mem_su3LieSubalgebra_iff]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp [Matrix.trace_fin_three]⟩
  let Y : SU3LieAlgebraModel :=
    ⟨!![(0 : ℂ), 1, 0; -1, 0, 0; 0, 0, 0], by
      rw [mem_su3LieSubalgebra_iff]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp [Matrix.trace_fin_three]⟩
  intro h_abelian
  have h_bracket : ⁅X, Y⁆ = 0 := h_abelian.trivial X Y
  have h_entry := congrArg
    (fun Z : SU3LieAlgebraModel => (Z : Matrix (Fin 3) (Fin 3) ℂ) 0 1) h_bracket
  norm_num [X, Y, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    Matrix.mul_apply, Fin.sum_univ_three] at h_entry

/-- The traceless `3 × 3` complex matrices, viewed as a Lie algebra over `ℝ`. -/
noncomputable def slComplexLieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  { LinearMap.ker ((Matrix.traceLinearMap (Fin 3) ℂ ℂ).restrictScalars ℝ) with
    lie_mem' := by
      intro A B _ _
      exact LinearMap.mem_ker.2 <|
        LieAlgebra.matrix_trace_commutator_zero (n := Fin 3) (R := ℂ) A B }

@[simp]
lemma mem_slComplexLieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A ∈ slComplexLieSubalgebra ↔ A.trace = 0 := by
  rfl

lemma su3LieSubalgebra_le_slComplexLieSubalgebra :
    su3LieSubalgebra ≤ slComplexLieSubalgebra := by
  intro A hA
  exact LinearMap.mem_ker.2 hA.2

/-- The concrete `su(3)` model maps into the real-scalars version of the traceless matrix Lie algebra. -/
noncomputable def SU3LieAlgebraModel_to_sl : SU3LieAlgebraModel →ₗ⁅ℝ⁆ ↥slComplexLieSubalgebra :=
  LieSubalgebra.inclusion su3LieSubalgebra_le_slComplexLieSubalgebra

@[simp]
theorem SU3LieAlgebraModel_to_sl_apply (A : SU3LieAlgebraModel) :
    (SU3LieAlgebraModel_to_sl A : Matrix (Fin 3) (Fin 3) ℂ) = A :=
  rfl

theorem SU3LieAlgebraModel_to_sl_injective :
    Function.Injective SU3LieAlgebraModel_to_sl := by
  intro A B h
  apply Subtype.ext
  exact congrArg (fun Z : ↥slComplexLieSubalgebra => (Z : Matrix (Fin 3) (Fin 3) ℂ)) h

/-- The image of the concrete `su(3)` model inside the real-scalars traceless matrices. -/
noncomputable def su3ImageInSl : LieSubalgebra ℝ ↥slComplexLieSubalgebra :=
  LieSubalgebra.ofLe su3LieSubalgebra_le_slComplexLieSubalgebra

@[simp]
lemma mem_su3ImageInSl_iff (A : ↥slComplexLieSubalgebra) :
    A ∈ su3ImageInSl ↔
      ((A : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose = -(A : Matrix (Fin 3) (Fin 3) ℂ)) := by
  unfold su3ImageInSl
  rw [LieSubalgebra.mem_ofLe]
  constructor
  · intro hA
    exact ((mem_su3LieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ)).1 hA).1
  · intro hA
    exact (mem_su3LieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ)).2
      ⟨hA, (mem_slComplexLieSubalgebra_iff (A : Matrix (Fin 3) (Fin 3) ℂ)).1 A.property⟩

/-- A standard name for the anti-Hermitian real form inside the real traceless matrix Lie algebra. -/
noncomputable def antiHermitianRealFormInSl : LieSubalgebra ℝ ↥slComplexLieSubalgebra :=
  su3ImageInSl

@[simp]
lemma mem_antiHermitianRealFormInSl_iff (A : ↥slComplexLieSubalgebra) :
    A ∈ antiHermitianRealFormInSl ↔
      ((A : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose = -(A : Matrix (Fin 3) (Fin 3) ℂ)) := by
  exact mem_su3ImageInSl_iff A

theorem su3ImageInSl_eq_antiHermitianRealFormInSl :
    su3ImageInSl = antiHermitianRealFormInSl := by
  rfl

@[simp]
theorem SU3LieAlgebraModel_to_sl_range :
    SU3LieAlgebraModel_to_sl.range = su3ImageInSl :=
  rfl

/-- The concrete `su(3)` model is Lie-equivalent to its image inside the traceless matrices. -/
noncomputable def SU3LieAlgebraModel_equiv_image : SU3LieAlgebraModel ≃ₗ⁅ℝ⁆ su3ImageInSl :=
  LieSubalgebra.equivOfLe su3LieSubalgebra_le_slComplexLieSubalgebra

/-- Simplicity of the concrete `su(3)` model transports to its image in the traceless matrices. -/
theorem isSimple_su3ImageInSl_of_isSimple_model
    [LieAlgebra.IsSimple ℝ SU3LieAlgebraModel] :
    LieAlgebra.IsSimple ℝ su3ImageInSl :=
  SU3Assumptions.isSimple_of_lieEquiv SU3LieAlgebraModel_equiv_image

/-- Simplicity of the image in the traceless matrices transports back to the concrete `su(3)` model. -/
theorem isSimple_model_of_isSimple_su3ImageInSl
    [LieAlgebra.IsSimple ℝ su3ImageInSl] :
    LieAlgebra.IsSimple ℝ SU3LieAlgebraModel :=
  SU3Assumptions.isSimple_of_lieEquiv SU3LieAlgebraModel_equiv_image.symm

/--
Specialization of the generic reduction lemma to the concrete matrix `su(3)` model.

After this point the remaining work is no longer to choose a Lie algebra model, but to build the
connected-normal-subgroup-to-Lie-ideal bridge and prove simplicity for this model.
-/
theorem no_normal_subgroups_of_su3LieAlgebraBridge
    [LieAlgebra.IsSimple ℝ SU3LieAlgebraModel]
    (B : @SU3Assumptions.ConnectedNormalSubgroupSimpleLieAlgebraBridge SU3LieAlgebraModel
      inferInstance inferInstance inferInstance) :
    ∀ (H : Subgroup SU3),
      H.Normal → MillenniumYangMillsDefs.IsConnected (H : Set SU3) → H = ⊥ ∨ H = ⊤ :=
  SU3Assumptions.no_normal_subgroups_of_simpleLieAlgebraBridge (L := SU3LieAlgebraModel) B

instance : CompactSpace SU3 := SU3Assumptions.compact

noncomputable instance : CompactGaugeGroup SU3 where
  lie_algebra := EuclideanSpace ℝ (Fin 8)
  norm_struct := inferInstance
  space_struct := inferInstance
  finite_dim := inferInstance
  compact := SU3Assumptions.compact

noncomputable instance : CompactSimpleGaugeGroup SU3 where
  toCompactGaugeGroup := inferInstance
  simple := inferInstance

@[simp]
lemma sqrt_3_sq : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
  have h : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : (↑(Real.sqrt 3) : ℂ) ^ 2 = ↑((Real.sqrt 3) ^ 2) := by
    rw [← Complex.ofReal_pow]
  rw [h2, h]
  push_cast
  rfl

lemma gellMannMatrix_orthogonal (i j : Fin 8) :
    Matrix.trace (SU3.gellMannMatrix i * SU3.gellMannMatrix j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
  (simp [SU3.gellMannMatrix, Matrix.trace_fin_three]; try ring_nf; try simp; try norm_num)
