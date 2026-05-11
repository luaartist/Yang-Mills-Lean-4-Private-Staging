import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Quantum
import ActiveSectorHamiltonian
import ActiveSectorEquivalence
import SU3AdjointLemmas
import SU3

open MillenniumYangMillsDefs
open ActiveSectorHamiltonian
open ActiveSectorEquivalence

/-!
## Finite F-stop Gauge-Invariance Rung

The active-rank SU(3) transport layer, including the realified fundamental block,
the integrated adjoint block, and the induced finite F-stop gauge action.
-/

/-- Local SU(3) gauge transformations, represented as pointwise maps on spacetime. -/
abbrev LocalSU3GaugeTransformation := Spacetime → SU3

/-- A represented finite gauge action on the vacuum-excluded F-stop physical Hilbert subspace. -/
structure FStopPhysicalGaugeAction (Γ : Type) [Group Γ] where
  unitaryRep : Γ →* (vacuumExcludedFStopSubspace ≃ₗᵢ[ℝ] vacuumExcludedFStopSubspace)

/-- The 22-dimensional active-rank coordinate Hilbert space. -/
abbrev FStopActiveRankHilbert := EuclideanSpace ℝ ActiveRank

/-- Active ranks, transported to the vacuum-excluded F-stop coordinate subtype. -/
noncomputable def activeRankToFStopRestrictedLinearEquiv :
    FStopActiveRankHilbert ≃ₗ[ℝ] FStopRestrictedHilbert :=
  ((EuclideanSpace.equiv ActiveRank ℝ).toLinearEquiv).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ fStopRankEquiv.symm).trans
      (EuclideanSpace.equiv FStopActiveIndex ℝ).symm.toLinearEquiv)

theorem activeRankToFStopRestrictedLinearEquiv_apply
    (ψ : FStopActiveRankHilbert) (i : FStopActiveIndex) :
    (activeRankToFStopRestrictedLinearEquiv ψ).ofLp i =
      ψ.ofLp (fStopRankEquiv.symm i) := by
  rfl

theorem activeRankToFStopRestrictedLinearEquiv_norm
    (ψ : FStopActiveRankHilbert) :
    ‖activeRankToFStopRestrictedLinearEquiv ψ‖ = ‖ψ‖ := by
  have hsq : ‖activeRankToFStopRestrictedLinearEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : FStopActiveIndex => ℝ)
      (activeRankToFStopRestrictedLinearEquiv ψ)]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : ActiveRank => ℝ) ψ]
    exact Fintype.sum_equiv fStopRankEquiv.symm
      (fun i : FStopActiveIndex => ‖(activeRankToFStopRestrictedLinearEquiv ψ).ofLp i‖ ^ 2)
      (fun k : ActiveRank => ‖ψ.ofLp k‖ ^ 2)
      (by
        intro i
        change ‖(activeRankToFStopRestrictedLinearEquiv ψ).ofLp i‖ ^ 2 =
          ‖ψ.ofLp (fStopRankEquiv.symm i)‖ ^ 2
        rw [activeRankToFStopRestrictedLinearEquiv_apply ψ i])
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖activeRankToFStopRestrictedLinearEquiv ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

/-- Active ranks are linearly isometric to the F-stop restricted coordinates. -/
noncomputable def activeRankToFStopRestrictedLinearIsometryEquiv :
    FStopActiveRankHilbert ≃ₗᵢ[ℝ] FStopRestrictedHilbert :=
  LinearIsometryEquiv.mk activeRankToFStopRestrictedLinearEquiv
    activeRankToFStopRestrictedLinearEquiv_norm

/-- Active ranks are linearly isometric to the full vacuum-excluded F-stop subspace. -/
noncomputable def activeRankToFStopPhysicalSubspaceIsometry :
    FStopActiveRankHilbert ≃ₗᵢ[ℝ] vacuumExcludedFStopSubspace :=
  activeRankToFStopRestrictedLinearIsometryEquiv.trans
    fStopSubspaceRestrictedLinearIsometryEquiv.symm

/-- The six real coordinates carrying the realified SU(3) fundamental block. -/
abbrev FundamentalRealBlockIndex := Fin 6

/-- The complementary active-rank coordinates left fixed by the Step-A block action. -/
abbrev FundamentalTailIndex := Fin 16

/-- The active-rank coordinate split used for the Step-A fundamental block. -/
abbrev FundamentalActiveRankSplitHilbert :=
  EuclideanSpace ℝ (FundamentalRealBlockIndex ⊕ FundamentalTailIndex)

noncomputable def activeRankFundamentalSplitEquiv :
    ActiveRank ≃ (FundamentalRealBlockIndex ⊕ FundamentalTailIndex) :=
  (finSumFinEquiv (m := 6) (n := 16)).symm

noncomputable def activeRankToFundamentalSplitLinearEquiv :
    FStopActiveRankHilbert ≃ₗ[ℝ] FundamentalActiveRankSplitHilbert :=
  ((EuclideanSpace.equiv ActiveRank ℝ).toLinearEquiv).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ activeRankFundamentalSplitEquiv.symm).trans
      (EuclideanSpace.equiv
        (FundamentalRealBlockIndex ⊕ FundamentalTailIndex) ℝ).symm.toLinearEquiv)

theorem activeRankToFundamentalSplitLinearEquiv_apply
    (ψ : FStopActiveRankHilbert)
    (i : FundamentalRealBlockIndex ⊕ FundamentalTailIndex) :
    (activeRankToFundamentalSplitLinearEquiv ψ).ofLp i =
      ψ.ofLp (activeRankFundamentalSplitEquiv.symm i) := by
  rfl

theorem activeRankToFundamentalSplitLinearEquiv_norm
    (ψ : FStopActiveRankHilbert) :
    ‖activeRankToFundamentalSplitLinearEquiv ψ‖ = ‖ψ‖ := by
  have hsq : ‖activeRankToFundamentalSplitLinearEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : FundamentalRealBlockIndex ⊕ FundamentalTailIndex => ℝ)
      (activeRankToFundamentalSplitLinearEquiv ψ)]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : ActiveRank => ℝ) ψ]
    exact Fintype.sum_equiv activeRankFundamentalSplitEquiv.symm
      (fun i : FundamentalRealBlockIndex ⊕ FundamentalTailIndex =>
        ‖(activeRankToFundamentalSplitLinearEquiv ψ).ofLp i‖ ^ 2)
      (fun k : ActiveRank => ‖ψ.ofLp k‖ ^ 2)
      (by
        intro i
        change ‖(activeRankToFundamentalSplitLinearEquiv ψ).ofLp i‖ ^ 2 =
          ‖ψ.ofLp (activeRankFundamentalSplitEquiv.symm i)‖ ^ 2
        rw [activeRankToFundamentalSplitLinearEquiv_apply ψ i])
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖activeRankToFundamentalSplitLinearEquiv ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def activeRankToFundamentalSplitLinearIsometryEquiv :
    FStopActiveRankHilbert ≃ₗᵢ[ℝ] FundamentalActiveRankSplitHilbert :=
  LinearIsometryEquiv.mk activeRankToFundamentalSplitLinearEquiv
    activeRankToFundamentalSplitLinearEquiv_norm

noncomputable def splitFundamentalBlock :
    FundamentalActiveRankSplitHilbert →ₗ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex where
  toFun := fun ψ => WithLp.equiv 2 _ |>.symm (fun i => ψ.ofLp (Sum.inl i))
  map_add' := by
    intro ψ φ
    ext i
    rfl
  map_smul' := by
    intro r ψ
    ext i
    rfl

theorem splitFundamentalBlock_apply
    (ψ : FundamentalActiveRankSplitHilbert) (i : FundamentalRealBlockIndex) :
    (splitFundamentalBlock ψ).ofLp i = ψ.ofLp (Sum.inl i) := by
  rfl

noncomputable def splitFundamentalActionToFun
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex)
    (ψ : FundamentalActiveRankSplitHilbert) : FundamentalActiveRankSplitHilbert :=
  WithLp.equiv 2 _ |>.symm
    (Sum.elim (fun i => (U (splitFundamentalBlock ψ)).ofLp i)
      (fun j => ψ.ofLp (Sum.inr j)))

theorem splitFundamentalActionToFun_left_apply
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex)
    (ψ : FundamentalActiveRankSplitHilbert) (i : FundamentalRealBlockIndex) :
    (splitFundamentalActionToFun U ψ).ofLp (Sum.inl i) =
      (U (splitFundamentalBlock ψ)).ofLp i := by
  rfl

theorem splitFundamentalActionToFun_left
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex)
    (ψ : FundamentalActiveRankSplitHilbert) :
    splitFundamentalBlock (splitFundamentalActionToFun U ψ) =
      U (splitFundamentalBlock ψ) := by
  ext i
  rw [splitFundamentalBlock_apply, splitFundamentalActionToFun_left_apply]

theorem splitFundamentalActionToFun_right
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex)
    (ψ : FundamentalActiveRankSplitHilbert) (j : FundamentalTailIndex) :
    (splitFundamentalActionToFun U ψ).ofLp (Sum.inr j) = ψ.ofLp (Sum.inr j) := by
  rfl

noncomputable def splitFundamentalActionLinearEquiv
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex) :
    FundamentalActiveRankSplitHilbert ≃ₗ[ℝ] FundamentalActiveRankSplitHilbert where
  toFun := splitFundamentalActionToFun U
  invFun := splitFundamentalActionToFun U.symm
  left_inv := by
    intro ψ
    ext i
    cases i with
    | inl i =>
        rw [splitFundamentalActionToFun_left_apply, splitFundamentalActionToFun_left,
          LinearIsometryEquiv.symm_apply_apply, splitFundamentalBlock_apply]
    | inr j =>
        rw [splitFundamentalActionToFun_right, splitFundamentalActionToFun_right]
  right_inv := by
    intro ψ
    ext i
    cases i with
    | inl i =>
        rw [splitFundamentalActionToFun_left_apply, splitFundamentalActionToFun_left,
          LinearIsometryEquiv.apply_symm_apply, splitFundamentalBlock_apply]
    | inr j =>
        rw [splitFundamentalActionToFun_right, splitFundamentalActionToFun_right]
  map_add' := by
    intro ψ φ
    ext i
    cases i with
    | inl i =>
        rw [splitFundamentalActionToFun_left_apply, PiLp.add_apply,
          splitFundamentalActionToFun_left_apply, splitFundamentalActionToFun_left_apply,
          map_add]
        simp
    | inr j =>
        rfl
  map_smul' := by
    intro r ψ
    ext i
    cases i with
    | inl i =>
        rw [splitFundamentalActionToFun_left_apply, PiLp.smul_apply,
          splitFundamentalActionToFun_left_apply, map_smul]
        simp
    | inr j =>
        rfl

theorem splitFundamentalActionLinearEquiv_norm
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex)
    (ψ : FundamentalActiveRankSplitHilbert) :
    ‖splitFundamentalActionLinearEquiv U ψ‖ = ‖ψ‖ := by
  have hleft :
      (∑ i : FundamentalRealBlockIndex,
        ‖(splitFundamentalActionToFun U ψ).ofLp (Sum.inl i)‖ ^ 2) =
      ∑ i : FundamentalRealBlockIndex, ‖ψ.ofLp (Sum.inl i)‖ ^ 2 := by
    rw [show (∑ i : FundamentalRealBlockIndex,
          ‖(splitFundamentalActionToFun U ψ).ofLp (Sum.inl i)‖ ^ 2) =
        ∑ i : FundamentalRealBlockIndex,
          ‖(U (splitFundamentalBlock ψ)).ofLp i‖ ^ 2 by
      apply Fintype.sum_congr
      intro i
      rw [splitFundamentalActionToFun_left_apply]]
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : FundamentalRealBlockIndex => ℝ)
      (U (splitFundamentalBlock ψ))]
    rw [U.norm_map]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : FundamentalRealBlockIndex => ℝ)
      (splitFundamentalBlock ψ)]
    apply Fintype.sum_congr
    intro i
    rw [splitFundamentalBlock_apply]
  have hright :
      (∑ j : FundamentalTailIndex,
        ‖(splitFundamentalActionToFun U ψ).ofLp (Sum.inr j)‖ ^ 2) =
      ∑ j : FundamentalTailIndex, ‖ψ.ofLp (Sum.inr j)‖ ^ 2 := by
    apply Fintype.sum_congr
    intro j
    rw [splitFundamentalActionToFun_right]
  have hsq : ‖splitFundamentalActionLinearEquiv U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : FundamentalRealBlockIndex ⊕ FundamentalTailIndex => ℝ)
      (splitFundamentalActionLinearEquiv U ψ)]
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : FundamentalRealBlockIndex ⊕ FundamentalTailIndex => ℝ) ψ]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change
      (∑ a₁ : FundamentalRealBlockIndex,
        ‖(splitFundamentalActionToFun U ψ).ofLp (Sum.inl a₁)‖ ^ 2) +
        (∑ a₂ : FundamentalTailIndex,
          ‖(splitFundamentalActionToFun U ψ).ofLp (Sum.inr a₂)‖ ^ 2) =
      (∑ a₁ : FundamentalRealBlockIndex, ‖ψ.ofLp (Sum.inl a₁)‖ ^ 2) +
        ∑ a₂ : FundamentalTailIndex, ‖ψ.ofLp (Sum.inr a₂)‖ ^ 2
    rw [hleft, hright]
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖splitFundamentalActionLinearEquiv U ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def splitFundamentalActionLinearIsometryEquiv
    (U : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex) :
    FundamentalActiveRankSplitHilbert ≃ₗᵢ[ℝ] FundamentalActiveRankSplitHilbert :=
  LinearIsometryEquiv.mk (splitFundamentalActionLinearEquiv U)
    (splitFundamentalActionLinearEquiv_norm U)

theorem splitFundamentalActionLinearIsometryEquiv_one :
    splitFundamentalActionLinearIsometryEquiv
      (1 : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ FundamentalRealBlockIndex) = 1 := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  cases i with
  | inl i =>
      change (splitFundamentalActionToFun
        (1 : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ FundamentalRealBlockIndex) ψ).ofLp (Sum.inl i) =
        ψ.ofLp (Sum.inl i)
      rw [splitFundamentalActionToFun_left_apply]
      simpa using splitFundamentalBlock_apply ψ i
  | inr j =>
      change (splitFundamentalActionToFun
        (1 : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ FundamentalRealBlockIndex) ψ).ofLp (Sum.inr j) =
        ψ.ofLp (Sum.inr j)
      rw [splitFundamentalActionToFun_right]

theorem splitFundamentalActionLinearIsometryEquiv_mul
    (U V : EuclideanSpace ℝ FundamentalRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ FundamentalRealBlockIndex) :
    splitFundamentalActionLinearIsometryEquiv (U * V) =
      splitFundamentalActionLinearIsometryEquiv U *
        splitFundamentalActionLinearIsometryEquiv V := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  cases i with
  | inl i =>
      change (splitFundamentalActionToFun (U * V) ψ).ofLp (Sum.inl i) =
        (splitFundamentalActionToFun U (splitFundamentalActionToFun V ψ)).ofLp
          (Sum.inl i)
      rw [splitFundamentalActionToFun_left_apply, splitFundamentalActionToFun_left_apply,
        splitFundamentalActionToFun_left]
      rfl
  | inr j =>
      change (splitFundamentalActionToFun (U * V) ψ).ofLp (Sum.inr j) =
        (splitFundamentalActionToFun U (splitFundamentalActionToFun V ψ)).ofLp
          (Sum.inr j)
      rw [splitFundamentalActionToFun_right, splitFundamentalActionToFun_right,
        splitFundamentalActionToFun_right]

/-- A nontrivial SU(3) action on the 22-dimensional active-rank coordinates. -/
structure SU3ActiveRankRepresentation where
  unitaryRep : SU3 →* (FStopActiveRankHilbert ≃ₗᵢ[ℝ] FStopActiveRankHilbert)
  nontrivial : ∃ g : SU3, ∃ ψ : FStopActiveRankHilbert, unitaryRep g ψ ≠ ψ

/-- Transport endomorphism isometries across a linear isometry equivalence by conjugation. -/
noncomputable def LinearIsometryEquiv.transportMonoidHom
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    (F ≃ₗᵢ[ℝ] F) →* (E ≃ₗᵢ[ℝ] E) where
  toFun := fun U => e.trans (U.trans e.symm)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro ψ
    simp
  map_mul' := by
    intro U V
    apply LinearIsometryEquiv.ext
    intro ψ
    simp

/-- The realified fundamental SU(3) block, placed in the first six active-rank coordinates. -/
noncomputable def fundamentalReal6ActiveRankLinearIsometryEquiv (g : SU3) :
    FStopActiveRankHilbert ≃ₗᵢ[ℝ] FStopActiveRankHilbert :=
  activeRankToFundamentalSplitLinearIsometryEquiv.trans
    ((splitFundamentalActionLinearIsometryEquiv (SU3.fundamentalReal6Representation g)).trans
      activeRankToFundamentalSplitLinearIsometryEquiv.symm)

/-- The checked Step-A SU(3) representation on active-rank coordinates. -/
noncomputable def fundamentalReal6ActiveRankRepresentationHom :
    SU3 →* (FStopActiveRankHilbert ≃ₗᵢ[ℝ] FStopActiveRankHilbert) where
  toFun := fundamentalReal6ActiveRankLinearIsometryEquiv
  map_one' := by
    dsimp [fundamentalReal6ActiveRankLinearIsometryEquiv]
    rw [map_one]
    rw [splitFundamentalActionLinearIsometryEquiv_one]
    apply LinearIsometryEquiv.ext
    intro ψ
    simp
  map_mul' := by
    intro g h
    dsimp [fundamentalReal6ActiveRankLinearIsometryEquiv]
    rw [map_mul]
    rw [splitFundamentalActionLinearIsometryEquiv_mul]
    apply LinearIsometryEquiv.ext
    intro ψ
    simp

/-- A nontrivial active-rank SU(3) representation coming from the realified fundamental block. -/
noncomputable def fundamentalReal6ActiveRankRepresentation : SU3ActiveRankRepresentation where
  unitaryRep := fundamentalReal6ActiveRankRepresentationHom
  nontrivial := by
    rcases SU3.fundamentalReal6Representation_nontrivial with ⟨g, ψ, hψ⟩
    let Ψ : FundamentalActiveRankSplitHilbert :=
      WithLp.equiv 2 _ |>.symm
        (Sum.elim (fun i => ψ.ofLp i) (fun _ : FundamentalTailIndex => 0))
    refine ⟨g, activeRankToFundamentalSplitLinearIsometryEquiv.symm Ψ, ?_⟩
    intro h
    apply hψ
    have hsplit := congrArg activeRankToFundamentalSplitLinearIsometryEquiv h
    have hsplit' :
        splitFundamentalActionLinearIsometryEquiv
            (SU3.fundamentalReal6Representation g) Ψ = Ψ := by
      simpa [fundamentalReal6ActiveRankRepresentationHom,
        fundamentalReal6ActiveRankLinearIsometryEquiv] using hsplit
    have hblock := congrArg splitFundamentalBlock hsplit'
    have hembed : splitFundamentalBlock Ψ = ψ := by
      ext i
      rfl
    change splitFundamentalBlock
        (splitFundamentalActionToFun (SU3.fundamentalReal6Representation g) Ψ) =
      splitFundamentalBlock Ψ at hblock
    rw [splitFundamentalActionToFun_left, hembed] at hblock
    exact hblock

/-- The eight real coordinates carrying the Step-B Gell-Mann adjoint block. -/
abbrev AdjointRealBlockIndex := Fin 8

/-- The complementary active-rank coordinates left fixed by the Step-B adjoint block. -/
abbrev AdjointTailIndex := Fin 14

/-- The active-rank coordinate split used for the Step-B adjoint block. -/
abbrev AdjointActiveRankSplitHilbert :=
  EuclideanSpace ℝ (AdjointRealBlockIndex ⊕ AdjointTailIndex)

noncomputable def activeRankAdjointSplitEquiv :
    ActiveRank ≃ (AdjointRealBlockIndex ⊕ AdjointTailIndex) :=
  (finSumFinEquiv (m := 8) (n := 14)).symm

noncomputable def activeRankToAdjointSplitLinearEquiv :
    FStopActiveRankHilbert ≃ₗ[ℝ] AdjointActiveRankSplitHilbert :=
  ((EuclideanSpace.equiv ActiveRank ℝ).toLinearEquiv).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ activeRankAdjointSplitEquiv.symm).trans
      (EuclideanSpace.equiv
        (AdjointRealBlockIndex ⊕ AdjointTailIndex) ℝ).symm.toLinearEquiv)

theorem activeRankToAdjointSplitLinearEquiv_apply
    (ψ : FStopActiveRankHilbert)
    (i : AdjointRealBlockIndex ⊕ AdjointTailIndex) :
    (activeRankToAdjointSplitLinearEquiv ψ).ofLp i =
      ψ.ofLp (activeRankAdjointSplitEquiv.symm i) := by
  rfl

theorem activeRankToAdjointSplitLinearEquiv_norm
    (ψ : FStopActiveRankHilbert) :
    ‖activeRankToAdjointSplitLinearEquiv ψ‖ = ‖ψ‖ := by
  have hsq : ‖activeRankToAdjointSplitLinearEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : AdjointRealBlockIndex ⊕ AdjointTailIndex => ℝ)
      (activeRankToAdjointSplitLinearEquiv ψ)]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : ActiveRank => ℝ) ψ]
    exact Fintype.sum_equiv activeRankAdjointSplitEquiv.symm
      (fun i : AdjointRealBlockIndex ⊕ AdjointTailIndex =>
        ‖(activeRankToAdjointSplitLinearEquiv ψ).ofLp i‖ ^ 2)
      (fun k : ActiveRank => ‖ψ.ofLp k‖ ^ 2)
      (by
        intro i
        change ‖(activeRankToAdjointSplitLinearEquiv ψ).ofLp i‖ ^ 2 =
          ‖ψ.ofLp (activeRankAdjointSplitEquiv.symm i)‖ ^ 2
        rw [activeRankToAdjointSplitLinearEquiv_apply ψ i])
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖activeRankToAdjointSplitLinearEquiv ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def activeRankToAdjointSplitLinearIsometryEquiv :
    FStopActiveRankHilbert ≃ₗᵢ[ℝ] AdjointActiveRankSplitHilbert :=
  LinearIsometryEquiv.mk activeRankToAdjointSplitLinearEquiv
    activeRankToAdjointSplitLinearEquiv_norm

/-- Extract the adjoint 8-block from the Step-B active-rank split. -/
noncomputable def splitAdjointBlock (ψ : AdjointActiveRankSplitHilbert) :
    EuclideanSpace ℝ AdjointRealBlockIndex :=
  WithLp.equiv 2 _ |>.symm (fun i => ψ.ofLp (Sum.inl i))

theorem splitAdjointBlock_apply (ψ : AdjointActiveRankSplitHilbert)
    (i : AdjointRealBlockIndex) :
    (splitAdjointBlock ψ).ofLp i = ψ.ofLp (Sum.inl i) := by
  rfl

theorem splitAdjointBlock_add
    (ψ φ : AdjointActiveRankSplitHilbert) :
    splitAdjointBlock (ψ + φ) = splitAdjointBlock ψ + splitAdjointBlock φ := by
  ext i
  simp [splitAdjointBlock_apply, PiLp.add_apply]

theorem splitAdjointBlock_smul
    (r : ℝ) (ψ : AdjointActiveRankSplitHilbert) :
    splitAdjointBlock (r • ψ) = r • splitAdjointBlock ψ := by
  ext i
  simp [splitAdjointBlock_apply, PiLp.smul_apply]

theorem splitAdjointBlock_zero :
    splitAdjointBlock (0 : AdjointActiveRankSplitHilbert) = 0 := by
  ext i
  simp [splitAdjointBlock_apply]

noncomputable def splitAdjointActionToFun
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) : AdjointActiveRankSplitHilbert :=
  WithLp.equiv 2 _ |>.symm
    (Sum.elim (fun i => (U (splitAdjointBlock ψ)).ofLp i)
      (fun j => ψ.ofLp (Sum.inr j)))

theorem splitAdjointActionToFun_left_apply
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) (i : AdjointRealBlockIndex) :
    (splitAdjointActionToFun U ψ).ofLp (Sum.inl i) =
      (U (splitAdjointBlock ψ)).ofLp i := by
  rfl

theorem splitAdjointActionToFun_left
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) :
    splitAdjointBlock (splitAdjointActionToFun U ψ) =
      U (splitAdjointBlock ψ) := by
  ext i
  rw [splitAdjointBlock_apply, splitAdjointActionToFun_left_apply]

theorem splitAdjointActionToFun_right
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) (j : AdjointTailIndex) :
    (splitAdjointActionToFun U ψ).ofLp (Sum.inr j) = ψ.ofLp (Sum.inr j) := by
  rfl

noncomputable def splitAdjointActionLinearEquiv
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex) :
    AdjointActiveRankSplitHilbert ≃ₗ[ℝ] AdjointActiveRankSplitHilbert where
  toFun := splitAdjointActionToFun U
  invFun := splitAdjointActionToFun U.symm
  left_inv := by
    intro ψ
    ext i
    cases i with
    | inl i =>
        rw [splitAdjointActionToFun_left_apply, splitAdjointActionToFun_left,
          LinearIsometryEquiv.symm_apply_apply, splitAdjointBlock_apply]
    | inr j =>
        rw [splitAdjointActionToFun_right, splitAdjointActionToFun_right]
  right_inv := by
    intro ψ
    ext i
    cases i with
    | inl i =>
        rw [splitAdjointActionToFun_left_apply, splitAdjointActionToFun_left,
          LinearIsometryEquiv.apply_symm_apply, splitAdjointBlock_apply]
    | inr j =>
        rw [splitAdjointActionToFun_right, splitAdjointActionToFun_right]
  map_add' := by
    intro ψ φ
    ext i
    cases i with
    | inl i =>
        rw [splitAdjointActionToFun_left_apply, PiLp.add_apply,
          splitAdjointActionToFun_left_apply, splitAdjointActionToFun_left_apply,
          splitAdjointBlock_add, map_add]
        simp
    | inr j =>
        rfl
  map_smul' := by
    intro r ψ
    ext i
    cases i with
    | inl i =>
        rw [splitAdjointActionToFun_left_apply, PiLp.smul_apply,
          splitAdjointActionToFun_left_apply, splitAdjointBlock_smul, map_smul]
        simp
    | inr j =>
        rfl

theorem splitAdjointActionLinearEquiv_norm
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) :
    ‖splitAdjointActionLinearEquiv U ψ‖ = ‖ψ‖ := by
  have hleft :
      (∑ i : AdjointRealBlockIndex,
        ‖(splitAdjointActionToFun U ψ).ofLp (Sum.inl i)‖ ^ 2) =
      ∑ i : AdjointRealBlockIndex, ‖ψ.ofLp (Sum.inl i)‖ ^ 2 := by
    rw [show (∑ i : AdjointRealBlockIndex,
          ‖(splitAdjointActionToFun U ψ).ofLp (Sum.inl i)‖ ^ 2) =
        ∑ i : AdjointRealBlockIndex,
          ‖(U (splitAdjointBlock ψ)).ofLp i‖ ^ 2 by
      apply Fintype.sum_congr
      intro i
      rw [splitAdjointActionToFun_left_apply]]
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : AdjointRealBlockIndex => ℝ)
      (U (splitAdjointBlock ψ))]
    rw [U.norm_map]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : AdjointRealBlockIndex => ℝ)
      (splitAdjointBlock ψ)]
    apply Fintype.sum_congr
    intro i
    rw [splitAdjointBlock_apply]
  have hright :
      (∑ j : AdjointTailIndex,
        ‖(splitAdjointActionToFun U ψ).ofLp (Sum.inr j)‖ ^ 2) =
      ∑ j : AdjointTailIndex, ‖ψ.ofLp (Sum.inr j)‖ ^ 2 := by
    apply Fintype.sum_congr
    intro j
    rw [splitAdjointActionToFun_right]
  have hsq : ‖splitAdjointActionLinearEquiv U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : AdjointRealBlockIndex ⊕ AdjointTailIndex => ℝ)
      (splitAdjointActionLinearEquiv U ψ)]
    rw [PiLp.norm_sq_eq_of_L2
      (fun _ : AdjointRealBlockIndex ⊕ AdjointTailIndex => ℝ) ψ]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change
      (∑ a₁ : AdjointRealBlockIndex,
        ‖(splitAdjointActionToFun U ψ).ofLp (Sum.inl a₁)‖ ^ 2) +
        (∑ a₂ : AdjointTailIndex,
          ‖(splitAdjointActionToFun U ψ).ofLp (Sum.inr a₂)‖ ^ 2) =
      (∑ a₁ : AdjointRealBlockIndex, ‖ψ.ofLp (Sum.inl a₁)‖ ^ 2) +
        ∑ a₂ : AdjointTailIndex, ‖ψ.ofLp (Sum.inr a₂)‖ ^ 2
    rw [hleft, hright]
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖splitAdjointActionLinearEquiv U ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def splitAdjointActionLinearIsometryEquiv
    (U : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex) :
    AdjointActiveRankSplitHilbert ≃ₗᵢ[ℝ] AdjointActiveRankSplitHilbert :=
  LinearIsometryEquiv.mk (splitAdjointActionLinearEquiv U)
    (splitAdjointActionLinearEquiv_norm U)

theorem splitAdjointActionLinearIsometryEquiv_one :
    splitAdjointActionLinearIsometryEquiv
      (1 : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ AdjointRealBlockIndex) = 1 := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  cases i with
  | inl i =>
      change (splitAdjointActionToFun
        (1 : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ AdjointRealBlockIndex) ψ).ofLp (Sum.inl i) =
        ψ.ofLp (Sum.inl i)
      rw [splitAdjointActionToFun_left_apply]
      simpa using splitAdjointBlock_apply ψ i
  | inr j =>
      change (splitAdjointActionToFun
        (1 : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ AdjointRealBlockIndex) ψ).ofLp (Sum.inr j) =
        ψ.ofLp (Sum.inr j)
      rw [splitAdjointActionToFun_right]

theorem splitAdjointActionLinearIsometryEquiv_mul
    (U V : EuclideanSpace ℝ AdjointRealBlockIndex ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex) :
    splitAdjointActionLinearIsometryEquiv (U * V) =
      splitAdjointActionLinearIsometryEquiv U *
        splitAdjointActionLinearIsometryEquiv V := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext i
  cases i with
  | inl i =>
      change (splitAdjointActionToFun (U * V) ψ).ofLp (Sum.inl i) =
        (splitAdjointActionToFun U (splitAdjointActionToFun V ψ)).ofLp
          (Sum.inl i)
      rw [splitAdjointActionToFun_left_apply, splitAdjointActionToFun_left_apply,
        splitAdjointActionToFun_left]
      rfl
  | inr j =>
      change (splitAdjointActionToFun (U * V) ψ).ofLp (Sum.inr j) =
        (splitAdjointActionToFun U (splitAdjointActionToFun V ψ)).ofLp
          (Sum.inr j)
      rw [splitAdjointActionToFun_right, splitAdjointActionToFun_right,
        splitAdjointActionToFun_right]

/-- The integrated adjoint action lifted from the 8D Gell-Mann block to the full Step-B split space. -/
noncomputable def splitAdjointRepresentationHom :
    SU3 →* (AdjointActiveRankSplitHilbert ≃ₗᵢ[ℝ] AdjointActiveRankSplitHilbert) where
  toFun := fun g => splitAdjointActionLinearIsometryEquiv (adjointRepresentation g)
  map_one' := by
    rw [map_one]
    exact splitAdjointActionLinearIsometryEquiv_one
  map_mul' := by
    intro g h
    rw [map_mul]
    exact splitAdjointActionLinearIsometryEquiv_mul _ _

/-- The integrated SU(3) adjoint block, placed in the first eight active-rank coordinates. -/
noncomputable def adjoint8ActiveRankLinearIsometryEquiv (g : SU3) :
    FStopActiveRankHilbert ≃ₗᵢ[ℝ] FStopActiveRankHilbert :=
  activeRankToAdjointSplitLinearIsometryEquiv.trans
    ((splitAdjointActionLinearIsometryEquiv (adjointRepresentation g)).trans
      activeRankToAdjointSplitLinearIsometryEquiv.symm)

/-- The checked Step-B integrated adjoint action on active-rank coordinates. -/
noncomputable def adjoint8ActiveRankRepresentationHom :
    SU3 →* (FStopActiveRankHilbert ≃ₗᵢ[ℝ] FStopActiveRankHilbert) :=
  (LinearIsometryEquiv.transportMonoidHom activeRankToAdjointSplitLinearIsometryEquiv).comp
    splitAdjointRepresentationHom

noncomputable def splitAdjointGeneratorToFun
    (L : EuclideanSpace ℝ AdjointRealBlockIndex →ₗ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) : AdjointActiveRankSplitHilbert :=
  WithLp.equiv 2 _ |>.symm
    (Sum.elim (fun i => (L (splitAdjointBlock ψ)).ofLp i)
      (fun _ : AdjointTailIndex => 0))

theorem splitAdjointGeneratorToFun_left_apply
    (L : EuclideanSpace ℝ AdjointRealBlockIndex →ₗ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) (i : AdjointRealBlockIndex) :
    (splitAdjointGeneratorToFun L ψ).ofLp (Sum.inl i) =
      (L (splitAdjointBlock ψ)).ofLp i := by
  rfl

theorem splitAdjointGeneratorToFun_left
    (L : EuclideanSpace ℝ AdjointRealBlockIndex →ₗ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) :
    splitAdjointBlock (splitAdjointGeneratorToFun L ψ) =
      L (splitAdjointBlock ψ) := by
  ext i
  rw [splitAdjointBlock_apply, splitAdjointGeneratorToFun_left_apply]

theorem splitAdjointGeneratorToFun_right
    (L : EuclideanSpace ℝ AdjointRealBlockIndex →ₗ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex)
    (ψ : AdjointActiveRankSplitHilbert) (j : AdjointTailIndex) :
    (splitAdjointGeneratorToFun L ψ).ofLp (Sum.inr j) = 0 := by
  rfl

noncomputable def splitAdjointGeneratorLinearMap
    (L : EuclideanSpace ℝ AdjointRealBlockIndex →ₗ[ℝ]
      EuclideanSpace ℝ AdjointRealBlockIndex) :
    AdjointActiveRankSplitHilbert →ₗ[ℝ] AdjointActiveRankSplitHilbert where
  toFun := splitAdjointGeneratorToFun L
  map_add' := by
    intro ψ φ
    ext i
    cases i with
    | inl i =>
        rw [splitAdjointGeneratorToFun_left_apply, PiLp.add_apply,
          splitAdjointGeneratorToFun_left_apply, splitAdjointGeneratorToFun_left_apply,
          splitAdjointBlock_add, map_add]
        simp
    | inr j =>
        simp [PiLp.add_apply, splitAdjointGeneratorToFun_right]
  map_smul' := by
    intro r ψ
    ext i
    cases i with
    | inl i =>
        rw [splitAdjointGeneratorToFun_left_apply, PiLp.smul_apply,
          splitAdjointGeneratorToFun_left_apply, splitAdjointBlock_smul, map_smul]
        simp
    | inr j =>
        simp [PiLp.smul_apply, splitAdjointGeneratorToFun_right]

/-- The infinitesimal Step-B adjoint generator transported to active-rank coordinates. -/
noncomputable def adjoint8ActiveRankInfinitesimalGenerator :
    FStopActiveRankHilbert →ₗ[ℝ] FStopActiveRankHilbert :=
  activeRankToAdjointSplitLinearEquiv.symm.toLinearMap.comp
    ((splitAdjointGeneratorLinearMap (SU3.su3AdjointGeneratorLinearMap 0)).comp
      activeRankToAdjointSplitLinearEquiv.toLinearMap)

/-- A concrete active-rank witness for the nonzero Step-B adjoint generator. -/
structure SU3ActiveRankInfinitesimalWitness where
  generator : FStopActiveRankHilbert →ₗ[ℝ] FStopActiveRankHilbert
  witness : ∃ ψ : FStopActiveRankHilbert, generator ψ ≠ 0

/-- The Step-B adjoint generator acts nontrivially on the transported active-rank block. -/
noncomputable def adjoint8ActiveRankInfinitesimalWitness :
    SU3ActiveRankInfinitesimalWitness where
  generator := adjoint8ActiveRankInfinitesimalGenerator
  witness := by
    let Ψ : AdjointActiveRankSplitHilbert :=
      WithLp.equiv 2 _ |>.symm
        (Sum.elim (fun i => (SU3.su3AdjointBasisVector 1).ofLp i)
          (fun _ : AdjointTailIndex => 0))
    refine ⟨activeRankToAdjointSplitLinearEquiv.symm Ψ, ?_⟩
    intro hzero
    have hsplit :
        splitAdjointGeneratorLinearMap (SU3.su3AdjointGeneratorLinearMap 0) Ψ = 0 := by
      simpa [adjoint8ActiveRankInfinitesimalGenerator, Ψ, LinearMap.comp_apply] using
        congrArg activeRankToAdjointSplitLinearEquiv hzero
    have hblock := congrArg splitAdjointBlock hsplit
    have hembed : splitAdjointBlock Ψ = SU3.su3AdjointBasisVector 1 := by
      ext i
      rfl
    have hblock' :
        SU3.su3AdjointGeneratorLinearMap 0 (splitAdjointBlock Ψ) = 0 := by
      simpa [splitAdjointGeneratorLinearMap, splitAdjointGeneratorToFun_left,
        splitAdjointBlock_zero] using hblock
    have hbasis2 : SU3.su3AdjointBasisVector 2 = 0 := by
      simpa [hembed, SU3.su3AdjointGeneratorLinearMap_basis_0_1] using hblock'
    have hbasis2_ne_zero : SU3.su3AdjointBasisVector 2 ≠ 0 := by
      intro hbasis2_zero
      have hcoord := congrArg (fun φ : EuclideanSpace ℝ (Fin 8) => φ.ofLp 2) hbasis2_zero
      simp [SU3.su3AdjointBasisVector] at hcoord
    exact hbasis2_ne_zero hbasis2

/-- Transport a 22-dimensional active-rank SU(3) representation to the F-stop subspace. -/
noncomputable def SU3ActiveRankRepresentation.toFStopPhysicalGaugeAction
    (ρ : SU3ActiveRankRepresentation) : FStopPhysicalGaugeAction SU3 where
  unitaryRep :=
    { toFun := fun g =>
        activeRankToFStopPhysicalSubspaceIsometry.symm.trans
          ((ρ.unitaryRep g).trans activeRankToFStopPhysicalSubspaceIsometry)
      map_one' := by
        ext ψ
        simp
      map_mul' := by
        intro g h
        ext ψ
        simp }

theorem SU3ActiveRankRepresentation.toFStopPhysicalGaugeAction_nontrivial
    (ρ : SU3ActiveRankRepresentation) :
    ∃ g : SU3, ∃ ψ : vacuumExcludedFStopSubspace,
      ρ.toFStopPhysicalGaugeAction.unitaryRep g ψ ≠ ψ := by
  rcases ρ.nontrivial with ⟨g, ψ, hψ⟩
  refine ⟨g, activeRankToFStopPhysicalSubspaceIsometry ψ, ?_⟩
  intro h
  apply hψ
  have hsymm := congrArg activeRankToFStopPhysicalSubspaceIsometry.symm h
  simpa [SU3ActiveRankRepresentation.toFStopPhysicalGaugeAction] using hsymm

/-- The finite F-stop physical Hamiltonian commutes with every linear-isometric action. -/
theorem FStopPhysicalHamiltonian_commutes_with_unitary
    (U : vacuumExcludedFStopSubspace ≃ₗᵢ[ℝ] vacuumExcludedFStopSubspace)
    (ψ : vacuumExcludedFStopSubspace) :
    FStopPhysicalHamiltonian (U ψ) = U (FStopPhysicalHamiltonian ψ) := by
  rw [FStopPhysicalHamiltonian_apply, FStopPhysicalHamiltonian_apply]
  simp

/-- Operator-level conjugation invariance of the finite F-stop physical Hamiltonian. -/
theorem FStopPhysicalHamiltonian_conjugation_invariant
    (U : vacuumExcludedFStopSubspace ≃ₗᵢ[ℝ] vacuumExcludedFStopSubspace) :
    conjugateOperator U FStopPhysicalHamiltonian = FStopPhysicalHamiltonian := by
  ext ψ
  dsimp [conjugateOperator]
  rw [FStopPhysicalHamiltonian_apply, FStopPhysicalHamiltonian_apply]
  simp

/-- Gauge-action form of the finite F-stop physical Hamiltonian commutation theorem. -/
theorem FStopPhysicalHamiltonian_commutes_with_gauge_action
    {Γ : Type} [Group Γ] (ρ : FStopPhysicalGaugeAction Γ) (g : Γ)
    (ψ : vacuumExcludedFStopSubspace) :
    FStopPhysicalHamiltonian (ρ.unitaryRep g ψ) =
      ρ.unitaryRep g (FStopPhysicalHamiltonian ψ) :=
  FStopPhysicalHamiltonian_commutes_with_unitary (ρ.unitaryRep g) ψ

/-- The Hamiltonian commutes with any transported nontrivial active-rank SU(3) representation. -/
theorem SU3ActiveRankRepresentation.FStopPhysicalHamiltonian_commutes
    (ρ : SU3ActiveRankRepresentation) (g : SU3)
    (ψ : vacuumExcludedFStopSubspace) :
    FStopPhysicalHamiltonian (ρ.toFStopPhysicalGaugeAction.unitaryRep g ψ) =
      ρ.toFStopPhysicalGaugeAction.unitaryRep g (FStopPhysicalHamiltonian ψ) :=
  FStopPhysicalHamiltonian_commutes_with_gauge_action
    ρ.toFStopPhysicalGaugeAction g ψ

/-- Conjugation invariance for any transported active-rank SU(3) representation. -/
theorem SU3ActiveRankRepresentation.FStopPhysicalHamiltonian_conjugation_invariant
    (ρ : SU3ActiveRankRepresentation) (g : SU3) :
    conjugateOperator (ρ.toFStopPhysicalGaugeAction.unitaryRep g)
        FStopPhysicalHamiltonian = FStopPhysicalHamiltonian :=
  _root_.FStopPhysicalHamiltonian_conjugation_invariant
    (ρ.toFStopPhysicalGaugeAction.unitaryRep g)

/-- Local-SU(3) conjugation invariance, assuming a represented local SU(3) action is supplied. -/
theorem FStopPhysicalHamiltonian_localSU3_conjugation_invariant
    (ρ : FStopPhysicalGaugeAction LocalSU3GaugeTransformation)
    (g : LocalSU3GaugeTransformation) :
    conjugateOperator (ρ.unitaryRep g) FStopPhysicalHamiltonian = FStopPhysicalHamiltonian :=
  FStopPhysicalHamiltonian_conjugation_invariant (ρ.unitaryRep g)

/-- A checked sanity witness: the trivial local SU(3) action satisfies the finite action interface. -/
noncomputable def trivialLocalSU3FStopPhysicalGaugeAction :
    FStopPhysicalGaugeAction LocalSU3GaugeTransformation where
  unitaryRep :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := by
        intro _ _
        rfl }

theorem FStopPhysicalHamiltonian_trivialLocalSU3_conjugation_invariant
    (g : LocalSU3GaugeTransformation) :
    conjugateOperator (trivialLocalSU3FStopPhysicalGaugeAction.unitaryRep g)
        FStopPhysicalHamiltonian = FStopPhysicalHamiltonian :=
  FStopPhysicalHamiltonian_localSU3_conjugation_invariant
    trivialLocalSU3FStopPhysicalGaugeAction g