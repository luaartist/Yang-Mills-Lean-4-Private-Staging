import ModelHamiltonian
import ActiveSectorHamiltonian
import SubspaceReindexing

open MillenniumYangMillsDefs Real

/-!
# Periodic Witness Equivalence

This module upgrades the rank-index bridge into theorem-shaped equivalence data.
It does not assert a continuum claim. It proves that the old contiguous active
index sector and the vacuum-excluded periodic witness sector are equivalent through the
same 22-state rank set, and that the two restricted Hamiltonians intertwine on
rank-matched coordinates. The legacy `FStop*` names remain available as
compatibility aliases while downstream files migrate.
-/

namespace ActiveSectorEquivalence

abbrev FlavorIndex := ProjectionWitnessCertificates.FlavorIndex
abbrev ActiveRank := SubspaceReindexing.ActiveRank
abbrev ContiguousActiveIndex := {i : FlavorIndex // SubspaceReindexing.contiguousActiveIndex i}
abbrev FStopActiveIndex := {i : FlavorIndex // ProjectionWitnessCertificates.vacuumExcludedActiveIndex i}
abbrev ContiguousRestrictedHilbert := EuclideanSpace ℝ ContiguousActiveIndex
abbrev FStopRestrictedHilbert := EuclideanSpace ℝ FStopActiveIndex

/-- Canonical non-legacy name for the periodic witness active-index subtype. -/
abbrev PeriodicWitnessActiveIndex := FStopActiveIndex

/-- Canonical non-legacy name for the periodic witness restricted Hilbert space. -/
abbrev PeriodicWitnessRestrictedHilbert := FStopRestrictedHilbert

def contiguousIndexSubtypeOfRank (k : ActiveRank) : ContiguousActiveIndex :=
  ⟨SubspaceReindexing.contiguousIndexOfRank k,
    (Finset.mem_filter.mp (SubspaceReindexing.contiguousIndexOfRank_mem k)).2⟩

def fStopIndexSubtypeOfRank (k : ActiveRank) : FStopActiveIndex :=
  ⟨SubspaceReindexing.periodicActiveIndexOfRank k,
    (Finset.mem_filter.mp (SubspaceReindexing.periodicActiveIndexOfRank_mem k)).2⟩

theorem contiguousIndexSubtypeOfRank_bijective :
    Function.Bijective contiguousIndexSubtypeOfRank := by
  constructor
  · intro a b h
    apply SubspaceReindexing.contiguousIndexOfRank_injective
    exact congrArg Subtype.val h
  · intro i
    have hi_mem : (i : FlavorIndex) ∈ SubspaceReindexing.contiguousActiveIndices := by
      have hi_contig : PeriodicWitnessReindexing.contiguousActiveIndex (i : FlavorIndex) := by
        simpa [SubspaceReindexing.contiguousActiveIndex] using i.property
      simpa [SubspaceReindexing.contiguousActiveIndices,
        PeriodicWitnessReindexing.contiguousActiveIndices,
        PeriodicWitnessReindexing.contiguousActiveIndex,
        FStopReindexWitness.contiguousPhysicalIndices] using hi_contig
    have hi_image :
        (i : FlavorIndex) ∈ Finset.univ.image SubspaceReindexing.contiguousIndexOfRank := by
      rw [SubspaceReindexing.contiguousIndexOfRank_image_eq_contiguousActiveIndices]
      exact hi_mem
    rcases Finset.mem_image.mp hi_image with ⟨k, _hk_univ, hk⟩
    use k
    apply Subtype.ext
    exact hk

theorem fStopIndexSubtypeOfRank_bijective :
    Function.Bijective fStopIndexSubtypeOfRank := by
  constructor
  · intro a b h
    apply SubspaceReindexing.periodicActiveIndexOfRank_injective
    exact congrArg Subtype.val h
  · intro i
    have hi_mem :
        (i : FlavorIndex) ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices := by
      simp [ProjectionWitnessCertificates.vacuumExcludedActiveIndices, i.property]
    have hi_image :
        (i : FlavorIndex) ∈ Finset.univ.image SubspaceReindexing.periodicActiveIndexOfRank := by
      rw [SubspaceReindexing.periodicActiveIndexOfRank_image_eq_vacuumExcludedActiveIndices]
      exact hi_mem
    rcases Finset.mem_image.mp hi_image with ⟨k, _hk_univ, hk⟩
    use k
    apply Subtype.ext
    exact hk

noncomputable def contiguousRankEquiv : ActiveRank ≃ ContiguousActiveIndex :=
  Equiv.ofBijective contiguousIndexSubtypeOfRank contiguousIndexSubtypeOfRank_bijective

noncomputable def fStopRankEquiv : ActiveRank ≃ FStopActiveIndex :=
  Equiv.ofBijective fStopIndexSubtypeOfRank fStopIndexSubtypeOfRank_bijective

/-- Canonical non-legacy name for the periodic witness rank equivalence. -/
noncomputable abbrev periodicWitnessRankEquiv := fStopRankEquiv

noncomputable def contiguousToFStopIndexEquiv : ContiguousActiveIndex ≃ FStopActiveIndex :=
  contiguousRankEquiv.symm.trans fStopRankEquiv

/-- Canonical non-legacy name for the contiguous-to-periodic-witness index equivalence. -/
noncomputable abbrev contiguousToPeriodicWitnessIndexEquiv := contiguousToFStopIndexEquiv

noncomputable def contiguousToFStopRestrictedLinearEquiv :
    ContiguousRestrictedHilbert ≃ₗ[ℝ] FStopRestrictedHilbert :=
  ((EuclideanSpace.equiv ContiguousActiveIndex ℝ).toLinearEquiv).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ contiguousToFStopIndexEquiv.symm).trans
      (EuclideanSpace.equiv FStopActiveIndex ℝ).symm.toLinearEquiv)

theorem contiguousToFStopRestrictedLinearEquiv_apply
    (ψ : ContiguousRestrictedHilbert) (i : FStopActiveIndex) :
    (contiguousToFStopRestrictedLinearEquiv ψ).ofLp i =
      ψ.ofLp (contiguousToFStopIndexEquiv.symm i) := by
  rfl

theorem contiguousToFStopRestrictedLinearEquiv_norm
    (ψ : ContiguousRestrictedHilbert) :
    ‖contiguousToFStopRestrictedLinearEquiv ψ‖ = ‖ψ‖ := by
  have hsq : ‖contiguousToFStopRestrictedLinearEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : FStopActiveIndex => ℝ)
      (contiguousToFStopRestrictedLinearEquiv ψ)]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : ContiguousActiveIndex => ℝ) ψ]
    exact Fintype.sum_equiv contiguousToFStopIndexEquiv.symm
      (fun i : FStopActiveIndex => ‖(contiguousToFStopRestrictedLinearEquiv ψ).ofLp i‖ ^ 2)
      (fun j : ContiguousActiveIndex => ‖ψ.ofLp j‖ ^ 2)
      (by
        intro i
        change ‖(contiguousToFStopRestrictedLinearEquiv ψ).ofLp i‖ ^ 2 =
          ‖ψ.ofLp (contiguousToFStopIndexEquiv.symm i)‖ ^ 2
        rw [contiguousToFStopRestrictedLinearEquiv_apply ψ i])
  have habs := (sq_eq_sq_iff_abs_eq_abs ‖contiguousToFStopRestrictedLinearEquiv ψ‖ ‖ψ‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def contiguousToFStopRestrictedLinearIsometryEquiv :
    ContiguousRestrictedHilbert ≃ₗᵢ[ℝ] FStopRestrictedHilbert :=
  LinearIsometryEquiv.mk contiguousToFStopRestrictedLinearEquiv
    contiguousToFStopRestrictedLinearEquiv_norm

/-- Canonical non-legacy name for the restricted Hilbert-space witness isometry. -/
noncomputable abbrev contiguousToPeriodicWitnessRestrictedLinearIsometryEquiv :=
  contiguousToFStopRestrictedLinearIsometryEquiv

theorem contiguousToFStopRestrictedLinearIsometryEquiv_norm_map
    (ψ : ContiguousRestrictedHilbert) :
    ‖contiguousToFStopRestrictedLinearIsometryEquiv ψ‖ = ‖ψ‖ :=
  contiguousToFStopRestrictedLinearIsometryEquiv.norm_map ψ

theorem fStopToContiguousRestrictedLinearIsometryEquiv_norm_map
    (ψ : FStopRestrictedHilbert) :
    ‖contiguousToFStopRestrictedLinearIsometryEquiv.symm ψ‖ = ‖ψ‖ :=
  contiguousToFStopRestrictedLinearIsometryEquiv.symm.norm_map ψ

noncomputable def contiguousSubspaceToRestrictedCoordinates :
    activePhysicalSubspace →ₗ[ℝ] ContiguousRestrictedHilbert where
  toFun := fun ψ => WithLp.equiv 2 _ |>.symm
    (fun i : ContiguousActiveIndex =>
      (ψ : EuclideanSpace ℝ (Fin 729)).ofLp (i : FlavorIndex))
  map_add' := by
    intro ψ φ
    ext i
    rfl
  map_smul' := by
    intro c ψ
    ext i
    rfl

theorem contiguousSubspaceToRestrictedCoordinates_apply
    (ψ : activePhysicalSubspace) (i : ContiguousActiveIndex) :
    (contiguousSubspaceToRestrictedCoordinates ψ).ofLp i =
      (ψ : EuclideanSpace ℝ (Fin 729)).ofLp (i : FlavorIndex) := by
  rfl

noncomputable def fStopSubspaceToRestrictedCoordinates :
    ActiveSectorHamiltonian.vacuumExcludedFStopSubspace →ₗ[ℝ] FStopRestrictedHilbert where
  toFun := fun ψ => WithLp.equiv 2 _ |>.symm
    (fun i : FStopActiveIndex =>
      (ψ : ActiveSectorHamiltonian.FStopHilbert).ofLp (i : FlavorIndex))
  map_add' := by
    intro ψ φ
    ext i
    rfl
  map_smul' := by
    intro c ψ
    ext i
    rfl

/-- Canonical non-legacy name for witness-sector coordinate restriction. -/
noncomputable abbrev periodicWitnessSubspaceToRestrictedCoordinates :=
  fStopSubspaceToRestrictedCoordinates

theorem fStopSubspaceToRestrictedCoordinates_apply
    (ψ : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace) (i : FStopActiveIndex) :
    (fStopSubspaceToRestrictedCoordinates ψ).ofLp i =
      (ψ : ActiveSectorHamiltonian.FStopHilbert).ofLp (i : FlavorIndex) := by
  rfl

noncomputable def contiguousRestrictedCoordinatesToSubspace :
    ContiguousRestrictedHilbert →ₗ[ℝ] activePhysicalSubspace where
  toFun := fun ψ =>
    ⟨WithLp.equiv 2 _ |>.symm
      (fun i : FlavorIndex =>
        if h : SubspaceReindexing.contiguousActiveIndex i then ψ.ofLp ⟨i, h⟩ else 0), by
      intro i hi
      dsimp [WithLp.equiv]
      have hnot : ¬ SubspaceReindexing.contiguousActiveIndex i := by
        dsimp [SubspaceReindexing.contiguousActiveIndex]
        exact Nat.not_le_of_lt hi
      simp [hnot]⟩
  map_add' := by
    intro ψ φ
    apply Subtype.ext
    ext i
    dsimp [WithLp.equiv]
    by_cases h : SubspaceReindexing.contiguousActiveIndex i <;> simp [h]
  map_smul' := by
    intro c ψ
    apply Subtype.ext
    ext i
    dsimp [WithLp.equiv]
    by_cases h : SubspaceReindexing.contiguousActiveIndex i <;> simp [h]

theorem contiguousRestrictedCoordinatesToSubspace_apply
    (ψ : ContiguousRestrictedHilbert) (i : ContiguousActiveIndex) :
    (contiguousRestrictedCoordinatesToSubspace ψ : EuclideanSpace ℝ (Fin 729)).ofLp
        (i : FlavorIndex) = ψ.ofLp i := by
  dsimp [contiguousRestrictedCoordinatesToSubspace, WithLp.equiv]
  simp [i.property]

noncomputable def fStopRestrictedCoordinatesToSubspace :
    FStopRestrictedHilbert →ₗ[ℝ] ActiveSectorHamiltonian.vacuumExcludedFStopSubspace where
  toFun := fun ψ =>
    ⟨WithLp.equiv 2 _ |>.symm
      (fun i : FlavorIndex =>
        if h : ProjectionWitnessCertificates.vacuumExcludedActiveIndex i then ψ.ofLp ⟨i, h⟩ else 0), by
      intro i hi
      dsimp [WithLp.equiv]
      simp [hi]⟩
  map_add' := by
    intro ψ φ
    apply Subtype.ext
    ext i
    dsimp [WithLp.equiv]
    by_cases h : ProjectionWitnessCertificates.vacuumExcludedActiveIndex i <;> simp [h]
  map_smul' := by
    intro c ψ
    apply Subtype.ext
    ext i
    dsimp [WithLp.equiv]
    by_cases h : ProjectionWitnessCertificates.vacuumExcludedActiveIndex i <;> simp [h]

/-- Canonical non-legacy name for expanding witness coordinates back to the subspace. -/
noncomputable abbrev periodicWitnessRestrictedCoordinatesToSubspace :=
  fStopRestrictedCoordinatesToSubspace

theorem fStopRestrictedCoordinatesToSubspace_apply
    (ψ : FStopRestrictedHilbert) (i : FStopActiveIndex) :
    (fStopRestrictedCoordinatesToSubspace ψ : ActiveSectorHamiltonian.FStopHilbert).ofLp
        (i : FlavorIndex) = ψ.ofLp i := by
  dsimp [fStopRestrictedCoordinatesToSubspace, WithLp.equiv]
  simp [i.property]

theorem contiguous_restrict_expand (ψ : ContiguousRestrictedHilbert) :
    contiguousSubspaceToRestrictedCoordinates
      (contiguousRestrictedCoordinatesToSubspace ψ) = ψ := by
  ext i
  rw [contiguousSubspaceToRestrictedCoordinates_apply,
    contiguousRestrictedCoordinatesToSubspace_apply]

theorem fStop_restrict_expand (ψ : FStopRestrictedHilbert) :
    fStopSubspaceToRestrictedCoordinates
      (fStopRestrictedCoordinatesToSubspace ψ) = ψ := by
  ext i
  rw [fStopSubspaceToRestrictedCoordinates_apply,
    fStopRestrictedCoordinatesToSubspace_apply]

theorem contiguous_expand_restrict (ψ : activePhysicalSubspace) :
    contiguousRestrictedCoordinatesToSubspace
      (contiguousSubspaceToRestrictedCoordinates ψ) = ψ := by
  apply Subtype.ext
  ext i
  by_cases h : SubspaceReindexing.contiguousActiveIndex i
  · rw [show i = ((⟨i, h⟩ : ContiguousActiveIndex) : FlavorIndex) by rfl]
    rw [contiguousRestrictedCoordinatesToSubspace_apply,
      contiguousSubspaceToRestrictedCoordinates_apply]
  · have hlt : i.val < 707 := by
      dsimp [SubspaceReindexing.contiguousActiveIndex] at h
      exact lt_of_not_ge h
    have hψ := activePhysicalSubspace_condition ψ i hlt
    dsimp [contiguousRestrictedCoordinatesToSubspace, WithLp.equiv]
    simp [h, hψ]

theorem fStop_expand_restrict
    (ψ : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace) :
    fStopRestrictedCoordinatesToSubspace
      (fStopSubspaceToRestrictedCoordinates ψ) = ψ := by
  apply Subtype.ext
  ext i
  by_cases h : ProjectionWitnessCertificates.vacuumExcludedActiveIndex i
  · rw [show i = ((⟨i, h⟩ : FStopActiveIndex) : FlavorIndex) by rfl]
    rw [fStopRestrictedCoordinatesToSubspace_apply,
      fStopSubspaceToRestrictedCoordinates_apply]
  · have hψ := ActiveSectorHamiltonian.vacuumExcludedFStopSubspace_condition ψ i h
    dsimp [fStopRestrictedCoordinatesToSubspace, WithLp.equiv]
    simp [h, hψ]

noncomputable def contiguousSubspaceRestrictedLinearEquiv :
    activePhysicalSubspace ≃ₗ[ℝ] ContiguousRestrictedHilbert where
  toFun := contiguousSubspaceToRestrictedCoordinates
  invFun := contiguousRestrictedCoordinatesToSubspace
  left_inv := contiguous_expand_restrict
  right_inv := contiguous_restrict_expand
  map_add' := by
    intro ψ φ
    exact map_add contiguousSubspaceToRestrictedCoordinates ψ φ
  map_smul' := by
    intro c ψ
    exact map_smul contiguousSubspaceToRestrictedCoordinates c ψ

noncomputable def fStopSubspaceRestrictedLinearEquiv :
    ActiveSectorHamiltonian.vacuumExcludedFStopSubspace ≃ₗ[ℝ] FStopRestrictedHilbert where
  toFun := fStopSubspaceToRestrictedCoordinates
  invFun := fStopRestrictedCoordinatesToSubspace
  left_inv := fStop_expand_restrict
  right_inv := fStop_restrict_expand
  map_add' := by
    intro ψ φ
    exact map_add fStopSubspaceToRestrictedCoordinates ψ φ
  map_smul' := by
    intro c ψ
    exact map_smul fStopSubspaceToRestrictedCoordinates c ψ

theorem contiguousSubspaceRestrictedLinearEquiv_norm
    (ψ : activePhysicalSubspace) :
    ‖contiguousSubspaceRestrictedLinearEquiv ψ‖ = ‖ψ‖ := by
  change ‖contiguousSubspaceToRestrictedCoordinates ψ‖ =
    ‖(ψ : EuclideanSpace ℝ (Fin 729))‖
  have hsq : ‖contiguousSubspaceToRestrictedCoordinates ψ‖ ^ 2 =
      ‖(ψ : EuclideanSpace ℝ (Fin 729))‖ ^ 2 := by
    let f : FlavorIndex → ℝ := fun i => ‖(ψ : EuclideanSpace ℝ (Fin 729)).ofLp i‖ ^ 2
    have hrestrict : ‖contiguousSubspaceToRestrictedCoordinates ψ‖ ^ 2 =
        ∑ i : ContiguousActiveIndex,
          ‖(contiguousSubspaceToRestrictedCoordinates ψ).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : ContiguousActiveIndex => ℝ)
        (contiguousSubspaceToRestrictedCoordinates ψ)
    have hambient : ‖(ψ : EuclideanSpace ℝ (Fin 729))‖ ^ 2 =
        ∑ i : FlavorIndex, f i := by
      simpa [f] using PiLp.norm_sq_eq_of_L2 (fun _ : FlavorIndex => ℝ)
        (ψ : EuclideanSpace ℝ (Fin 729))
    have hfull : (∑ i : FlavorIndex, f i) =
        ∑ i ∈ SubspaceReindexing.contiguousActiveIndices, f i := by
      calc
        (∑ i : FlavorIndex, f i) =
            ∑ i : FlavorIndex,
              if SubspaceReindexing.contiguousActiveIndex i then f i else 0 := by
          apply Finset.sum_congr rfl
          intro i _hi
          by_cases h : SubspaceReindexing.contiguousActiveIndex i
          · simp [h]
          · have hlt : i.val < 707 := by
              dsimp [SubspaceReindexing.contiguousActiveIndex] at h
              exact lt_of_not_ge h
            have hψ := activePhysicalSubspace_condition ψ i hlt
            simp [h, f, hψ]
        _ = ∑ i ∈ Finset.univ.filter SubspaceReindexing.contiguousActiveIndex, f i := by
          rw [← Finset.sum_filter]
        _ = ∑ i ∈ SubspaceReindexing.contiguousActiveIndices, f i := rfl
    have hsub :
        ∑ i ∈ SubspaceReindexing.contiguousActiveIndices, f i =
          ∑ i : ContiguousActiveIndex, f (i : FlavorIndex) := by
      exact Finset.sum_subtype SubspaceReindexing.contiguousActiveIndices
        (by
          intro i
          change i ∈ FStopReindexWitness.contiguousPhysicalIndices ↔
            FStopReindexWitness.contiguousPhysicalIndex i
          simp [FStopReindexWitness.contiguousPhysicalIndices]) f
    calc
      ‖contiguousSubspaceToRestrictedCoordinates ψ‖ ^ 2 =
          ∑ i : ContiguousActiveIndex,
            ‖(contiguousSubspaceToRestrictedCoordinates ψ).ofLp i‖ ^ 2 := hrestrict
      _ =
          ∑ i : ContiguousActiveIndex, f (i : FlavorIndex) := by
        apply Fintype.sum_congr
        intro i
        simp [f, contiguousSubspaceToRestrictedCoordinates_apply]
      _ = ∑ i ∈ SubspaceReindexing.contiguousActiveIndices, f i := hsub.symm
      _ = ∑ i : FlavorIndex, f i := hfull.symm
      _ = ‖(ψ : EuclideanSpace ℝ (Fin 729))‖ ^ 2 := hambient.symm
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖contiguousSubspaceToRestrictedCoordinates ψ‖
    ‖(ψ : EuclideanSpace ℝ (Fin 729))‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

theorem fStopSubspaceRestrictedLinearEquiv_norm
    (ψ : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace) :
    ‖fStopSubspaceRestrictedLinearEquiv ψ‖ = ‖ψ‖ := by
  change ‖fStopSubspaceToRestrictedCoordinates ψ‖ =
    ‖(ψ : ActiveSectorHamiltonian.FStopHilbert)‖
  have hsq : ‖fStopSubspaceToRestrictedCoordinates ψ‖ ^ 2 =
      ‖(ψ : ActiveSectorHamiltonian.FStopHilbert)‖ ^ 2 := by
    let f : FlavorIndex → ℝ := fun i => ‖(ψ : ActiveSectorHamiltonian.FStopHilbert).ofLp i‖ ^ 2
    have hrestrict : ‖fStopSubspaceToRestrictedCoordinates ψ‖ ^ 2 =
        ∑ i : FStopActiveIndex,
          ‖(fStopSubspaceToRestrictedCoordinates ψ).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : FStopActiveIndex => ℝ)
        (fStopSubspaceToRestrictedCoordinates ψ)
    have hambient : ‖(ψ : ActiveSectorHamiltonian.FStopHilbert)‖ ^ 2 =
        ∑ i : FlavorIndex, f i := by
      simpa [f] using PiLp.norm_sq_eq_of_L2 (fun _ : FlavorIndex => ℝ)
        (ψ : ActiveSectorHamiltonian.FStopHilbert)
    have hfull : (∑ i : FlavorIndex, f i) =
        ∑ i ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices, f i := by
      calc
        (∑ i : FlavorIndex, f i) =
            ∑ i : FlavorIndex,
              if ProjectionWitnessCertificates.vacuumExcludedActiveIndex i then f i else 0 := by
          apply Finset.sum_congr rfl
          intro i _hi
          by_cases h : ProjectionWitnessCertificates.vacuumExcludedActiveIndex i
          · simp [h]
          · have hψ := ActiveSectorHamiltonian.vacuumExcludedFStopSubspace_condition ψ i h
            simp [h, f, hψ]
        _ = ∑ i ∈ Finset.univ.filter ProjectionWitnessCertificates.vacuumExcludedActiveIndex, f i := by
          rw [← Finset.sum_filter]
        _ = ∑ i ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices, f i := rfl
    have hsub :
        ∑ i ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices, f i =
          ∑ i : FStopActiveIndex, f (i : FlavorIndex) := by
      exact Finset.sum_subtype ProjectionWitnessCertificates.vacuumExcludedActiveIndices
        (by intro i; simp [ProjectionWitnessCertificates.vacuumExcludedActiveIndices]) f
    calc
      ‖fStopSubspaceToRestrictedCoordinates ψ‖ ^ 2 =
          ∑ i : FStopActiveIndex,
            ‖(fStopSubspaceToRestrictedCoordinates ψ).ofLp i‖ ^ 2 := hrestrict
      _ =
          ∑ i : FStopActiveIndex, f (i : FlavorIndex) := by
        apply Fintype.sum_congr
        intro i
        simp [f, fStopSubspaceToRestrictedCoordinates_apply]
      _ = ∑ i ∈ ProjectionWitnessCertificates.vacuumExcludedActiveIndices, f i := hsub.symm
      _ = ∑ i : FlavorIndex, f i := hfull.symm
      _ = ‖(ψ : ActiveSectorHamiltonian.FStopHilbert)‖ ^ 2 := hambient.symm
  have habs := (sq_eq_sq_iff_abs_eq_abs
    ‖fStopSubspaceToRestrictedCoordinates ψ‖
    ‖(ψ : ActiveSectorHamiltonian.FStopHilbert)‖).mp hsq
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

noncomputable def contiguousSubspaceRestrictedLinearIsometryEquiv :
    activePhysicalSubspace ≃ₗᵢ[ℝ] ContiguousRestrictedHilbert :=
  LinearIsometryEquiv.mk contiguousSubspaceRestrictedLinearEquiv
    contiguousSubspaceRestrictedLinearEquiv_norm

noncomputable def fStopSubspaceRestrictedLinearIsometryEquiv :
    ActiveSectorHamiltonian.vacuumExcludedFStopSubspace ≃ₗᵢ[ℝ] FStopRestrictedHilbert :=
  LinearIsometryEquiv.mk fStopSubspaceRestrictedLinearEquiv
    fStopSubspaceRestrictedLinearEquiv_norm

/-- Canonical non-legacy name for the witness-subspace coordinate isometry. -/
noncomputable abbrev periodicWitnessSubspaceRestrictedLinearIsometryEquiv :=
  fStopSubspaceRestrictedLinearIsometryEquiv

noncomputable def contiguousToFStopPhysicalSubspaceIsometry :
    activePhysicalSubspace ≃ₗᵢ[ℝ]
      ActiveSectorHamiltonian.vacuumExcludedFStopSubspace :=
  (LinearIsometryEquiv.trans contiguousSubspaceRestrictedLinearIsometryEquiv
    contiguousToFStopRestrictedLinearIsometryEquiv).trans
      fStopSubspaceRestrictedLinearIsometryEquiv.symm

/-- Canonical non-legacy name for the physical witness-space isometry. -/
noncomputable abbrev contiguousToPeriodicWitnessPhysicalSubspaceIsometry :=
  contiguousToFStopPhysicalSubspaceIsometry

theorem contiguousToFStopPhysicalSubspaceIsometry_norm_map
    (ψ : activePhysicalSubspace) :
    ‖contiguousToFStopPhysicalSubspaceIsometry ψ‖ = ‖ψ‖ :=
  contiguousToFStopPhysicalSubspaceIsometry.norm_map ψ

theorem fStopToContiguousPhysicalSubspaceIsometry_norm_map
    (ψ : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace) :
    ‖contiguousToFStopPhysicalSubspaceIsometry.symm ψ‖ = ‖ψ‖ :=
  contiguousToFStopPhysicalSubspaceIsometry.symm.norm_map ψ

theorem contiguousToFStopPhysicalSubspaceIsometry_restrict
    (ψ : activePhysicalSubspace) :
    fStopSubspaceToRestrictedCoordinates
        (contiguousToFStopPhysicalSubspaceIsometry ψ) =
      contiguousToFStopRestrictedLinearIsometryEquiv
        (contiguousSubspaceToRestrictedCoordinates ψ) := by
  dsimp [contiguousToFStopPhysicalSubspaceIsometry]
  change fStopSubspaceToRestrictedCoordinates
      (fStopRestrictedCoordinatesToSubspace
        (contiguousToFStopRestrictedLinearIsometryEquiv
          (contiguousSubspaceToRestrictedCoordinates ψ))) =
    contiguousToFStopRestrictedLinearIsometryEquiv
      (contiguousSubspaceToRestrictedCoordinates ψ)
  rw [fStop_restrict_expand]

theorem restrictedUnitary_matches_coordinateRestrictions
    (ψc : activePhysicalSubspace)
    (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace)
    (hcoord : ∀ k : ActiveRank,
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k)) :
    contiguousToFStopRestrictedLinearIsometryEquiv
        (contiguousSubspaceToRestrictedCoordinates ψc) =
      fStopSubspaceToRestrictedCoordinates ψf := by
  ext i
  let k : ActiveRank := fStopRankEquiv.symm i
  have hf_subtype : fStopIndexSubtypeOfRank k = i := by
    dsimp [k]
    exact fStopRankEquiv.apply_symm_apply i
  have hf_val : SubspaceReindexing.periodicActiveIndexOfRank k = (i : FlavorIndex) :=
    congrArg Subtype.val hf_subtype
  have hc_subtype : contiguousToFStopIndexEquiv.symm i = contiguousIndexSubtypeOfRank k := by
    dsimp [contiguousToFStopIndexEquiv, k]
    rfl
  have hc_val : (contiguousToFStopIndexEquiv.symm i : FlavorIndex) =
      SubspaceReindexing.contiguousIndexOfRank k :=
    congrArg Subtype.val hc_subtype
  change (contiguousToFStopRestrictedLinearEquiv
        (contiguousSubspaceToRestrictedCoordinates ψc)).ofLp i =
      (fStopSubspaceToRestrictedCoordinates ψf).ofLp i
  rw [contiguousToFStopRestrictedLinearEquiv_apply,
    fStopSubspaceToRestrictedCoordinates_apply,
    contiguousSubspaceToRestrictedCoordinates_apply]
  rw [hc_val, ← hf_val]
  exact (hcoord k).symm

theorem contiguousRank_sector_energy (k : ActiveRank) :
    sector_energy (SubspaceReindexing.contiguousIndexOfRank k) = active_mass_gap := by
  dsimp [SubspaceReindexing.contiguousIndexOfRank,
    PeriodicWitnessReindexing.contiguousIndexOfRank,
    FStopReindexWitness.contiguousIndexOfRank, sector_energy, active_mass_gap]
  split_ifs with h_zero h_conf
  · have hv := congrArg Fin.val h_zero
    norm_num [ProjectionWitnessCertificates.totalStates] at hv
  · omega
  · rfl

theorem fStopRank_sector_energy (k : ActiveRank) :
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) = active_mass_gap := by
  dsimp [ActiveSectorHamiltonian.fStopSectorEnergy]
  have h_active :=
    (Finset.mem_filter.mp (SubspaceReindexing.periodicActiveIndexOfRank_mem k)).2
  simp [h_active]

theorem rankIndexedHamiltonianWeights_equal (k : ActiveRank) :
    ActiveSectorHamiltonian.fStopSectorEnergy
      (SubspaceReindexing.periodicActiveIndexOfRank k) =
        sector_energy (SubspaceReindexing.contiguousIndexOfRank k) := by
  rw [fStopRank_sector_energy k, contiguousRank_sector_energy k]

theorem rankCoordinate_physicalHamiltonians_intertwine
    (ψc : activePhysicalSubspace)
    (ψf : ActiveSectorHamiltonian.vacuumExcludedFStopSubspace)
    (hcoord : ∀ k : ActiveRank,
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k)) :
    ∀ k : ActiveRank,
      (ActiveSectorHamiltonian.FStopPhysicalHamiltonian ψf :
          ActiveSectorHamiltonian.FStopHilbert).ofLp
          (SubspaceReindexing.periodicActiveIndexOfRank k) =
        (Model4PhysicalHamiltonian ψc : EuclideanSpace ℝ (Fin 729)).ofLp
          (SubspaceReindexing.contiguousIndexOfRank k) := by
  intro k
  rw [ActiveSectorHamiltonian.FStopPhysicalHamiltonian_apply ψf,
    Model4PhysicalHamiltonian_apply ψc]
  change active_mass_gap *
      (ψf : ActiveSectorHamiltonian.FStopHilbert).ofLp
        (SubspaceReindexing.periodicActiveIndexOfRank k) =
    active_mass_gap *
      (ψc : EuclideanSpace ℝ (Fin 729)).ofLp
        (SubspaceReindexing.contiguousIndexOfRank k)
  rw [hcoord k]

end ActiveSectorEquivalence