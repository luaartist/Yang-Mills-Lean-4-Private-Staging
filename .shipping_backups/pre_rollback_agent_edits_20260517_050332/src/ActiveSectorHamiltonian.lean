import ModelHamiltonian
import ProjectionWitnessCertificates

open MillenniumYangMillsDefs Real

/-!
# Periodic Witness Hamiltonian

This file does not replace the existing contiguous projected Hamiltonian. It records
the next proof rung suggested by the period-33 archive: a separate diagonal witness
whose positive-energy sector is the vacuum-excluded periodic witness selector
`33, 66, ..., 726`.

The key point is explicit: the vacuum coordinate `0` is not part of this excitation
subspace, so the positive lower-bound theorem is not allowed to treat the vacuum as
an excited positive-energy state. The legacy `FStop*` names remain available as
compatibility aliases while the public wording migrates to tri-state F-selector
terminology.
-/

namespace ActiveSectorHamiltonian

abbrev FlavorIndex := ProjectionWitnessCertificates.FlavorIndex
abbrev FStopHilbert := EuclideanSpace ℝ FlavorIndex

/-- Canonical non-legacy name for the periodic witness ambient Hilbert space. -/
abbrev PeriodicWitnessHilbert := FStopHilbert

noncomputable def fStopSectorEnergy (i : FlavorIndex) : ℝ :=
  if ProjectionWitnessCertificates.vacuumExcludedActiveIndex i then active_mass_gap else 0

/-- Canonical non-legacy name for the periodic witness sector energy profile. -/
noncomputable abbrev periodicWitnessSectorEnergy := fStopSectorEnergy

noncomputable def FStopHamiltonian : LinearOperator FStopHilbert :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.equiv 2 _ |>.symm
        (fun i : FlavorIndex => fStopSectorEnergy i * (WithLp.equiv 2 _ ψ) i)
      map_add' := by
        intro x y
        ext i
        dsimp [WithLp.equiv]
        change fStopSectorEnergy i * (x.ofLp i + y.ofLp i) =
          fStopSectorEnergy i * x.ofLp i + fStopSectorEnergy i * y.ofLp i
        ring
      map_smul' := by
        intro c x
        ext i
        dsimp [WithLp.equiv]
        change fStopSectorEnergy i * (c * x.ofLp i) =
          c * (fStopSectorEnergy i * x.ofLp i)
        ring }

/-- Canonical non-legacy name for the periodic witness Hamiltonian. -/
noncomputable abbrev PeriodicWitnessHamiltonian := FStopHamiltonian

def vacuumExcludedFStopSubspace : Submodule ℝ FStopHilbert where
  carrier := {ψ | ∀ i, ¬ ProjectionWitnessCertificates.vacuumExcludedActiveIndex i → ψ.ofLp i = 0}
  zero_mem' := by
    intro i _hi
    simp
  add_mem' := by
    intro ψ φ hψ hφ i hi
    simp [hψ i hi, hφ i hi]
  smul_mem' := by
    intro c ψ hψ i hi
    simp [hψ i hi]

/-- Canonical non-legacy name for the vacuum-excluded periodic witness subspace. -/
abbrev vacuumExcludedPeriodicWitnessSubspace := vacuumExcludedFStopSubspace

lemma vacuumExcludedFStopSubspace_condition (ψ : vacuumExcludedFStopSubspace) :
    ∀ i, ¬ ProjectionWitnessCertificates.vacuumExcludedActiveIndex i →
      (ψ : FStopHilbert).ofLp i = 0 :=
  ψ.property

lemma Model4Vacuum_not_mem_vacuumExcludedFStopSubspace :
    Model4Vacuum ∉ vacuumExcludedFStopSubspace := by
  intro hmem
  have h0 := hmem ProjectionWitnessCertificates.idx0
    ProjectionWitnessCertificates.not_vacuumExcludedActiveIndex_zero
  norm_num [Model4Vacuum, WithLp.equiv, ProjectionWitnessCertificates.idx0] at h0
  exact h0 rfl

lemma FStopHamiltonian_apply_active (ψ : FStopHilbert)
    (h_active : ∀ i, ¬ ProjectionWitnessCertificates.vacuumExcludedActiveIndex i → ψ.ofLp i = 0) :
    FStopHamiltonian ψ = active_mass_gap • ψ := by
  ext i
  dsimp [FStopHamiltonian, WithLp.equiv]
  dsimp [fStopSectorEnergy]
  by_cases h : ProjectionWitnessCertificates.vacuumExcludedActiveIndex i
  · simp [h]
  · have hzero := h_active i h
    simp [h, hzero]

lemma FStopHamiltonian_preserves_active (ψ : vacuumExcludedFStopSubspace) :
    FStopHamiltonian (ψ : FStopHilbert) ∈ vacuumExcludedFStopSubspace := by
  intro i hi
  dsimp [FStopHamiltonian, WithLp.equiv]
  have hψ := vacuumExcludedFStopSubspace_condition ψ i hi
  rw [hψ]
  ring

noncomputable def FStopPhysicalHamiltonian :
    LinearOperator vacuumExcludedFStopSubspace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ =>
        ⟨FStopHamiltonian (ψ : FStopHilbert),
          FStopHamiltonian_preserves_active ψ⟩
      map_add' := by
        intro ψ φ
        apply Subtype.ext
        exact map_add FStopHamiltonian (ψ : FStopHilbert) (φ : FStopHilbert)
      map_smul' := by
        intro c ψ
        apply Subtype.ext
        exact map_smul FStopHamiltonian c (ψ : FStopHilbert) }

/-- Canonical non-legacy name for the restricted periodic witness Hamiltonian. -/
noncomputable abbrev PeriodicWitnessPhysicalHamiltonian := FStopPhysicalHamiltonian

lemma FStopPhysicalHamiltonian_apply (ψ : vacuumExcludedFStopSubspace) :
    FStopPhysicalHamiltonian ψ = active_mass_gap • ψ := by
  apply Subtype.ext
  exact FStopHamiltonian_apply_active (ψ : FStopHilbert)
    (vacuumExcludedFStopSubspace_condition ψ)

lemma active_mass_gap_positive : 0 < active_mass_gap := by
  change 0 < 0.8 + 1.0 + 1.0 - 0.1
  norm_num

theorem FStopVacuumExcluded_PhysicalHamiltonian :
    ∃ Δ : ℝ, Δ > 0 ∧ ∀ ψ : vacuumExcludedFStopSubspace,
        Δ * inner ℝ ψ ψ ≤ inner ℝ (FStopPhysicalHamiltonian ψ) ψ := by
  use active_mass_gap
  constructor
  · exact active_mass_gap_positive
  · intro ψ
    rw [FStopPhysicalHamiltonian_apply ψ]
    rw [real_inner_smul_left ψ ψ active_mass_gap]

end ActiveSectorHamiltonian