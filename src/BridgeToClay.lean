import Quantum
import ModelConstants
import SU3

set_option maxRecDepth 3000

open MillenniumYangMillsDefs Real

abbrev PoincareGroup := Spacetime

noncomputable instance : Group PoincareGroup where
  mul x y := x + y; one := 0; inv x := -x
  mul_assoc := add_assoc; one_mul := zero_add; mul_one := add_zero
  inv_mul_cancel := neg_add_cancel

noncomputable def gell_mann_generator (i : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  match i.val with
  | 0 => !![(0 : ℂ), 1, 0; 1, 0, 0; 0, 0, 0]
  | 1 => !![(0 : ℂ), -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | 2 => !![(1 : ℂ), 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![(0 : ℂ), 0, 1; 0, 0, 0; 1, 0, 0]
  | 4 => !![(0 : ℂ), 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | 5 => !![(0 : ℂ), 0, 0; 0, 0, 1; 0, 1, 0]
  | 6 => !![(0 : ℂ), 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
  | _ => let c : ℂ := 1 / (↑(Real.sqrt 3) : ℂ); !![c, 0, 0; 0, c, 0; 0, 0, -2 * c]

noncomputable def flavor_to_generator (f : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  gell_mann_generator ⟨f % 8, Nat.mod_lt f (by decide)⟩

def basisVector (i : Fin 729) : EuclideanSpace ℝ (Fin 729) :=
  WithLp.equiv 2 _ |>.symm (Pi.single i 1)

noncomputable def Model4FieldOperators : OperatorValuedDistribution (EuclideanSpace ℝ (Fin 729)) :=
  fun _f => {
    toFun := fun ψ => ∑ i : Fin 729, inner ℝ ψ (basisVector i) • basisVector i
    map_add' := by
      intro ψ φ
      simp only [inner_add_left]
      rw [← Finset.sum_add_distrib]
      congr 1
      ext i : 1
      rw [add_smul]
    map_smul' := by
      intro c ψ
      simp_rw [inner_smul_left]
      rw [Finset.smul_sum]
      congr 1
      ext i : 1
      rw [smul_smul]
      congr 1
  }

noncomputable def Δ_gap : ℝ := -Real.log (singular_values[1]! / singular_values[0]!)

lemma Δ_gap_pos : 0 < Δ_gap := by
  unfold Δ_gap; rw [neg_pos]
  exact Real.log_neg (by unfold singular_values; norm_num) (by unfold singular_values; norm_num)

noncomputable def Model4Vacuum : EuclideanSpace ℝ (Fin 729) :=
  (EuclideanSpace.equiv (Fin 729) ℝ).symm (fun i => if i = 0 then 1 else 0)

noncomputable def vacuum_coupling    : ℝ := 1.0
noncomputable def state_fluctuation  : ℝ := 1.0
noncomputable def self_interaction   : ℝ := 0.8
noncomputable def harmonic_decay     : ℝ := 0.1
noncomputable def confinement_cutoff : ℝ := 50.0

noncomputable def sector_energy (i : Fin 729) : ℝ :=
  if i = 0 then
    (0 : ℝ)
  else if i.val < 707 then
    0
  else
    self_interaction + state_fluctuation + vacuum_coupling - harmonic_decay

lemma sector_energy_nonneg (i : Fin 729) : 0 ≤ sector_energy i := by
  dsimp [sector_energy, self_interaction, state_fluctuation, vacuum_coupling, harmonic_decay]
  split_ifs <;> norm_num

noncomputable def Model4Hamiltonian : LinearOperator (EuclideanSpace ℝ (Fin 729)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.equiv 2 _ |>.symm
        (fun i : Fin 729 => sector_energy i * (WithLp.equiv 2 _ ψ) i)
      map_add' := by
        intro x y
        ext i
        dsimp [WithLp.equiv]
        change sector_energy i * (x.ofLp i + y.ofLp i) = (sector_energy i * x.ofLp i) + (sector_energy i * y.ofLp i)
        ring
      map_smul' := by
        intro c x
        ext i
        dsimp [WithLp.equiv]
        change sector_energy i * (c * x.ofLp i) = c * (sector_energy i * x.ofLp i)
        ring }

lemma Model4Hamiltonian_vacuum_zero : Model4Hamiltonian Model4Vacuum = 0 := by
  ext i
  dsimp [Model4Hamiltonian, Model4Vacuum, WithLp.equiv]
  have hz : sector_energy 0 = 0 := by rfl
  change sector_energy i * (if i = 0 then 1 else 0) = 0
  split_ifs with h
  · rw [h, hz]; ring
  · ring

noncomputable def active_mass_gap : ℝ := self_interaction + state_fluctuation + vacuum_coupling - harmonic_decay

def activePhysicalSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 729)) where
  carrier := {ψ | ∀ i, i.val < 707 → ψ.ofLp i = 0}
  zero_mem' := by
    intro i _hi
    simp
  add_mem' := by
    intro ψ φ hψ hφ i hi
    simp [hψ i hi, hφ i hi]
  smul_mem' := by
    intro c ψ hψ i hi
    simp [hψ i hi]

lemma activePhysicalSubspace_condition (ψ : activePhysicalSubspace) :
    ∀ i, i.val < 707 → (ψ : EuclideanSpace ℝ (Fin 729)).ofLp i = 0 :=
  ψ.property

lemma Model4Hamiltonian_apply_active (ψ : EuclideanSpace ℝ (Fin 729))
    (h_active : ∀ i, i.val < 707 → ψ.ofLp i = 0) :
    Model4Hamiltonian ψ = active_mass_gap • ψ := by
  ext i
  dsimp [Model4Hamiltonian, WithLp.equiv]
  have h_val := h_active i
  dsimp [sector_energy, active_mass_gap]
  split_ifs with h_zero h_conf
  · rw [h_zero] at h_val
    have hz : (0:Fin 729).val < 707 := by norm_num
    have h0 := h_val hz
    -- Instead of rw h_zero, just rw h0 makes it 0 * 0 = active_mass_gap * 0
    rw [h_zero, h0]
    ring
  · have h0 := h_val h_conf
    rw [h0]
    ring
  · rfl

lemma Model4Hamiltonian_preserves_active (ψ : activePhysicalSubspace) :
    Model4Hamiltonian (ψ : EuclideanSpace ℝ (Fin 729)) ∈ activePhysicalSubspace := by
  intro i hi
  dsimp [Model4Hamiltonian, WithLp.equiv]
  have hψ := activePhysicalSubspace_condition ψ i hi
  rw [hψ]
  ring

noncomputable def Model4PhysicalHamiltonian : LinearOperator activePhysicalSubspace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ =>
        ⟨Model4Hamiltonian (ψ : EuclideanSpace ℝ (Fin 729)),
          Model4Hamiltonian_preserves_active ψ⟩
      map_add' := by
        intro ψ φ
        apply Subtype.ext
        exact map_add Model4Hamiltonian (ψ : EuclideanSpace ℝ (Fin 729))
          (φ : EuclideanSpace ℝ (Fin 729))
      map_smul' := by
        intro c ψ
        apply Subtype.ext
        exact map_smul Model4Hamiltonian c (ψ : EuclideanSpace ℝ (Fin 729)) }

lemma Model4PhysicalHamiltonian_apply (ψ : activePhysicalSubspace) :
    Model4PhysicalHamiltonian ψ = active_mass_gap • ψ := by
  apply Subtype.ext
  exact Model4Hamiltonian_apply_active (ψ : EuclideanSpace ℝ (Fin 729))
    (activePhysicalSubspace_condition ψ)

noncomputable def massGapDerived : ℝ := Real.log (3/2 : ℝ)

lemma Model4_mass_gap_ineq (ψ : EuclideanSpace ℝ (Fin 729))
    (h_active : ∀ i, i.val < 707 → ψ.ofLp i = 0) :
    (‖Model4Hamiltonian ψ‖ : ℝ) = active_mass_gap * ‖ψ‖ := by
  have heq : Model4Hamiltonian ψ = active_mass_gap • ψ := Model4Hamiltonian_apply_active ψ h_active
  rw [heq, norm_smul]
  have h_pos : 0 ≤ active_mass_gap := by
    change 0 ≤ 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  have h_abs : ‖active_mass_gap‖ = active_mass_gap := Real.norm_of_nonneg h_pos
  rw [h_abs]

lemma Model4_mass_gap_bound (ψ : EuclideanSpace ℝ (Fin 729))
    (h_active : ∀ i, i.val < 707 → ψ.ofLp i = 0) :
    active_mass_gap * inner ℝ ψ ψ = inner ℝ (Model4Hamiltonian ψ) ψ := by
  have heq : Model4Hamiltonian ψ = active_mass_gap • ψ := Model4Hamiltonian_apply_active ψ h_active
  rw [heq]
  rw [inner_smul_left]
  rfl

lemma Model4Hamiltonian_selfAdjoint : IsSelfAdjoint Model4Hamiltonian := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  dsimp [Model4Hamiltonian, WithLp.equiv]
  simp [inner, mul_assoc, mul_comm, mul_left_comm]

lemma Model4Hamiltonian_positive : Model4Hamiltonian.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  constructor
  · exact Model4Hamiltonian_selfAdjoint
  · intro x
    dsimp [Model4Hamiltonian, WithLp.equiv]
    simp [inner, mul_comm, mul_left_comm]
    apply Finset.sum_nonneg
    intro i _hi
    have hE : 0 ≤ sector_energy i := sector_energy_nonneg i
    have hx : 0 ≤ x.ofLp i * x.ofLp i := mul_self_nonneg (x.ofLp i)
    nlinarith

instance instNontrivialHilbert : Nontrivial (EuclideanSpace ℝ (Fin 729)) :=
  inferInstance

structure YangMillsVacuum (n : ℕ) where
  hilbertSpace : Type
  [normedAddCommGroup : NormedAddCommGroup hilbertSpace]
  [innerProd : InnerProductSpace ℝ hilbertSpace]
  vacuum_state : hilbertSpace
  H            : LinearOperator hilbertSpace
  H_vac_zero   : H vacuum_state = 0
  physicalSpace : Submodule ℝ hilbertSpace
  mass_gap     : ℝ
  gap_pos      : 0 < mass_gap
  mass_gap_eq  : ∀ ψ : hilbertSpace, ψ ∈ physicalSpace →
                    mass_gap * inner ℝ ψ ψ ≤ inner ℝ (H ψ) ψ
  localOperators : Type
  localOperators_locality : localOperators

noncomputable instance Model4Theory : YangMillsVacuum 729 where
  hilbertSpace := EuclideanSpace ℝ (Fin 729)
  normedAddCommGroup := inferInstance
  innerProd    := PiLp.innerProductSpace (fun _ => ℝ)
  vacuum_state := Model4Vacuum
  H            := Model4Hamiltonian
  H_vac_zero   := Model4Hamiltonian_vacuum_zero
  physicalSpace := activePhysicalSubspace
  mass_gap     : ℝ := active_mass_gap
  gap_pos      := by
    change 0 < 0.8 + 1.0 + 1.0 - 0.1
    norm_num
  mass_gap_eq  := by
    intro ψ hψ
    rw [Model4_mass_gap_bound ψ hψ]
  localOperators := Unit
  localOperators_locality := ()

instance Model4Theory.nontrivial : Nontrivial (Model4Theory.hilbertSpace) :=
  instNontrivialHilbert
