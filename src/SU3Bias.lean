import SU3
import QuantumMeshStructural
import ModelConstants

open BigOperators

namespace SU3Bias

/-!
# SU(3) Bias Profiles

This module is intentionally separate from `SU3Weights`.  It records bias data
for the existing SU(3)/729-state finite layer: a flavor profile over the quantum
mesh state index, an eight-direction adjoint bias, and Fourier-style flavor
moments.  Pairing this layer with the weight lattice is left for a later bridge
theorem.
-/

/-- The 729-state flavor index used by the finite quantum-mesh layer. -/
abbrev FlavorIndex := Fin 729

/-- Eight SU(3) adjoint directions, matching the Gell-Mann indexing convention. -/
abbrev AdjointIndex := Fin 8

/-- A bias profile over all 729 finite flavors. -/
abbrev FlavorBias := State729

/-- A bias profile over the eight SU(3) adjoint directions. -/
abbrev AdjointBias := AdjointIndex → ℝ

theorem flavor_cardinality : Fintype.card FlavorIndex = flavor_state_dimension := by
  norm_num [FlavorIndex, flavor_state_dimension]

/-- Combined finite bias data before any interaction with the weight lattice. -/
structure BiasProfile where
  flavor : FlavorBias
  adjoint : AdjointBias
  offset : ℝ

/-- Total signed flavor bias. -/
noncomputable def totalFlavorBias (b : FlavorBias) : ℝ :=
  ∑ f : FlavorIndex, b f

/-- Squared magnitude of a 729-flavor bias profile. -/
noncomputable def flavorBiasEnergy (b : FlavorBias) : ℝ :=
  ∑ f : FlavorIndex, b f ^ 2

/-- Squared magnitude of an eight-direction SU(3) adjoint bias. -/
noncomputable def adjointBiasEnergy (b : AdjointBias) : ℝ :=
  ∑ a : AdjointIndex, b a ^ 2

/-- Total squared bias energy, including a scalar offset. -/
noncomputable def totalBiasEnergy (P : BiasProfile) : ℝ :=
  flavorBiasEnergy P.flavor + adjointBiasEnergy P.adjoint + P.offset ^ 2

theorem flavorBiasEnergy_nonneg (b : FlavorBias) : 0 ≤ flavorBiasEnergy b := by
  dsimp [flavorBiasEnergy]
  exact Finset.sum_nonneg (fun f _ => sq_nonneg (b f))

theorem adjointBiasEnergy_nonneg (b : AdjointBias) : 0 ≤ adjointBiasEnergy b := by
  dsimp [adjointBiasEnergy]
  exact Finset.sum_nonneg (fun a _ => sq_nonneg (b a))

theorem totalBiasEnergy_nonneg (P : BiasProfile) : 0 ≤ totalBiasEnergy P := by
  dsimp [totalBiasEnergy]
  exact add_nonneg
    (add_nonneg (flavorBiasEnergy_nonneg P.flavor) (adjointBiasEnergy_nonneg P.adjoint))
    (sq_nonneg P.offset)

/-- The zero 729-flavor bias. -/
def zeroFlavorBias : FlavorBias := fun _ => 0

/-- The zero eight-direction adjoint bias. -/
def zeroAdjointBias : AdjointBias := fun _ => 0

/-- The neutral combined bias profile. -/
def zeroBiasProfile : BiasProfile where
  flavor := zeroFlavorBias
  adjoint := zeroAdjointBias
  offset := 0

theorem zeroBiasProfile_energy_eq_zero : totalBiasEnergy zeroBiasProfile = 0 := by
  simp [totalBiasEnergy, flavorBiasEnergy, adjointBiasEnergy, zeroBiasProfile,
    zeroFlavorBias, zeroAdjointBias]

/-- A nonnegative 729-flavor profile normalized to total mass one. -/
structure NormalizedFlavorBias where
  bias : FlavorBias
  nonneg : ∀ f, 0 ≤ bias f
  total_eq_one : totalFlavorBias bias = 1

/-- Uniform normalized flavor bias over the 729-state mesh. -/
noncomputable def uniformFlavorBias : FlavorBias := fun _ => (1 : ℝ) / 729

theorem uniformFlavorBias_nonneg (f : FlavorIndex) : 0 ≤ uniformFlavorBias f := by
  norm_num [uniformFlavorBias]

theorem total_uniformFlavorBias : totalFlavorBias uniformFlavorBias = 1 := by
  dsimp [totalFlavorBias, uniformFlavorBias]
  rw [Finset.sum_const]
  norm_num

/-- The uniform flavor profile packaged with its normalization certificate. -/
noncomputable def uniformNormalizedFlavorBias : NormalizedFlavorBias where
  bias := uniformFlavorBias
  nonneg := uniformFlavorBias_nonneg
  total_eq_one := total_uniformFlavorBias

/-- Circular phase attached to a flavor index for finite Fourier probes. -/
noncomputable def flavorPhase (f : FlavorIndex) : ℝ :=
  2 * Real.pi * (f.val : ℝ) / 729

/-- Cosine Fourier moment of a flavor-bias profile at a finite mode. -/
noncomputable def flavorFourierCosineMoment (b : FlavorBias) (mode : ℕ) : ℝ :=
  ∑ f : FlavorIndex, b f * Real.cos ((mode : ℝ) * flavorPhase f)

/-- Sine Fourier moment of a flavor-bias profile at a finite mode. -/
noncomputable def flavorFourierSineMoment (b : FlavorBias) (mode : ℕ) : ℝ :=
  ∑ f : FlavorIndex, b f * Real.sin ((mode : ℝ) * flavorPhase f)

theorem zeroFlavorBias_cosineMoment (mode : ℕ) :
    flavorFourierCosineMoment zeroFlavorBias mode = 0 := by
  simp [flavorFourierCosineMoment, zeroFlavorBias]

theorem zeroFlavorBias_sineMoment (mode : ℕ) :
    flavorFourierSineMoment zeroFlavorBias mode = 0 := by
  simp [flavorFourierSineMoment, zeroFlavorBias]

end SU3Bias