import SU3QuantumMeshBiasProbe

open BigOperators

namespace SU3FlavorLatticeMap

/-!
# 729 Flavor Lattice to SU(3) Weight Map

This module formalizes the first finite part of the artifact pipeline:
the `9 × 9 × 9` flavor lattice used by the profile generators and its projection
into the two-coordinate SU(3)/A₂ weight plane.

The map is intentionally finite and algebraic.  It does not assert that rendered
screenshots, sampled trajectories, or tensor arrays prove a smooth manifold.
Those belong to a later decoder/implicit-function layer.  Here we only give Lean
a typed lattice and a typed weight map that downstream proofs can reference.
-/

/-- The finite `9 × 9 × 9` flavor lattice, matching the `H(ℤ/9ℤ)` profile indexing. -/
abbrev FlavorLattice := Fin 9 × Fin 9 × Fin 9

/-- First coordinate of a flavor-lattice point. -/
def xCoord (p : FlavorLattice) : Fin 9 := p.1

/-- Second coordinate of a flavor-lattice point. -/
def yCoord (p : FlavorLattice) : Fin 9 := p.2.1

/-- Third coordinate of a flavor-lattice point. -/
def zCoord (p : FlavorLattice) : Fin 9 := p.2.2

theorem flavorLattice_cardinality : Fintype.card FlavorLattice = 729 := by
  norm_num [FlavorLattice]

/-- The usual row-major flavor index `x * 81 + y * 9 + z`. -/
def flavorIndex (p : FlavorLattice) : SU3Bias.FlavorIndex :=
  ⟨p.1.val * 81 + p.2.1.val * 9 + p.2.2.val, by
    have hx : p.1.val < 9 := p.1.isLt
    have hy : p.2.1.val < 9 := p.2.1.isLt
    have hz : p.2.2.val < 9 := p.2.2.isLt
    omega⟩

/-- Integer difference between two lattice coordinates. -/
def coordDiff (a b : Fin 9) : ℤ := (a.val : ℤ) - (b.val : ℤ)

/--
The A₂ sum-zero triple extracted from a lattice point.

The three components are `(x-y, y-z, z-x)`, so the total is exactly zero.
-/
def latticeA2Triple (p : FlavorLattice) : Fin 3 → ℤ
  | 0 => coordDiff (xCoord p) (yCoord p)
  | 1 => coordDiff (yCoord p) (zCoord p)
  | 2 => coordDiff (zCoord p) (xCoord p)

theorem latticeA2Triple_sum_zero (p : FlavorLattice) :
    (∑ i : Fin 3, latticeA2Triple p i) = 0 := by
  rw [Fin.sum_univ_three]
  simp [latticeA2Triple, coordDiff]

/-- The SU(3)/A₂ weight subspace as integer triples with zero coordinate sum. -/
abbrev A2WeightSubspace := {v : Fin 3 → ℤ // (∑ i : Fin 3, v i) = 0}

/-- Package a flavor-lattice point as a point of the A₂ sum-zero subspace. -/
def latticeToA2Subspace (p : FlavorLattice) : A2WeightSubspace :=
  ⟨latticeA2Triple p, latticeA2Triple_sum_zero p⟩

/-- Forget the redundant third A₂ coordinate into the existing two-coordinate weight type. -/
def a2SubspaceToWeight (v : A2WeightSubspace) : SU3Weights.Weight where
  k := v.1 0
  ell := v.1 1

/-- Formal finite map from the 729 flavor lattice into the existing SU(3) weight type. -/
def latticeToWeight (p : FlavorLattice) : SU3Weights.Weight :=
  a2SubspaceToWeight (latticeToA2Subspace p)

theorem latticeToWeight_k (p : FlavorLattice) :
    (latticeToWeight p).k = coordDiff (xCoord p) (yCoord p) := by
  rfl

theorem latticeToWeight_ell (p : FlavorLattice) :
    (latticeToWeight p).ell = coordDiff (yCoord p) (zCoord p) := by
  rfl

/-- Pull the direct gate-bias profile back along the finite lattice indexing map. -/
def gateFlavorOnLattice
    (P : SU3QuantumMeshBiasProbe.TensorExtractedBiasProfile) (p : FlavorLattice) : ℝ :=
  P.gateFlavor (flavorIndex p)

/-- Pull the gate row-energy profile back along the finite lattice indexing map. -/
def gateEnergyOnLattice
    (P : SU3QuantumMeshBiasProbe.TensorExtractedBiasProfile) (p : FlavorLattice) : ℝ :=
  P.gateEnergy (flavorIndex p)

/-- Pull the mixer input-energy profile back along the finite lattice indexing map. -/
def mixerInputOnLattice
    (P : SU3QuantumMeshBiasProbe.TensorExtractedBiasProfile) (p : FlavorLattice) : ℝ :=
  P.mixerInput (flavorIndex p)

end SU3FlavorLatticeMap