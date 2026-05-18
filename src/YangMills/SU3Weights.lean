import SU3

namespace SU3Weights

/-!
# SU(3) Weight Lattice Examples

This module records the elementary weight-lattice combinatorics for the standard
representation of SU(3) and its symmetric powers.  The full representation
theorem says that a finite-dimensional complex representation decomposes into
simultaneous eigenspaces for the diagonal torus.  Here we keep only the concrete
integer-weight bookkeeping needed by the standard lecture examples.
-/

/-- A weight for the diagonal torus of SU(3), written as `(k, ell)`. -/
structure Weight where
  k : ℤ
  ell : ℤ
deriving DecidableEq, Repr

/-- The weight of `e1` in the standard representation. -/
def standard1 : Weight := ⟨1, 0⟩

/-- The weight of `e2` in the standard representation. -/
def standard2 : Weight := ⟨0, 1⟩

/-- The weight of `e3` in the standard representation. -/
def standard3 : Weight := ⟨-1, -1⟩

/-- The three weights of the standard representation `C^3`. -/
def standardWeights : List Weight := [standard1, standard2, standard3]

/-- The weight of a monomial `e1^a e2^b e3^c`. -/
def monomialWeight (e1Power e2Power e3Power : ℕ) : Weight :=
  ⟨(e1Power : ℤ) - (e3Power : ℤ), (e2Power : ℤ) - (e3Power : ℤ)⟩

/-- Exponent data for a standard-basis monomial in a symmetric power. -/
structure MonomialExponent where
  e1Power : ℕ
  e2Power : ℕ
  e3Power : ℕ
deriving DecidableEq, Repr

namespace MonomialExponent

/-- Total degree of a symmetric-power monomial. -/
def degree (m : MonomialExponent) : ℕ :=
  m.e1Power + m.e2Power + m.e3Power

/-- Torus weight of a symmetric-power monomial. -/
def weight (m : MonomialExponent) : Weight :=
  monomialWeight m.e1Power m.e2Power m.e3Power

end MonomialExponent

/-- Weight set of `Sym^n(C^3)` in monomial coordinates. -/
def symPowerWeights (n : ℕ) : Set Weight :=
  {w | ∃ m : MonomialExponent, m.degree = n ∧ m.weight = w}

theorem standard1_mem_symPowerWeights_one : standard1 ∈ symPowerWeights 1 := by
  refine ⟨⟨1, 0, 0⟩, ?_, ?_⟩
  · norm_num [MonomialExponent.degree]
  · rfl

theorem standard2_mem_symPowerWeights_one : standard2 ∈ symPowerWeights 1 := by
  refine ⟨⟨0, 1, 0⟩, ?_, ?_⟩
  · norm_num [MonomialExponent.degree]
  · rfl

theorem standard3_mem_symPowerWeights_one : standard3 ∈ symPowerWeights 1 := by
  refine ⟨⟨0, 0, 1⟩, ?_, ?_⟩
  · norm_num [MonomialExponent.degree]
  · rfl

/-- Basis monomials for `Sym^2(C^3)` in the lecture order. -/
def sym2Monomials : List MonomialExponent :=
  [⟨2, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 2, 0⟩, ⟨0, 1, 1⟩, ⟨0, 0, 2⟩]

/-- The six weights of `Sym^2(C^3)`. -/
def sym2Weights : List Weight :=
  sym2Monomials.map MonomialExponent.weight

theorem sym2Weights_eq_lecture :
    sym2Weights = [⟨2, 0⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨0, 2⟩, ⟨-1, 0⟩, ⟨-2, -2⟩] := by
  rfl

/-- Basis monomials for `Sym^3(C^3)` in descending lexicographic blocks. -/
def sym3Monomials : List MonomialExponent :=
  [⟨3, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 0, 1⟩, ⟨1, 2, 0⟩, ⟨1, 1, 1⟩,
    ⟨1, 0, 2⟩, ⟨0, 3, 0⟩, ⟨0, 2, 1⟩, ⟨0, 1, 2⟩, ⟨0, 0, 3⟩]

/-- The ten weights of `Sym^3(C^3)`, answering the natural next exercise. -/
def sym3Weights : List Weight :=
  sym3Monomials.map MonomialExponent.weight

theorem sym3Weights_eq_exercise :
    sym3Weights =
      [⟨3, 0⟩, ⟨2, 1⟩, ⟨1, -1⟩, ⟨1, 2⟩, ⟨0, 0⟩,
        ⟨-1, -2⟩, ⟨0, 3⟩, ⟨-1, 1⟩, ⟨-2, -1⟩, ⟨-3, -3⟩] := by
  rfl

/-- Cartesian x-coordinate when the `ell` axis is drawn at 120 degrees to the `k` axis. -/
noncomputable def tiltedX (w : Weight) : ℝ :=
  (w.k : ℝ) - (w.ell : ℝ) / 2

/-- Cartesian y-coordinate when the `ell` axis is drawn at 120 degrees to the `k` axis. -/
noncomputable def tiltedY (w : Weight) : ℝ :=
  (Real.sqrt 3 / 2) * (w.ell : ℝ)

/-- Squared distance in the tilted weight-diagram plane. -/
noncomputable def tiltedDistSq (u v : Weight) : ℝ :=
  (tiltedX u - tiltedX v) ^ 2 + (tiltedY u - tiltedY v) ^ 2

/-- The tilted drawing makes the three standard weights an equilateral triangle. -/
theorem standard_tilted_distSq_eq :
    tiltedDistSq standard1 standard2 = 3 ∧
    tiltedDistSq standard2 standard3 = 3 ∧
    tiltedDistSq standard1 standard3 = 3 := by
  have hsqrt : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · dsimp [tiltedDistSq, tiltedX, tiltedY, standard1, standard2]
    nlinarith
  constructor
  · dsimp [tiltedDistSq, tiltedX, tiltedY, standard2, standard3]
    nlinarith
  · dsimp [tiltedDistSq, tiltedX, tiltedY, standard1, standard3]
    nlinarith

end SU3Weights