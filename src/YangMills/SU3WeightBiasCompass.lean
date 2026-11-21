import SU3Weights
import SU3Bias

open BigOperators

namespace SU3WeightBiasCompass

/-!
# SU(3) Weight-Bias Compass Bridge

This module is the first intentional interaction layer between the separate
`SU3Weights` and `SU3Bias` tracks.  It models the weight point as the center on
the tilted weight plane and the bias profile as the radius/pressure data for a
finite compass stroke.  The seven-ray/five-plate grid is kept as finite geometry,
and the connection to SU(3) is made through an injection of the seven rays into
the first seven Gell-Mann adjoint directions.

This is not a proof of the connected-normal-subgroup axiom.  It is a small,
auditable bridge that can later feed a theorem about how finite biased strokes
interact with the SU(3) weight lattice and adjoint bracket table.
-/

/-- Seven finite ray directions. -/
abbrev Ray := Fin 7

/-- Five finite plate levels. -/
abbrev Plate := Fin 5

/-- A ray/plate intersection in the finite compass grid. -/
abbrev RayPlate := Ray × Plate

theorem rayPlate_cardinality : Fintype.card RayPlate = 35 := by
  simp [RayPlate, Ray, Plate]

/-- Angle of a sevenfold ray on the unit circle. -/
noncomputable def rayAngle (r : Ray) : ℝ :=
  2 * Real.pi * (r.val : ℝ) / 7

/-- X-coordinate of a sevenfold unit ray. -/
noncomputable def rayX (r : Ray) : ℝ := Real.cos (rayAngle r)

/-- Y-coordinate of a sevenfold unit ray. -/
noncomputable def rayY (r : Ray) : ℝ := Real.sin (rayAngle r)

/-- Euclidean dot product of two sevenfold ray directions. -/
noncomputable def rayDot (r s : Ray) : ℝ :=
  rayX r * rayX s + rayY r * rayY s

theorem rayDot_self (r : Ray) : rayDot r r = 1 := by
  dsimp [rayDot, rayX, rayY]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- Positive plate scale, with plate `0` corresponding to radius multiplier `1`. -/
noncomputable def plateScale (p : Plate) : ℝ :=
  (p.val : ℝ) + 1

theorem plateScale_pos (p : Plate) : 0 < plateScale p := by
  dsimp [plateScale]
  positivity

/-- Inject a seven-ray index into the first seven SU(3) adjoint directions. -/
def rayAdjointIndex (r : Ray) : SU3Bias.AdjointIndex :=
  ⟨r.val, Nat.lt_trans r.isLt (by norm_num : 7 < 8)⟩

/-- The remaining eighth Gell-Mann direction, reserved as Cartan closure data. -/
def reservedCartanIndex : SU3Bias.AdjointIndex := 7

theorem rayAdjointIndex_injective : Function.Injective rayAdjointIndex := by
  intro r s h
  apply Fin.ext
  exact congrArg (fun x : SU3Bias.AdjointIndex => x.val) h

theorem rayAdjointIndex_ne_reserved (r : Ray) : rayAdjointIndex r ≠ reservedCartanIndex := by
  intro h
  have hval : r.val = 7 := congrArg (fun x : SU3Bias.AdjointIndex => x.val) h
  exact (Nat.ne_of_lt r.isLt) hval

/-- Gell-Mann matrix associated to a seven-ray direction. -/
noncomputable def rayGellMannMatrix (r : Ray) : Matrix (Fin 3) (Fin 3) ℂ :=
  SU3.gellMannMatrix (rayAdjointIndex r)

/-- The first three injected ray directions carry the basic `f_{123}` SU(3) bracket. -/
theorem ray_012_structureConstant :
    SU3.su3StructureConstant (rayAdjointIndex 0) (rayAdjointIndex 1) (rayAdjointIndex 2) = 1 := by
  simp [rayAdjointIndex, SU3.su3StructureConstant, SU3.su3RatHalf, SU3.su3Sqrt3Half]

/-- Ray directions `3` and `4` close into the reserved eighth Gell-Mann direction. -/
theorem ray_34_reserved_structureConstant :
    SU3.su3StructureConstant (rayAdjointIndex 3) (rayAdjointIndex 4) reservedCartanIndex =
      Real.sqrt 3 / 2 := by
  simp [rayAdjointIndex, reservedCartanIndex, SU3.su3StructureConstant,
    SU3.su3RatHalf, SU3.su3Sqrt3Half]

/-- Ray directions `5` and `6` also close into the reserved eighth Gell-Mann direction. -/
theorem ray_56_reserved_structureConstant :
    SU3.su3StructureConstant (rayAdjointIndex 5) (rayAdjointIndex 6) reservedCartanIndex =
      Real.sqrt 3 / 2 := by
  simp [rayAdjointIndex, reservedCartanIndex, SU3.su3StructureConstant,
    SU3.su3RatHalf, SU3.su3Sqrt3Half]

/-- A compass state anchors a bias profile at one SU(3) weight point. -/
structure CompassState where
  anchor : SU3Weights.Weight
  profile : SU3Bias.BiasProfile

/-- The anchor point in the tilted SU(3) weight-diagram plane. -/
noncomputable def weightPoint (w : SU3Weights.Weight) : Fin 2 → ℝ
  | 0 => SU3Weights.tiltedX w
  | 1 => SU3Weights.tiltedY w

/-- Unit ray point in the drawing plane. -/
noncomputable def rayPoint (r : Ray) : Fin 2 → ℝ
  | 0 => rayX r
  | 1 => rayY r

/-- Radius/pressure of the compass stroke for a ray and plate. -/
noncomputable def strokeRadius (C : CompassState) (r : Ray) (p : Plate) : ℝ :=
  plateScale p * (C.profile.adjoint (rayAdjointIndex r) + C.profile.offset)

/-- Pencil tip in the tilted weight plane after applying a ray/plate stroke. -/
noncomputable def pencilTip (C : CompassState) (r : Ray) (p : Plate) : Fin 2 → ℝ :=
  fun i => weightPoint C.anchor i + strokeRadius C r p * rayPoint r i

/-- Compass state with no bias pressure. -/
noncomputable def zeroCompassState (anchor : SU3Weights.Weight) : CompassState where
  anchor := anchor
  profile := SU3Bias.zeroBiasProfile

theorem zeroCompassState_strokeRadius (anchor : SU3Weights.Weight) (r : Ray) (p : Plate) :
    strokeRadius (zeroCompassState anchor) r p = 0 := by
  simp [strokeRadius, zeroCompassState, SU3Bias.zeroBiasProfile, SU3Bias.zeroAdjointBias]

theorem zeroCompassState_pencilTip (anchor : SU3Weights.Weight) (r : Ray) (p : Plate) :
    pencilTip (zeroCompassState anchor) r p = weightPoint anchor := by
  funext i
  change weightPoint (zeroCompassState anchor).anchor i +
      strokeRadius (zeroCompassState anchor) r p * rayPoint r i = weightPoint anchor i
  rw [zeroCompassState_strokeRadius]
  simp [zeroCompassState]

/-- Fourier probe tip: flavor bias draws a mode-dependent point from the same anchor. -/
noncomputable def flavorFourierTip (anchor : SU3Weights.Weight) (b : SU3Bias.FlavorBias)
    (mode : ℕ) : Fin 2 → ℝ
  | 0 => SU3Weights.tiltedX anchor + SU3Bias.flavorFourierCosineMoment b mode
  | 1 => SU3Weights.tiltedY anchor + SU3Bias.flavorFourierSineMoment b mode

theorem zeroFlavorBias_fourierTip (anchor : SU3Weights.Weight) (mode : ℕ) :
    flavorFourierTip anchor SU3Bias.zeroFlavorBias mode = weightPoint anchor := by
  funext i
  fin_cases i <;> simp [flavorFourierTip, weightPoint, SU3Bias.zeroFlavorBias_cosineMoment,
    SU3Bias.zeroFlavorBias_sineMoment]

end SU3WeightBiasCompass