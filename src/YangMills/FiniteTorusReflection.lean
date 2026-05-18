import OsterwalderSchraderCertificates

namespace FiniteTorusReflection

noncomputable section

open ClayStepE

/-!
# Finite Torus Time Reflection

This module is the first theorem-facing vocabulary for the torus/reflection
positivity seam.  It deliberately stops before any Wilson-action reflection
positivity claim.  The goal here is only to make the image-level geometry
available to Lean: a finite periodic four-torus, Euclidean-time reflection, the
reflection plane, positive-time observable data, and an adapter into the
existing Osterwalder-Schrader reflection-positivity axiom shape.
-/

/-- Periodic four-torus coordinates, modelled as `(ZMod L)^4`. -/
structure FiniteTorus4 (L : Nat) where
  time : ZMod L
  x1 : ZMod L
  x2 : ZMod L
  x3 : ZMod L
deriving DecidableEq

/-- Euclidean time reflection on the finite periodic torus. -/
def euclideanTimeReflection {L : Nat} (p : FiniteTorus4 L) : FiniteTorus4 L where
  time := -p.time
  x1 := p.x1
  x2 := p.x2
  x3 := p.x3

@[simp] theorem euclideanTimeReflection_time {L : Nat} (p : FiniteTorus4 L) :
    (euclideanTimeReflection p).time = -p.time :=
  rfl

@[simp] theorem euclideanTimeReflection_x1 {L : Nat} (p : FiniteTorus4 L) :
    (euclideanTimeReflection p).x1 = p.x1 :=
  rfl

@[simp] theorem euclideanTimeReflection_x2 {L : Nat} (p : FiniteTorus4 L) :
    (euclideanTimeReflection p).x2 = p.x2 :=
  rfl

@[simp] theorem euclideanTimeReflection_x3 {L : Nat} (p : FiniteTorus4 L) :
    (euclideanTimeReflection p).x3 = p.x3 :=
  rfl

/-- Time reflection is an involution. -/
theorem euclideanTimeReflection_involutive {L : Nat} :
    Function.Involutive (@euclideanTimeReflection L) := by
  intro p
  cases p
  simp [euclideanTimeReflection]

/-- The `x_0 = 0` Euclidean-time reflection plane. -/
def reflectionPlane {L : Nat} : Set (FiniteTorus4 L) :=
  {p | p.time = 0}

/-- Points on the reflection plane are fixed by time reflection. -/
theorem euclideanTimeReflection_fixed_on_plane {L : Nat}
    {p : FiniteTorus4 L} (hp : p ∈ reflectionPlane) :
    euclideanTimeReflection p = p := by
  cases p
  simp [reflectionPlane, euclideanTimeReflection] at hp ⊢
  simp [hp]

/-- The reflection plane is invariant under time reflection. -/
theorem euclideanTimeReflection_mem_plane {L : Nat}
    {p : FiniteTorus4 L} (hp : p ∈ reflectionPlane) :
    euclideanTimeReflection p ∈ reflectionPlane := by
  rw [euclideanTimeReflection_fixed_on_plane hp]
  exact hp

/-!
## Half-space observable data

The finite torus is periodic, so a concrete positive-time half-space requires a
choice of cut.  We carry that choice explicitly in `positiveRegion` rather than
pretending there is a canonical order on `ZMod L`.
-/

/-- Half-space support data for lattice observables on the finite torus. -/
structure LatticeHalfSpaceObservableData
    (L : Nat) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  positiveRegion : Set (FiniteTorus4 L)
  support : H -> Set (FiniteTorus4 L)
  theta : H -> H
  theta_involutive : Function.Involutive theta
  positiveTimeSubspace : Set H
  positiveTimeSubspace_sound :
    ∀ F : H, F ∈ positiveTimeSubspace -> support F ⊆ positiveRegion

/-- Lattice reflection positivity certificate for the chosen half-space data. -/
structure LatticeReflectionPositivityCertificate
    (L : Nat) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  data : LatticeHalfSpaceObservableData L H
  reflection_positive :
    ∀ F : H, F ∈ data.positiveTimeSubspace -> 0 <= inner ℝ (data.theta F) F

/-- Convert lattice half-space positivity into the existing OS axiom shape. -/
def LatticeReflectionPositivityCertificate.toReflectionPositivityAxiom
    {L : Nat} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : LatticeReflectionPositivityCertificate L H) :
    ReflectionPositivityAxiom H where
  theta := C.data.theta
  positive_time_subspace := C.data.positiveTimeSubspace
  reflection_positive := C.reflection_positive

/-- The lattice certificate discharges the OS reflection-positivity inequality. -/
theorem LatticeReflectionPositivityCertificate.os_reflection_positive
    {L : Nat} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : LatticeReflectionPositivityCertificate L H)
    (F : H) (hF : F ∈ C.data.positiveTimeSubspace) :
    0 <= inner ℝ (C.data.theta F) F :=
  C.reflection_positive F hF

/-- Transfer-matrix factorization shape, deliberately still theorem-facing data. -/
structure TransferFactorizationShape
    (L : Nat) (State : Type) [NormedAddCommGroup State]
    [InnerProductSpace ℝ State] where
  T : State -> State
  K : State -> State
  factorization : Prop
  positivity_from_factorization :
    factorization -> ∀ ψ : State, 0 <= inner ℝ (T ψ) ψ

end

end FiniteTorusReflection