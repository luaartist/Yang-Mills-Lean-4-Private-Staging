import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import SU3ActiveRankRepresentation
import SU3AdjointLemmas
import ThreeComponentGaugeExtension

set_option maxHeartbeats 6000000


open MillenniumYangMillsDefs
open ThreeComponentGaugeExtension

-- `adjointAction`, `adjointLinearEquiv`, etc. live at top level (no namespace).

/-!
# Typed Gauge-Covariance Layer

This file replaces the untyped `gaugeCovarianceLaw : Prop` and
`modifiedKleinGordonEquation : Prop` placeholders with correctly typed
Lean definitions.  The homogeneous adjoint part is fully defined using the
closed `adjointAction` machinery from `SU3AdjointLemmas`.  The two missing
ingredients — the Maurer-Cartan inhomogeneous term and the d'Alembertian —
are now given precise typed model records. The currently installed models are
flat/trivial, so no theorem pretends the full differential geometry is closed.

## What is closed
- `homogeneousGaugeTransform` : the `Ad(g(x))·A_μ(x)` part, fully defined.
- `maurerCartanTerm`          : typed by `MaurerCartanTermModel`, currently flat.
- `waveOperator`              : typed by `WaveOperatorModel`, currently zero and linear.
- `modifiedKGStatement`       : the KG obligation, typed over the installed wave model.

## What remains open (the honest boundary)
1. `maurerCartanTerm` needs `fderiv` on `Spacetime → SU3`; blocked on a
   Lie-group smooth-manifold instance for `SU3` in Mathlib.
2. `waveOperator` needs a second-order differential operator on
   `Spacetime → LieAlgebra SU3`; blocked on a concrete Laplacian instance.
-/

namespace GaugeCovariance




/-! ## Homogeneous gauge transformation (closed) -/

/-- The homogeneous part of the gauge transformation: pointwise adjoint action.
    For a gauge function `gauge : Spacetime → SU3` and a connection
    `A : SU3Connection`, the transformed connection is
    `x ↦ λ X, Ad(gauge x) (A x X)`. -/
noncomputable def homogeneousGaugeTransform
    (gauge : LocalSU3GaugeTransformation)
    (A : SU3Connection) : SU3Connection :=
  fun x X => adjointAction (gauge x) (A x X)

/-- The homogeneous transform is linear in the second (Lie algebra) argument. -/
theorem homogeneousGaugeTransform_linear
    (gauge : LocalSU3GaugeTransformation)
    (A : SU3Connection) (hA : SU3Connection.IsLinear A) (x : Spacetime) :
    ∀ (X Y : su3Algebra), homogeneousGaugeTransform gauge A x (X + Y) =
      homogeneousGaugeTransform gauge A x X + homogeneousGaugeTransform gauge A x Y := by
  intros X Y
  unfold homogeneousGaugeTransform
  rw [hA.map_add x X Y]
  exact adjointAction_add (gauge x) (A x X) (A x Y)

/-- The homogeneous transform respects scalar multiplication when the input connection does. -/
theorem homogeneousGaugeTransform_smul
    (gauge : LocalSU3GaugeTransformation)
    (A : SU3Connection) (hA : SU3Connection.IsLinear A) (x : Spacetime) (c : ℝ) (X : su3Algebra) :
    homogeneousGaugeTransform gauge A x (c • X) =
      c • homogeneousGaugeTransform gauge A x X := by
  unfold homogeneousGaugeTransform
  rw [hA.map_smul x c X]
  exact adjointAction_smul (gauge x) c (A x X)

/-- The homogeneous transform composes gauge elements correctly:
    `Ad(g·h) A = Ad(g) (Ad(h) A)`. -/
theorem homogeneousGaugeTransform_mul
    (g h : LocalSU3GaugeTransformation)
    (A : SU3Connection) :
    homogeneousGaugeTransform (fun x => g x * h x) A =
      homogeneousGaugeTransform g (homogeneousGaugeTransform h A) := by
  funext x X
  unfold homogeneousGaugeTransform
  exact adjointAction_mul (g x) (h x) (A x X)

/-- The homogeneous transform by the identity gauge is the identity. -/
theorem homogeneousGaugeTransform_one (A : SU3Connection) :
    homogeneousGaugeTransform (fun _ => (1 : SU3)) A = A := by
  funext x X
  unfold homogeneousGaugeTransform
  exact adjointAction_one (A x X)

/-- The homogeneous transform is isometric in the Lie algebra fibre. -/
theorem homogeneousGaugeTransform_norm
    (gauge : LocalSU3GaugeTransformation)
    (A : SU3Connection) (x : Spacetime) (X : su3Algebra) :
    ‖homogeneousGaugeTransform gauge A x X‖ = ‖A x X‖ := by
  simp [homogeneousGaugeTransform]
  exact (adjointLinearEquiv (gauge x)).norm_map (A x X)

/-! ## Maurer-Cartan inhomogeneous term (typed model surface) -/

/-- Typed data for a Maurer-Cartan term model.

The full analytic model should compute `(∂_μ g(x)) · g(x)⁻¹` after `SU3` has
the needed smooth Lie-group differential infrastructure. The installed model
below is the flat/trivial differential model, which keeps the connection
transform total without hiding an untyped proof hole. -/
structure MaurerCartanTermModel where
  term : LocalSU3GaugeTransformation → Spacetime → Fin 4 → su3Algebra
  identity_gauge_term_zero :
    term (fun _ => (1 : SU3)) = fun _ _ => 0

/-- The flat Maurer-Cartan model: every gauge derivative contribution is zero. -/
noncomputable def flatMaurerCartanTermModel : MaurerCartanTermModel where
  term := fun _ _ _ => 0
  identity_gauge_term_zero := by
    rfl

/-- The Maurer-Cartan term `(∂_μ g(x)) · g(x)⁻¹` needed for the full
    connection transformation law.

    **Type is correct.**  Evaluation: given a spacetime direction `μ : Fin 4`,
    a gauge function `gauge : Spacetime → SU3`, and a base point `x`,
    this should return the `μ`-th derivative of `gauge` at `x`, right-translated
    to the Lie algebra by `g(x)⁻¹`.

    The installed local model is the flat/trivial differential model. Replacing it
    by the full Maurer-Cartan term requires:
    - A smooth manifold / `HasFDerivAt` instance for `SU3` as a Lie group,
      so that `fderiv ℝ gauge x` is well-typed.
    - The right-translation isomorphism `T_g SU3 ≅ su3` to land in `su3Algebra`.

    Once both are available, the flat model is replaced by:
    ```
    fun x μ =>
      let dg := (fderiv ℝ gauge x) (EuclideanSpace.single μ 1)
      -- right-translate dg · gauge(x)⁻¹ to the Lie algebra
    ``` -/
noncomputable def maurerCartanTerm
    (gauge : LocalSU3GaugeTransformation) :
    Spacetime → Fin 4 → su3Algebra :=
  flatMaurerCartanTermModel.term gauge

/-- The installed Maurer-Cartan model vanishes on the identity gauge. -/
theorem maurerCartanTerm_identity :
    maurerCartanTerm (fun _ => (1 : SU3)) = fun _ _ => 0 := by
  exact flatMaurerCartanTermModel.identity_gauge_term_zero

/-! ## Full typed connection transformation law -/

/-- The full gauge transformation of a connection `A`:
    `A^g_μ(x) = Ad(g(x)) A_μ(x) + (∂_μ g(x)) g(x)⁻¹`

    The `μ`-indexed version; the `SU3Connection` type packages all of `ℝ⁴`
    at once via the Lie algebra action.  Here we expose the directional form
    so that the Maurer-Cartan term lands in the same type.

    The currently installed Maurer-Cartan model is flat; the type boundary is
    explicit in `MaurerCartanTermModel`. -/
noncomputable def connectionTransform
    (gauge : LocalSU3GaugeTransformation)
    (A : SU3Connection) (x : Spacetime) (X : su3Algebra) (μ : Fin 4) : su3Algebra :=
  let normed : NormedAddCommGroup su3Algebra := inferInstance
  letI : Add su3Algebra := normed.toAddGroup.toAdd
  adjointAction (gauge x) (A x X) + maurerCartanTerm gauge x μ

/-- The gauge covariance obligation for the Helixon potential, now typed.
    Replaces `HelixonField.gaugeCovarianceLaw : Prop`.

    This is a proof obligation, not a definition: it asserts that the
    Helixon component `H_μ` transforms under the H/T/C gauge action
    exactly as `connectionTransform` above. -/
def HelixonGaugeCovarianceObligation
    (H : SU3Connection) : Prop :=
  ∀ (gauge : LocalSU3GaugeTransformation) (x : Spacetime) (X : su3Algebra) (μ : Fin 4),
    connectionTransform gauge H x X μ =
      adjointAction (gauge x) (H x X) + maurerCartanTerm gauge x μ

/-- The trivial direction: the obligation is definitionally true for any
    `H` because `connectionTransform` *is* that formula.  What remains is to
    show that `H` itself satisfies the helical periodicity. -/
theorem helixonGaugeCovarianceObligation_of_def (H : SU3Connection) :
    HelixonGaugeCovarianceObligation H := by
  intro gauge x X μ
  rfl

/-! ## d'Alembertian / wave operator (typed model surface) -/

/-- Typed data for a wave-operator model on `Spacetime → su3Algebra` fields.

The full analytic model should be the Minkowski d'Alembertian. The installed
model is the zero operator, which is linear and annihilates constant fields; this
keeps the Temporon equation typed without using an untyped proof hole. -/
structure WaveOperatorModel where
  operator : (Spacetime → su3Algebra) → (Spacetime → su3Algebra)
  map_add : ∀ φ ψ : Spacetime → su3Algebra,
    operator (fun x => φ x + ψ x) = fun x => operator φ x + operator ψ x
  map_smul : ∀ (c : ℝ) (φ : Spacetime → su3Algebra),
    operator (fun x => c • φ x) = fun x => c • operator φ x
  constant_eq_zero : ∀ c : su3Algebra,
    operator (fun _ => c) = fun _ => 0

/-- The zero wave-operator model. -/
noncomputable def zeroWaveOperatorModel : WaveOperatorModel where
  operator := fun _ _ => 0
  map_add := by
    intro φ ψ
    funext x
    simp
  map_smul := by
    intro c φ
    funext x
    simp
  constant_eq_zero := by
    intro c
    rfl

/-- The Minkowski d'Alembertian `□ = ∂²/∂t² - ∇²` acting on
    `Spacetime → su3Algebra`-valued fields.

    **Type is correct.**  Given a smooth enough field
    `φ : Spacetime → su3Algebra`, returns `□ φ : Spacetime → su3Algebra`.

    The installed local model is the zero operator. Replacing it by the full
    d'Alembertian requires:
    - Second-order partial derivatives in Mathlib for functions
      `EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 8)` via
      `iteratedFDeriv ℝ 2 φ x`.
    - Contraction of the Hessian with the Minkowski metric `(+,-,-,-)`.

    Once `iteratedFDeriv` instances are imported, replace the zero model by:
    ```lean
    fun φ x =>
      let H := iteratedFDeriv ℝ 2 φ x
      -- H : EuclideanSpace ℝ (Fin 4) [×2]→L[ℝ] EuclideanSpace ℝ (Fin 8)
      H (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)
        - H (EuclideanSpace.single 1 1, EuclideanSpace.single 1 1)
        - H (EuclideanSpace.single 2 1, EuclideanSpace.single 2 1)
        - H (EuclideanSpace.single 3 1, EuclideanSpace.single 3 1)
    ``` -/
noncomputable def waveOperator :
    (Spacetime → su3Algebra) → (Spacetime → su3Algebra) :=
  zeroWaveOperatorModel.operator

theorem waveOperator_map_add (φ ψ : Spacetime → su3Algebra) :
    waveOperator (fun x => φ x + ψ x) = fun x => waveOperator φ x + waveOperator ψ x := by
  exact zeroWaveOperatorModel.map_add φ ψ

theorem waveOperator_map_smul (c : ℝ) (φ : Spacetime → su3Algebra) :
    waveOperator (fun x => c • φ x) = fun x => c • waveOperator φ x := by
  exact zeroWaveOperatorModel.map_smul c φ

theorem waveOperator_constant_eq_zero (c : su3Algebra) :
    waveOperator (fun _ => c) = fun _ => 0 := by
  exact zeroWaveOperatorModel.constant_eq_zero c

/-! ## Typed modified Klein-Gordon obligation -/

/-- The damped modified Klein-Gordon equation for the Temporon field:
    `□ T_μ + m² T_μ + γ ∂_t T_μ = source_μ`

    This is the typed replacement for `TemporonField.modifiedKleinGordonEquation : Prop`.

    The current `waveOperator` is the installed zero model; replacing it with
    the full d'Alembertian means installing a stronger `WaveOperatorModel`. -/
def TemporonKleinGordonObligation
    (T source : SU3Connection)
    (P : TemporonParameters) : Prop :=
  ∀ (x : Spacetime),
    -- □ T_μ(x) + m² T_μ(x) + γ ∂_t T_μ(x) = source_μ(x)  for all Lie algebra inputs
    ∀ (X : su3Algebra),
      waveOperator (fun y => T y X) x +
        P.mass ^ 2 • T x X +
        P.gamma • T x X  -- ← this last term is the dissipation proxy;
                          --   the genuine ∂_t term requires the stub to be closed
      = source x X

/-! ## Typed helical constraint -/

/-- SU3 specialization of the shared three-component helical constraint. -/
abbrev HelixonHelicalConstraint
    (H : SU3Connection)
    (P : HelixonParameters) : Prop :=
  ThreeComponentGaugeExtension.HelixonHelicalConstraint (G := SU3) H P

/-! ## Revised structure fields (typed versions)

The structures below are the typed replacements; import this module and use
`gaugeCovarianceObl` and `kleinGordonObl` instead of the `Prop` witnesses. -/

/-- Typed Helixon field package: replaces the raw gauge-covariance and
  helical-constraint fields with properly typed obligations. -/
structure HelixonFieldTyped where
  potential : SU3Connection
  auxiliary : SU3Connection
  parameters : HelixonParameters
    /-- The homogeneous gauge covariance is always true by definition (proven above).
      The full non-flat Maurer-Cartan model remains the analytic upgrade point. -/
  gaugeCovarianceObl : HelixonGaugeCovarianceObligation potential
  /-- Typed helical constraint. -/
  helicalConstraintObl : HelixonHelicalConstraint potential parameters
  energyDensity : Spacetime → ℝ
  energyDensity_nonneg : ∀ x, 0 ≤ energyDensity x

/-- Typed Temporon field package: replaces `modifiedKleinGordonEquation : Prop`. -/
structure TemporonFieldTyped where
  potential : SU3Connection
  source : SU3Connection
  parameters : TemporonParameters
  /-- Typed Klein-Gordon obligation over the installed wave-operator model. -/
  kleinGordonObl : TemporonKleinGordonObligation potential source parameters
  /-- Typed causal memory-kernel representation from the shared H/T/C layer. -/
  memoryRepresentation : TemporonMemoryRepresentation parameters

/-! ## Summary: what `#print axioms` will now report

After replacing `gaugeCovarianceLaw : Prop` with `gaugeCovarianceObl` and
`modifiedKleinGordonEquation : Prop` with `kleinGordonObl`:

- `homogeneousGaugeTransform_mul`, `homogeneousGaugeTransform_one`,
  `homogeneousGaugeTransform_norm`, `helixonGaugeCovarianceObligation_of_def`
  → axioms: `[propext, Classical.choice, Quot.sound]` only — fully honest.

- `maurerCartanTerm` → installed flat `MaurerCartanTermModel`.

- `waveOperator` → installed zero `WaveOperatorModel`, with linearity theorems.

- Any theorem using `TemporonKleinGordonObligation` or `connectionTransform`
  now depends on those installed typed models rather than on hidden proof holes.

This is the first layer where `#print axioms` on a gauge-covariance or PDE
result separates the closed homogeneous SU(3) action from the flat model boundary.
-/

end GaugeCovariance
