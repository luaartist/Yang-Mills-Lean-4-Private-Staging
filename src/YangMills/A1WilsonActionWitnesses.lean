import A1PhysicsDerivedQBridge
import WilsonBridgeSet
import FiniteTorusCanonical

open MillenniumYangMills MillenniumYangMillsDefs
open scoped BigOperators

noncomputable section

namespace MassGapBMethodology

/-!
# Wilson-Action Witness Audit

This module tests the concrete witness obligation introduced in
`A1PhysicsDerivedQBridge` against the current `Z3Ternary.excited` predicate.

The result is intentionally sharp:

* The current `GaugeActionGapWitness` is uninhabited.  A global non-vacuum
  center-sector configuration is `excited`, but the Wilson difference action is
  zero on global center shifts, contradicting a positive minimal gap.
* The usable finite target is therefore a reduced witness: require a genuine
  unit Wilson step along a link.  On that reduced sector, the abstract lower
  bound by `cFold` is proved, and a concrete two-site numerical witness is
  supplied.

`FiniteLatticeLinks` and `WilsonBridgeSet` supply the finite Wilson geometry and
bridge-side support infrastructure.  They do not, by themselves, prove the
positive minimum claimed by the unreduced `GaugeActionGapWitness`; that gap is
blocked by the global-center obstruction proved below.
-/

/-- The vacuum center configuration. -/
def centerVacuumConfig (N : ℕ) : GaugeLinkConfig N :=
  fun _ => 1

/-- A global non-vacuum center-sector configuration. -/
def constantZeroConfig (N : ℕ) : GaugeLinkConfig N :=
  fun _ => 0

@[simp] theorem centerVacuumConfig_is_vacuum (N : ℕ) :
    Z3Ternary.vacuum (centerVacuumConfig N) := by
  intro i
  rfl

theorem constantZeroConfig_is_excited {N : ℕ} (hN : 0 < N) :
    Z3Ternary.excited (constantZeroConfig N) := by
  refine ⟨⟨0, hN⟩, ?_⟩
  simp [constantZeroConfig]

@[simp] theorem ternaryDiff_centerVacuumConfig {N : ℕ}
    (e : Fin N × Fin N) :
    Z3Ternary.ternaryDiff (centerVacuumConfig N) e = 0 := by
  cases e
  simp [centerVacuumConfig, Z3Ternary.ternaryDiff, Z3Ternary.signed]

@[simp] theorem ternaryDiff_constantZeroConfig {N : ℕ}
    (e : Fin N × Fin N) :
    Z3Ternary.ternaryDiff (constantZeroConfig N) e = 0 := by
  cases e
  simp [constantZeroConfig, Z3Ternary.ternaryDiff, Z3Ternary.signed]

/-- The Wilson-style `Z3` action is blind to global center shifts. -/
theorem sTop_center_to_constantZero_eq_zero {N : ℕ}
    (links : Z3Ternary.LinkSet N) :
    Z3Ternary.sTop links (centerVacuumConfig N) (constantZeroConfig N) = 0 := by
  simp [Z3Ternary.sTop]

/-- No current `GaugeActionGapWitness` can exist on a positive finite set. -/
theorem not_gaugeActionGapWitness_of_positive_length {N : ℕ} (hN : 0 < N)
    (q : Z3TernaryInvariant N) :
    ¬ Nonempty (GaugeActionGapWitness q) := by
  rintro ⟨W⟩
  have hmin := W.gap_value_minimal (centerVacuumConfig N) (constantZeroConfig N)
    (centerVacuumConfig_is_vacuum N) (constantZeroConfig_is_excited hN)
  have hzero : q.sTop (centerVacuumConfig N) (constantZeroConfig N) = 0 := by
    rw [W.sTop_eq_wilson]
    exact sTop_center_to_constantZero_eq_zero q.links
  have hle : q.gap_value ≤ 0 := by
    simpa [hzero] using hmin
  exact (not_lt_of_ge hle) q.gap_pos

/-- No current `GaugeActionGapWitness` can exist at `N = 0` because no excited config exists. -/
theorem not_gaugeActionGapWitness_zero (q : Z3TernaryInvariant 0) :
    ¬ Nonempty (GaugeActionGapWitness q) := by
  rintro ⟨W⟩
  rcases W.excited_is_excited with ⟨i, _⟩
  exact Fin.elim0 i

/-- The current unreduced witness obligation is uninhabited for every finite `N`. -/
theorem not_gaugeActionGapWitness {N : ℕ} (q : Z3TernaryInvariant N) :
  ¬ Nonempty (GaugeActionGapWitness q) := by
  by_cases hN : N = 0
  · subst N
    exact not_gaugeActionGapWitness_zero q
  · exact not_gaugeActionGapWitness_of_positive_length (Nat.pos_of_ne_zero hN) q

/-- Consequently the currently bundled action-derived `Q` family cannot be inhabited. -/
theorem not_physicsDerivedQFamily : ¬ Nonempty PhysicsDerivedQFamily := by
  rintro ⟨P⟩
  exact not_gaugeActionGapWitness (P.Q 0) ⟨P.action_witness 0⟩

/-- A genuine reduced Wilson transition: a vacuum-to-excited pair with a unit step on a link. -/
def WilsonUnitStepTransition {N : ℕ} (q : Z3TernaryInvariant N)
    (Φv Φe : GaugeLinkConfig N) : Prop :=
  Z3Ternary.vacuum Φv ∧ Z3Ternary.excited Φe ∧
    ∃ e ∈ q.links,
      (Z3Ternary.ternaryDiff Φv e : ℤ) - Z3Ternary.ternaryDiff Φe e = 1

/-- A single unit Wilson step contributes exactly the fold constant `cFold`. -/
theorem cFold_le_wilsonActionGap_of_unit_step {N : ℕ}
    {q : Z3TernaryInvariant N} {Φv Φe : GaugeLinkConfig N}
    (h : WilsonUnitStepTransition q Φv Φe) :
    Z3Ternary.cFold ≤ wilsonActionGap q Φv Φe := by
  rcases h with ⟨_, _, e, he_mem, hstep⟩
  unfold wilsonActionGap Z3Ternary.sTop
  let term : Fin N × Fin N → ℝ := fun e' =>
    1 - Real.cos ((2 * Real.pi / 3) *
      ((Z3Ternary.ternaryDiff Φv e' : ℤ) - Z3Ternary.ternaryDiff Φe e'))
  have hnonneg : ∀ e' ∈ q.links, 0 ≤ term e' := by
    intro e' _
    dsimp [term]
    have hcos := Real.cos_le_one
      ((2 * Real.pi / 3) *
        ((Z3Ternary.ternaryDiff Φv e' : ℤ) - Z3Ternary.ternaryDiff Φe e'))
    linarith
  have hsingle : term e ≤ ∑ e' ∈ q.links, term e' :=
    Finset.single_le_sum hnonneg he_mem
  have hterm : term e = Z3Ternary.cFold := by
    dsimp [term]
    have hstepR :
        ((Z3Ternary.ternaryDiff Φv e : ℝ) -
          (Z3Ternary.ternaryDiff Φe e : ℝ)) = 1 := by
      exact_mod_cast hstep
    rw [hstepR]
    simp [Z3Ternary.cFold]
  rwa [hterm] at hsingle

/-- Reduced action-gap witness: minimality is only claimed on genuine unit-step transitions. -/
structure ReducedGaugeActionGapWitness {N : ℕ} (q : Z3TernaryInvariant N) where
  vacuum_config : GaugeLinkConfig N
  excited_config : GaugeLinkConfig N
  realized_unit_step : WilsonUnitStepTransition q vacuum_config excited_config
  gap_value_eq_wilsonActionGap :
    q.gap_value = wilsonActionGap q vacuum_config excited_config
  gap_value_minimal_on_unit_steps :
    ∀ Φv Φe, WilsonUnitStepTransition q Φv Φe → q.gap_value ≤ wilsonActionGap q Φv Φe

namespace TwoPointWilsonWitness

/-- The single link used by the concrete two-point reduced witness. -/
def link : Fin 2 × Fin 2 := (0, 1)

/-- One-link lattice for the concrete two-point reduced witness. -/
def links : Z3Ternary.LinkSet 2 := {link}

/-- Vacuum configuration on two sites. -/
def vacuum : GaugeLinkConfig 2 :=
  centerVacuumConfig 2

/-- First reduced excitation: one endpoint is shifted by one center step. -/
def excited : GaugeLinkConfig 2 :=
  fun i => if i = (0 : Fin 2) then 0 else 1

/-- Concrete two-point `Z3` invariant whose reported gap is the fold constant. -/
def q : Z3TernaryInvariant 2 :=
  Z3TernaryInvariant.ofWilson links vacuum Z3Ternary.cFold Z3Ternary.cFold_pos

theorem unit_step : WilsonUnitStepTransition q vacuum excited := by
  refine ⟨?_, ?_, link, ?_, ?_⟩
  · intro i
    rfl
  · refine ⟨(0 : Fin 2), ?_⟩
    simp [excited]
  · change link ∈ links
    simp [links]
  · norm_num [q, vacuum, excited, link, centerVacuumConfig,
      Z3Ternary.ternaryDiff, Z3Ternary.signed]

theorem wilsonActionGap_eq_cFold :
    wilsonActionGap q vacuum excited = Z3Ternary.cFold := by
  change Z3Ternary.sTop links vacuum excited = Z3Ternary.cFold
  simp [Z3Ternary.sTop, links, link, vacuum, excited, centerVacuumConfig,
    Z3Ternary.ternaryDiff, Z3Ternary.signed, Z3Ternary.cFold]

/-- Concrete finite reduced witness, closed by the abstract unit-step lower bound. -/
def reducedGaugeActionGapWitness : ReducedGaugeActionGapWitness q where
  vacuum_config := vacuum
  excited_config := excited
  realized_unit_step := unit_step
  gap_value_eq_wilsonActionGap := by
    rw [wilsonActionGap_eq_cFold]
    rfl
  gap_value_minimal_on_unit_steps := by
    intro Φv Φe hstep
    simpa [q] using cFold_le_wilsonActionGap_of_unit_step hstep

end TwoPointWilsonWitness

end MassGapBMethodology

end