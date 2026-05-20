import SU3NormalSubgroupLieIdeal
import Mathlib.Algebra.Order.Floor.Ring

open Filter
open scoped Topology

namespace SU3BottomBranchIntegerApproximationProbe

lemma floor_mul_error_bounds (t b : ℝ) (hb : 0 < b) :
    0 ≤ t - ((⌊t / b⌋ : ℤ) : ℝ) * b ∧
      t - ((⌊t / b⌋ : ℤ) : ℝ) * b ≤ b := by
  have hfloor : ((⌊t / b⌋ : ℤ) : ℝ) ≤ t / b := Int.floor_le (t / b)
  have hlt : t / b < ((⌊t / b⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (t / b)
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hfloor hb.le
    have hle : ((⌊t / b⌋ : ℤ) : ℝ) * b ≤ t := by
      simpa [div_mul_cancel₀ t hb.ne'] using hmul
    linarith
  · have hmul := mul_lt_mul_of_pos_right hlt hb
    have hlt' : t < (((⌊t / b⌋ : ℤ) : ℝ) + 1) * b := by
      simpa [div_mul_cancel₀ t hb.ne'] using hmul
    linarith

lemma abs_floor_mul_sub_le (t b : ℝ) (hb : 0 < b) :
    |((⌊t / b⌋ : ℤ) : ℝ) * b - t| ≤ b := by
  have hbounds := floor_mul_error_bounds t b hb
  calc
    |((⌊t / b⌋ : ℤ) : ℝ) * b - t| =
        |t - ((⌊t / b⌋ : ℤ) : ℝ) * b| := abs_sub_comm _ _
    _ = t - ((⌊t / b⌋ : ℤ) : ℝ) * b := abs_of_nonneg hbounds.1
    _ ≤ b := hbounds.2

theorem exists_int_multiples_tendsto
    (t : ℝ) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (ha_pos : ∀ n, 0 < a n) :
    ∃ m : ℕ → ℤ, Tendsto (fun n => (m n : ℝ) * a n) atTop (𝓝 t) := by
  refine ⟨fun n => ⌊t / a n⌋, ?_⟩
  have hbound : ∀ n,
      |(((⌊t / a n⌋ : ℤ) : ℝ) * a n) - t| ≤ a n := by
    intro n
    exact abs_floor_mul_sub_le t (a n) (ha_pos n)
  have habs_tendsto :
      Tendsto (fun n => |(((⌊t / a n⌋ : ℤ) : ℝ) * a n) - t|) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun n => abs_nonneg _)
      hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_tendsto

end SU3BottomBranchIntegerApproximationProbe
