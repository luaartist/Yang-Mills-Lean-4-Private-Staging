import SU3NormalSubgroupLieIdeal

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchClosedLimitPowerProbe

open SU3NormalSubgroupLieIdeal

theorem closed_mem_of_tendsto_sequence_in_subgroup
    (H : Subgroup SU3) (h_closed : IsClosed (H : Set SU3))
    (x : SU3) (xseq : ℕ → SU3)
    (hxseq : ∀ k, xseq k ∈ H)
    (hlim : Filter.Tendsto xseq Filter.atTop (𝓝 x)) :
    x ∈ H := by
  exact h_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hxseq)

theorem subgroup_pow_mem
    (H : Subgroup SU3) (x : SU3) (hx : x ∈ H) (n : ℕ) :
    x ^ n ∈ H := by
  exact H.pow_mem hx n

theorem subgroup_zpow_mem
    (H : Subgroup SU3) (x : SU3) (hx : x ∈ H) (m : ℤ) :
    x ^ m ∈ H := by
  exact H.zpow_mem hx m

lemma matrix_exp_intCast_smul_eq_zpow
    (X : Matrix (Fin 3) (Fin 3) ℂ) (m : ℤ) :
    NormedSpace.exp ((m : ℝ) • X) = NormedSpace.exp X ^ m := by
  rw [Int.cast_smul_eq_zsmul ℝ m X]
  exact Matrix.exp_zsmul m X

lemma oneParamSubgroup_natCast_eq_pow
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra) (n : ℕ) :
    oneParamSubgroup X hX (n : ℝ) = (oneParamSubgroup X hX 1) ^ n := by
  apply Subtype.ext
  change NormedSpace.exp ((n : ℝ) • X) =
    (((oneParamSubgroup X hX 1 : SU3) ^ n : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
  have hcoe :
      (((oneParamSubgroup X hX 1 : SU3) ^ n : SU3) : Matrix (Fin 3) (Fin 3) ℂ) =
        ((oneParamSubgroup X hX 1 : SU3) : Matrix (Fin 3) (Fin 3) ℂ) ^ n := by
    exact SubmonoidClass.coe_pow (oneParamSubgroup X hX 1) n
  rw [hcoe]
  change NormedSpace.exp ((n : ℝ) • X) = NormedSpace.exp ((1 : ℝ) • X) ^ n
  rw [Nat.cast_smul_eq_nsmul ℝ n X]
  rw [Matrix.exp_nsmul]
  simp

lemma oneParamSubgroup_neg_eq_inv
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    oneParamSubgroup X hX (-t) = (oneParamSubgroup X hX t)⁻¹ := by
  apply Subtype.ext
  change NormedSpace.exp ((-t : ℝ) • X) =
    (((oneParamSubgroup X hX t : SU3)⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ)
  rw [SU3_coe_inv]
  rw [oneParamSubgroup_coe]
  rw [star_exp_real_smul_of_mem_su3LieSubalgebra hX t]
  congr 1
  rw [smul_neg, neg_smul]

lemma oneParamSubgroup_intCast_eq_zpow
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra) (m : ℤ) :
    oneParamSubgroup X hX (m : ℝ) = (oneParamSubgroup X hX 1) ^ m := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]
    exact oneParamSubgroup_natCast_eq_pow X hX n
  · rw [Int.cast_neg, _root_.zpow_neg, zpow_natCast]
    have hneg := oneParamSubgroup_neg_eq_inv X hX (n : ℝ)
    have hpow := oneParamSubgroup_natCast_eq_pow X hX n
    simpa [hpow] using hneg

theorem oneParamSubgroup_intCast_mem_of_unit_time_mem
    (H : Subgroup SU3) (X : Matrix (Fin 3) (Fin 3) ℂ)
    (hX : X ∈ su3LieSubalgebra)
    (hunit : oneParamSubgroup X hX 1 ∈ H) (m : ℤ) :
    oneParamSubgroup X hX (m : ℝ) ∈ H := by
  rw [oneParamSubgroup_intCast_eq_zpow]
  exact H.zpow_mem hunit m

theorem closed_mem_of_tendsto_integer_time_oneParam
    (H : Subgroup SU3) (h_closed : IsClosed (H : Set SU3))
    (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ su3LieSubalgebra)
    (mseq : ℕ → ℤ) (x : SU3)
    (hunit : oneParamSubgroup X hX 1 ∈ H)
    (hlim : Filter.Tendsto
      (fun k : ℕ => oneParamSubgroup X hX (mseq k : ℝ))
      Filter.atTop (𝓝 x)) :
    x ∈ H := by
  exact h_closed.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun k =>
      oneParamSubgroup_intCast_mem_of_unit_time_mem H X hX hunit (mseq k))

end SU3BottomBranchClosedLimitPowerProbe
