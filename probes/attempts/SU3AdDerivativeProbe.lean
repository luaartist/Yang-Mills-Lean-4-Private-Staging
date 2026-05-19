import SU3NormalSubgroupLieIdeal
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Matrix

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open SU3NormalSubgroupLieIdeal
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

abbrev SU3MatProbe := Matrix (Fin 3) (Fin 3) ℂ

lemma probe_real_smul_eq_complex_smul (r : ℝ) (A : SU3MatProbe) :
    r • A = (r : ℂ) • A := by
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

lemma probe_star_exp_real_smul_of_mem_su3LieSubalgebra
    {X : SU3MatProbe} (hX : X ∈ su3LieSubalgebra) (t : ℝ) :
    star (NormedSpace.exp ((t : ℝ) • X)) =
      NormedSpace.exp ((t : ℝ) • (-X)) := by
  have hmul : NormedSpace.exp ((t : ℝ) • X) *
        NormedSpace.exp ((t : ℝ) • (-X)) = (1 : SU3MatProbe) := by
    have hComm : Commute ((t : ℝ) • X) ((t : ℝ) • (-X)) := by
      rw [smul_neg]
      exact (Commute.refl ((t : ℝ) • X)).neg_right
    rw [← Matrix.exp_add_of_commute _ _ hComm]
    have hsum : (t : ℝ) • X + (t : ℝ) • (-X) = (0 : SU3MatProbe) := by
      rw [smul_neg, add_neg_cancel]
    rw [hsum, NormedSpace.exp_zero]
  have hinv : (NormedSpace.exp ((t : ℝ) • X))⁻¹ =
      NormedSpace.exp ((t : ℝ) • (-X)) := Matrix.inv_eq_right_inv hmul
  have hstar : (NormedSpace.exp ((t : ℝ) • X))⁻¹ =
      star (NormedSpace.exp ((t : ℝ) • X)) := by
    simpa [oneParamSubgroup_coe] using
      coe_inv_eq_star (oneParamSubgroup X hX t)
  rw [← hstar]
  exact hinv

lemma probe_hasDerivAt_exp_conj_zero_complex (X Y : SU3MatProbe) :
    HasDerivAt
      (fun z : ℂ =>
        NormedSpace.exp ((z : ℂ) • X) * Y *
          NormedSpace.exp ((z : ℂ) • (-X)))
      (X * Y - Y * X) 0 := by
  have hleft : HasDerivAt (fun z : ℂ => NormedSpace.exp ((z : ℂ) • X)) X 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ))
  have hright : HasDerivAt (fun z : ℂ => NormedSpace.exp ((z : ℂ) • (-X))) (-X) 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-X) (0 : ℂ))
  simpa [sub_eq_add_neg] using (hleft.mul_const Y).mul hright

lemma probe_exp_conj_complex_quotient_tendsto (X Y : SU3MatProbe) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((((n + 1 : ℕ) : ℂ)) •
          (NormedSpace.exp (((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) • X) * Y *
              NormedSpace.exp (((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) • (-X)) - Y)))
      Filter.atTop (𝓝 (X * Y - Y * X)) := by
  let F : ℂ → SU3MatProbe := fun z =>
    NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X))
  have hderiv : HasDerivAt F (X * Y - Y * X) 0 := by
    simpa [F] using probe_hasDerivAt_exp_conj_zero_complex X Y
  have hs : Filter.Tendsto (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ))
      Filter.atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    · filter_upwards with n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero n : n + 1 ≠ 0)
      exact div_ne_zero one_ne_zero hn
  have hcomp := hderiv.tendsto_slope.comp hs
  simpa [Function.comp_def, F, slope_def_module, div_eq_mul_inv, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using hcomp

lemma probe_exp_conj_real_quotient_tendsto (X Y : SU3MatProbe) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((((n + 1 : ℕ) : ℝ)) •
          (NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • X) * Y *
              NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • (-X)) - Y)))
      Filter.atTop (𝓝 (X * Y - Y * X)) := by
  have hcomplex := probe_exp_conj_complex_quotient_tendsto X Y
  refine hcomplex.congr' ?_
  filter_upwards with n
  let r : ℝ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  let c : ℂ := (1 : ℂ) / ((n + 1 : ℕ) : ℂ)
  have hc : c = (r : ℂ) := by
    simp [r, c]
  have hXsmul : c • X = r • X := by
    calc
      c • X = (r : ℂ) • X := by rw [hc]
      _ = r • X := (probe_real_smul_eq_complex_smul r X).symm
  have hNegXsmul : c • (-X) = r • (-X) := by
    calc
      c • (-X) = (r : ℂ) • (-X) := by rw [hc]
      _ = r • (-X) := (probe_real_smul_eq_complex_smul r (-X)).symm
  let innerC : SU3MatProbe :=
    NormedSpace.exp (c • X) * Y * NormedSpace.exp (c • (-X)) - Y
  let innerR : SU3MatProbe :=
    NormedSpace.exp (r • X) * Y * NormedSpace.exp (r • (-X)) - Y
  have hinner : innerC = innerR := by
    simp [innerC, innerR, hXsmul, hNegXsmul]
  calc
    (((n + 1 : ℕ) : ℂ) • innerC)
        = ((((n + 1 : ℕ) : ℝ) : ℂ) • innerC) := by norm_num
    _ = (((n + 1 : ℕ) : ℝ) • innerC) :=
      (probe_real_smul_eq_complex_smul (((n + 1 : ℕ) : ℝ)) innerC).symm
    _ = (((n + 1 : ℕ) : ℝ) • innerR) := by rw [hinner]

lemma probe_bracket_mem_lieAlgebraOfSubgroup {H : Subgroup SU3} [H.Normal]
    {X Y : SU3MatProbe}
    (hX : X ∈ lieAlgebraOfSubgroup H)
    (hY : Y ∈ lieAlgebraOfSubgroup H) :
    X * Y - Y * X ∈ lieAlgebraOfSubgroup H := by
  let Zseq : ℕ → SU3MatProbe := fun n =>
    (((n + 1 : ℕ) : ℝ) •
      (NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • X) * Y *
          NormedSpace.exp (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) • (-X)) - Y))
  have hZ_su3 : X * Y - Y * X ∈ su3LieSubalgebra := by
    simpa [Ring.lie_def] using su3LieSubalgebra.lie_mem hX.1 hY.1
  have hZseq : ∀ n : ℕ, Zseq n ∈ lieAlgebraOfSubgroup H := by
    intro n
    let r : ℝ := (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
    let g : SU3 := oneParamSubgroup X hX.1 r
    have hconj :
        (NormedSpace.exp (r • X) * Y * star (NormedSpace.exp (r • X)))
          ∈ lieAlgebraOfSubgroup H := by
      simpa [g, oneParamSubgroup_coe] using ad_invariant_matrix hY g
    have hstar : star (NormedSpace.exp (r • X)) = NormedSpace.exp (r • (-X)) :=
      probe_star_exp_real_smul_of_mem_su3LieSubalgebra hX.1 r
    have hconj' :
        (NormedSpace.exp (r • X) * Y * NormedSpace.exp (r • (-X)))
          ∈ lieAlgebraOfSubgroup H := by
      simpa [hstar] using hconj
    have hnegY : (-Y) ∈ lieAlgebraOfSubgroup H := by
      simpa using realSmul_mem_lieAlgebraOfSubgroup (-1 : ℝ) hY
    have hdiff :
        (NormedSpace.exp (r • X) * Y * NormedSpace.exp (r • (-X)) - Y)
          ∈ lieAlgebraOfSubgroup H := by
      simpa [sub_eq_add_neg] using add_mem_lieAlgebraOfSubgroup hconj' hnegY
    simpa [Zseq, r] using
      realSmul_mem_lieAlgebraOfSubgroup (((n + 1 : ℕ) : ℝ)) hdiff
  have hlim : Filter.Tendsto Zseq Filter.atTop (𝓝 (X * Y - Y * X)) := by
    simpa [Zseq] using probe_exp_conj_real_quotient_tendsto X Y
  exact mem_lieAlgebraOfSubgroup_of_tendsto hZ_su3 hZseq hlim
