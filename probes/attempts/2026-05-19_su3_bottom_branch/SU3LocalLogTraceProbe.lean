import SU3NormalSubgroupLieIdeal
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchLocalLogTraceProbe

open SU3NormalSubgroupLieIdeal

lemma one_mem_ambientExpLocalChart_target :
    (1 : SU3Matrix) ∈ ambientExpLocalChart.target := by
  simpa [ambientExpLocalChart, NormedSpace.exp_zero] using
    ambient_exp_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target

lemma seq_matrix_tendsto_one
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => ((seq n : SU3) : SU3Matrix))
      Filter.atTop (nhds (1 : SU3Matrix)) := by
  have hcoe : Filter.Tendsto (fun n => ((seq n : SU3) : SU3Matrix))
      Filter.atTop (nhds (((1 : SU3) : SU3Matrix))) :=
    (continuous_subtype_val.tendsto (1 : SU3)).comp hseq_lim
  simpa using hcoe

lemma eventually_seq_matrix_mem_ambientExp_target
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      ((seq n : SU3) : SU3Matrix) ∈ ambientExpLocalChart.target := by
  exact (seq_matrix_tendsto_one seq hseq_lim).eventually
    (ambientExpLocalChart.open_target.mem_nhds one_mem_ambientExpLocalChart_target)

lemma ambient_inverse_mem_source_of_target
    {Y : SU3Matrix} (hY : Y ∈ ambientExpLocalChart.target) :
    ambientExpLocalInverse Y ∈ ambientExpLocalChart.source := by
  have hsource : ambientExpLocalChart.symm Y ∈ ambientExpLocalChart.symm.target :=
    ambientExpLocalChart.symm.map_source hY
  simpa [ambientExpLocalInverse, ambientExpLocalChart] using hsource

lemma ambient_inverse_seq_tendsto_zero
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n => ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))
      Filter.atTop (nhds (0 : SU3Matrix)) := by
  have hinv : Filter.Tendsto ambientExpLocalInverse
      (nhds (1 : SU3Matrix)) (nhds (0 : SU3Matrix)) := by
    simpa [ambientExpLocalInverse, NormedSpace.exp_zero] using
      ambient_exp_hasStrictFDerivAt_zero.localInverse_tendsto
  exact hinv.comp (seq_matrix_tendsto_one seq hseq_lim)

lemma eventually_star_ambient_inverse_mem_source
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      star (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) ∈
        ambientExpLocalChart.source := by
  have hstar_tendsto : Filter.Tendsto
      (fun n => star (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))))
      Filter.atTop (nhds (0 : SU3Matrix)) := by
    simpa using
      (continuous_star.tendsto (0 : SU3Matrix)).comp
        (ambient_inverse_seq_tendsto_zero seq hseq_lim)
  exact hstar_tendsto.eventually
    (ambientExpLocalChart_open_source.mem_nhds zero_mem_ambientExpLocalChart_source)

lemma eventually_neg_ambient_inverse_mem_source
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      -ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) ∈
        ambientExpLocalChart.source := by
  have hneg_tendsto : Filter.Tendsto
      (fun n => -ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))
      Filter.atTop (nhds (0 : SU3Matrix)) := by
    simpa using
      (continuous_neg.tendsto (0 : SU3Matrix)).comp
        (ambient_inverse_seq_tendsto_zero seq hseq_lim)
  exact hneg_tendsto.eventually
    (ambientExpLocalChart_open_source.mem_nhds zero_mem_ambientExpLocalChart_source)

lemma eventually_exp_ambient_inverse_seq_eq_seq_matrix
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      NormedSpace.exp (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) =
        ((seq n : SU3) : SU3Matrix) := by
  have hright : ∀ᶠ Y in nhds (1 : SU3Matrix),
      NormedSpace.exp (ambientExpLocalInverse Y) = Y := by
    simpa [ambientExpLocalInverse, NormedSpace.exp_zero] using
      ambient_exp_hasStrictFDerivAt_zero.eventually_right_inverse
  exact (seq_matrix_tendsto_one seq hseq_lim).eventually hright

lemma exp_star_eq_exp_neg_of_exp_eq_su3
    (g : SU3) (Z : SU3Matrix)
    (hZ : NormedSpace.exp Z = (g : SU3Matrix)) :
    NormedSpace.exp (star Z) = NormedSpace.exp (-Z) := by
  calc
    NormedSpace.exp (star Z)
        = star (NormedSpace.exp Z) := by
            simpa [Matrix.star_eq_conjTranspose] using
              (Matrix.exp_conjTranspose (A := Z))
    _ = star (g : SU3Matrix) := by rw [hZ]
    _ = ((g : SU3Matrix))⁻¹ := (coe_inv_eq_star g).symm
    _ = (NormedSpace.exp Z)⁻¹ := by rw [hZ]
    _ = NormedSpace.exp (-Z) := (Matrix.exp_neg Z).symm

lemma eventually_ambientLocalLog_skew_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      star (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) =
        -ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) := by
  filter_upwards
    [eventually_star_ambient_inverse_mem_source seq hseq_lim,
     eventually_neg_ambient_inverse_mem_source seq hseq_lim,
     eventually_exp_ambient_inverse_seq_eq_seq_matrix seq hseq_lim]
    with n hstar_source hneg_source hExp
  exact ambient_exp_injOn_source hstar_source hneg_source
    (exp_star_eq_exp_neg_of_exp_eq_su3 (seq n)
      (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) hExp)

lemma det_exp_eq_exp_trace_of_skew
    (X : SU3Matrix) (hSkew : star X = -X) :
    (NormedSpace.exp X).det = NormedSpace.exp X.trace := by
  have hSkew' : Xᴴ = -X := by
    simpa [Matrix.star_eq_conjTranspose] using hSkew
  have hH : (-Complex.I • X).IsHermitian :=
    SU3ExponentialMap.negI_smul_isHermitian_of_skew X hSkew'
  rw [SU3ExponentialMap.exp_X_conj X hH]
  rw [SU3ExponentialMap.exp_diag_X X hH]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUU :
      (SU3ExponentialMap.specU X hH).det *
        (star hH.eigenvectorUnitary : SU3Matrix).det = 1 := by
    rw [← Matrix.det_mul, SU3ExponentialMap.specU_mul_star X hH, Matrix.det_one]
  rw [show
        (SU3ExponentialMap.specU X hH).det *
          (∏ i : Fin 3, NormedSpace.exp (Complex.I *
            (SU3ExponentialMap.specEigs X hH i : ℂ))) *
          (star hH.eigenvectorUnitary : SU3Matrix).det
        = ((SU3ExponentialMap.specU X hH).det *
            (star hH.eigenvectorUnitary : SU3Matrix).det) *
          (∏ i : Fin 3, NormedSpace.exp (Complex.I *
            (SU3ExponentialMap.specEigs X hH i : ℂ))) from by ring]
  rw [hUU, one_mul]
  rw [SU3ExponentialMap.prod_exp_eq_exp_sum,
      SU3ExponentialMap.sum_smul_eq_smul_sum]
  have hTrace :
      X.trace = Complex.I *
        (∑ i : Fin 3, (SU3ExponentialMap.specEigs X hH i : ℂ)) := by
    have hSpec := SU3ExponentialMap.trace_negI_smul_eq_sum_eigen X hH
    have hTraceS : (-Complex.I • X).trace = -Complex.I * X.trace := by
      rw [Matrix.trace_smul]
      ring
    rw [hTraceS] at hSpec
    have hRecover : Complex.I * (-Complex.I * X.trace) = X.trace := by
      calc
        Complex.I * (-Complex.I * X.trace) = (Complex.I * -Complex.I) * X.trace := by ring
        _ = 1 * X.trace := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        _ = X.trace := by rw [one_mul]
    calc
      X.trace = Complex.I * (-Complex.I * X.trace) := hRecover.symm
      _ = Complex.I *
          (∑ i : Fin 3, (SU3ExponentialMap.specEigs X hH i : ℂ)) := by rw [hSpec]
  rw [hTrace]

lemma exp_trace_eq_one_of_exp_eq_su3
    (g : SU3) (Z : SU3Matrix)
    (hSkew : star Z = -Z)
    (hZ : NormedSpace.exp Z = (g : SU3Matrix)) :
    NormedSpace.exp Z.trace = 1 := by
  have hdetTrace := det_exp_eq_exp_trace_of_skew Z hSkew
  have hdetG : (g : SU3Matrix).det = 1 := SU3Connected.SU3.det_eq_one g
  rw [hZ, hdetG] at hdetTrace
  exact hdetTrace.symm

lemma complex_exp_eq_one_of_normed_exp_eq_one {z : ℂ}
    (hz : NormedSpace.exp z = 1) : Complex.exp z = 1 := by
  rwa [Complex.exp_eq_exp_ℂ]

lemma complex_exp_eq_one_near_zero {z : ℂ}
    (hzExp : NormedSpace.exp z = 1)
    (hzImLower : -Real.pi < z.im)
    (hzImUpper : z.im ≤ Real.pi) :
    z = 0 := by
  have hzExpC : Complex.exp z = Complex.exp 0 := by
    rw [Complex.exp_zero]
    exact complex_exp_eq_one_of_normed_exp_eq_one hzExp
  have hzeroLower : -Real.pi < (0 : ℂ).im := by
    simp
    linarith [Real.pi_pos]
  have hzeroUpper : (0 : ℂ).im ≤ Real.pi := by
    simp
    linarith [Real.pi_pos]
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
    hzImLower hzImUpper hzeroLower hzeroUpper hzExpC

lemma trace_ambient_inverse_seq_tendsto_zero
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n => Matrix.trace (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))))
      Filter.atTop (nhds (0 : ℂ)) := by
  have hcont : Continuous fun X : SU3Matrix => Matrix.trace X := by
    simpa using (continuous_id.matrix_trace : Continuous fun X : SU3Matrix => Matrix.trace X)
  simpa using hcont.tendsto (0 : SU3Matrix) |>.comp
    (ambient_inverse_seq_tendsto_zero seq hseq_lim)

lemma eventually_trace_im_in_exp_strip_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      -Real.pi < (Matrix.trace
        (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))).im ∧
      (Matrix.trace
        (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))).im ≤ Real.pi := by
  have him_tendsto : Filter.Tendsto
      (fun n => (Matrix.trace
        (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)))).im)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (continuous_im.tendsto (0 : ℂ)).comp
      (trace_ambient_inverse_seq_tendsto_zero seq hseq_lim)
  exact (him_tendsto.eventually
    (isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).mono
    (fun _ hn => ⟨hn.1, hn.2.le⟩)

lemma eventually_ambientLocalLog_trace_zero_of_seq
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      Matrix.trace (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) = 0 := by
  filter_upwards
    [eventually_ambientLocalLog_skew_of_seq seq hseq_lim,
     eventually_exp_ambient_inverse_seq_eq_seq_matrix seq hseq_lim,
     eventually_trace_im_in_exp_strip_of_seq seq hseq_lim]
    with n hSkew hExp hStrip
  exact complex_exp_eq_one_near_zero
    (exp_trace_eq_one_of_exp_eq_su3 (seq n)
      (ambientExpLocalInverse (((seq n : SU3) : SU3Matrix))) hSkew hExp)
    hStrip.1 hStrip.2

/-!
This probe isolates the trace-zero half of local-log preservation.

Mathlib's general identity
`Matrix.det (NormedSpace.exp A) = NormedSpace.exp (Matrix.trace A)` remains a TODO in
`Mathlib.Analysis.Normed.Algebra.MatrixExponential`.  The probe therefore proves the
needed special case for skew-Hermitian `3 × 3` complex matrices using the existing
spectral helpers from `SU3ExponentialMap`, then combines it with local smallness of
the trace and scalar `Complex.exp` injectivity on the standard strip.
-/

end SU3BottomBranchLocalLogTraceProbe
