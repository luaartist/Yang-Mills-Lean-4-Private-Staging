import SU3NormalSubgroupLieIdeal

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchLocalLogPreservationProbe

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

lemma eventually_ambient_inverse_mem_source
    (seq : ℕ → SU3)
    (hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      ambientExpLocalInverse (((seq n : SU3) : SU3Matrix)) ∈ ambientExpLocalChart.source := by
  exact (eventually_seq_matrix_mem_ambientExp_target seq hseq_lim).mono
    (fun _n hn => ambient_inverse_mem_source_of_target hn)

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

/-!
This probe discharges the skew-Hermitian half of local-log preservation:
the ambient local logarithm of a sequence of `SU3` elements tending to `1`
eventually satisfies `Zᴴ = -Z`.

The remaining tracelessness half is deliberately not encoded as a theorem here.
One expected route would need a local determinant/trace bridge such as
`det (NormedSpace.exp Z) = NormedSpace.exp (Matrix.trace Z)`, or a restricted
inverse-function theorem for the exponential map `SU3LieAlgebraModel → SU3`.
The current project explicitly notes that the determinant/trace theorem is
missing from Mathlib, and the restricted `SU3` local-surjectivity theorem is
exactly the Lie-subgroup bridge still being isolated.
-/

end SU3BottomBranchLocalLogPreservationProbe
