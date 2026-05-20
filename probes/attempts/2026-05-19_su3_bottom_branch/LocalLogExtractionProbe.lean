import SU3NormalSubgroupLieIdeal

open Matrix Complex MillenniumYangMillsDefs
open NormedSpace
open scoped Matrix.Norms.L2Operator Topology

namespace SU3BottomBranchLocalLogExtractionProbe

open SU3NormalSubgroupLieIdeal

lemma one_mem_ambientExpLocalChart_target :
    (1 : SU3Matrix) ∈ ambientExpLocalChart.target := by
  simpa [ambientExpLocalChart, NormedSpace.exp_zero] using
    ambient_exp_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target

lemma ambientExpLocalChart_open_target : IsOpen ambientExpLocalChart.target :=
  ambientExpLocalChart.open_target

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
    (ambientExpLocalChart_open_target.mem_nhds one_mem_ambientExpLocalChart_target)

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

/-!
The next unproven mathematical obligation is intentionally not hidden here:
for `seq n : SU3`, prove eventually

`ambientExpLocalInverse ((seq n : SU3) : SU3Matrix) ∈ su3LieSubalgebra`.

The ambient inverse-function theorem gives target membership, a right inverse,
source membership, and convergence to `0`; it does not by itself prove that the
ambient local logarithm preserves the `SU3` Lie algebra carrier.
-/

end SU3BottomBranchLocalLogExtractionProbe
