import Mathlib
/-!
# Finite Sigma Constants

Records sigma-value evidence from the finite tensor-oracle as compiler-checkable
finite data.
-/

namespace FiniteSigmaConstants

def vacuumVectorLength : ℕ := 256

noncomputable def sigma0 : ℝ := 0.95700009
noncomputable def sigma1 : ℝ := 0.64202327
noncomputable def reportedDeltaGap : ℝ := 0.39917894
noncomputable def svRatio : ℝ := 0.67087065
noncomputable def leadingSigmaDifference : ℝ := sigma0 - sigma1

theorem vacuumVectorLength_eq_256 :
    vacuumVectorLength = 256 := by
  norm_num [vacuumVectorLength]

theorem sigma0_pos : 0 < sigma0 := by
  norm_num [sigma0]

theorem sigma1_pos : 0 < sigma1 := by
  norm_num [sigma1]

theorem sigma1_lt_sigma0 : sigma1 < sigma0 := by
  norm_num [sigma0, sigma1]

theorem sigma0_lt_one : sigma0 < 1 := by
  norm_num [sigma0]

theorem sigma1_lt_one : sigma1 < 1 := by
  norm_num [sigma1]

theorem svRatio_pos : 0 < svRatio := by
  norm_num [svRatio]

theorem svRatio_lt_one : svRatio < 1 := by
  norm_num [svRatio]

theorem reportedDeltaGap_pos : 0 < reportedDeltaGap := by
  norm_num [reportedDeltaGap]

theorem leadingSigmaDifference_pos : 0 < leadingSigmaDifference := by
  norm_num [leadingSigmaDifference, sigma0, sigma1]

theorem leadingSigmaDifference_lt_reportedDeltaGap :
    leadingSigmaDifference < reportedDeltaGap := by
  norm_num [leadingSigmaDifference, sigma0, sigma1, reportedDeltaGap]

theorem finiteSigmaContractionAndGap :
    sigma0 < 1 ∧ sigma1 < sigma0 ∧ 0 < reportedDeltaGap := by
  exact ⟨sigma0_lt_one, sigma1_lt_sigma0, reportedDeltaGap_pos⟩

end FiniteSigmaConstants
