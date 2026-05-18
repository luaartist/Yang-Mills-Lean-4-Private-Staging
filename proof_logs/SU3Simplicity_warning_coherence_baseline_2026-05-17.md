# SU3Simplicity Warning Coherence Baseline (2026-05-17)

- Build status: success
- Warning count: 91
- Error count: 0

## Category Counts
- unused_simp_arg: 51
- noop_tactic: 15
- unreachable_tactic: 15
- sequencing_style: 10

## Anchor Hotspots (warnings >= 3)
- lemma bracket_1_combo_27 (lines 593-599): 8 warnings [unused_simp_arg:3, noop_tactic:2, unreachable_tactic:2, sequencing_style:1]
- lemma bracket_3_e7 (lines 606-612): 7 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1, sequencing_style:2]
- lemma bracket_5_e4 (lines 619-624): 7 warnings [unused_simp_arg:3, noop_tactic:2, unreachable_tactic:2]
- lemma ideal_contains_nonzero_01_combo (lines 536-541): 6 warnings [unused_simp_arg:1, noop_tactic:2, unreachable_tactic:2, sequencing_style:1]
- lemma ideal_contains_nonzero_34_combo (lines 555-560): 6 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1, sequencing_style:1]
- lemma ideal_contains_nonzero_56_combo (lines 577-582): 6 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1, sequencing_style:1]
- theorem bracket_iGellMann_3_0 (lines 98-102): 5 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1]
- theorem bracket_iGellMann_4_0 (lines 120-124): 5 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1]
- theorem bracket_iGellMann_5_0 (lines 87-91): 5 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1]
- theorem bracket_iGellMann_5_3 (lines 131-135): 5 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1]
- theorem bracket_iGellMann_6_0 (lines 109-113): 5 warnings [unused_simp_arg:3, noop_tactic:1, unreachable_tactic:1]
- lemma bracket_2_combo_01 (lines 506-511): 4 warnings [unused_simp_arg:3, sequencing_style:1]
- theorem ad7_sum (lines 435-442): 4 warnings [unused_simp_arg:3, sequencing_style:1]
- theorem ad2_sum (lines 420-423): 3 warnings [unused_simp_arg:3]
- theorem bracket_iGellMann_1_0 (lines 142-145): 3 warnings [unused_simp_arg:3]
- theorem gellMannMatrix_conjTranspose (lines 48-49): 3 warnings [unused_simp_arg:1, noop_tactic:1, unreachable_tactic:1]
- theorem project_34_from_vec (lines 474-480): 3 warnings [unused_simp_arg:2, sequencing_style:1]
- theorem project_56_from_vec (lines 493-499): 3 warnings [unused_simp_arg:2, sequencing_style:1]

## Coherence-First Action Rule
- Do not remove tactics preemptively.
- For each anchor, run targeted build after each tiny edit.
- When warning reveals a no-op tactic, convert to explicit connective lemma only if proof remains green.
- Preserve arithmetic closers (`Complex.I_sq`, `ring_nf`, `field_simp`) unless replacement proof is validated immediately.

## Step Log
- Step 1 (micro-batch, `gellMannMatrix_conjTranspose`): removed one dead `<;> ring` tail.
- Result: build stayed green (`errors=0`), warnings reduced from 91 to 89.
- Interpretation: dead-tail cleanup is safe when done one anchor at a time with immediate rebuild.
