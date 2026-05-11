Plan
The refactor should happen locally in torchlean4physics, with no repo recreation and no push workflow. Discovery also answered the proof question: this is not an empty Lean shell. There are real completed theorem bodies in MassGapTheorem.lean:46, there are explicit axioms in SU3.lean:469, and the remaining proof gaps are already tracked as obligations in README_ARCHITECTURE.lean:591. The main language/provenance cleanup seam is concentrated in QuantumInfinityHarness.lean:2708.

Phase A: remove nonessential provenance and loaded wording from QuantumInfinityHarness.lean, especially the awareness-style metadata case, DynamicFlux-style notes, and similar archive labels that are not used outside that file.
Phase A: rewrite architecture/docstring language in README_ARCHITECTURE.lean, YangMills.lean, and any other touched files so the repo states exactly what is proved, what is axiomatized, and what remains an obligation, without personality/truth framing or vague qualifiers.
Phase B: normalize public names that read like branding rather than mathematics, starting with theorem names in MassGapTheorem.lean and aliases in QuantumMeshStructural.lean. The goal is to strip rhetorical 729 branding from names while keeping the current concrete model intact.
Phase C: introduce staged dimension abstraction only in the low-risk seams first, especially QuantumMeshStructural.lean and ModelConstants.lean. This gives a generic dimension layer while preserving the current 729 instance and existing proofs.
Phase C: thread the safer abstractions into downstream consumers such as BridgeToClay.lean, YangMills.lean, and MassGapTheorem.lean only where that does not force proof rewrites.
Phase D: keep the full rewrite of the 729 witness core behind a separate approval gate. That work starts in ProjectionWitnessCertificates.lean, FStopReindexWitness.lean, FStopHamiltonianWitness.lean, and FStopPermutationEquivalence.lean. It is feasible, but it is the only genuinely high-risk part because many current arithmetic proofs rely on 729 being concrete.
Produce two review artifacts: a short in-repo markdown audit summarizing removed rhetoric, renamed symbols, and deferred items, plus a fuller external proof-status audit covering proved theorems, explicit axioms, and tracked obligations.
Relevant files

QuantumInfinityHarness.lean
README_ARCHITECTURE.lean
MassGapTheorem.lean
QuantumMeshStructural.lean
ModelConstants.lean
ProjectionWitnessCertificates.lean
FStopReindexWitness.lean
FStopHamiltonianWitness.lean
FStopPermutationEquivalence.lean
BridgeToClay.lean
YangMills.lean
SU3.lean
Verification

After the language cleanup, run file-scoped Lean checks on the touched modules and search for the removed loaded terms.
After the naming cleanup, recheck the renamed theorem and alias files and search for retired names.
After staged abstraction, validate the generic seam files first, then the first downstream consumers.
If Phase D is approved, validate in dependency order from ProjectionWitnessCertificates.lean outward before running a full lake build.
Finish with a full lake build and a final diff-check pass.
The recommendation is to execute Phases A through C first and stop there unless the staged abstraction still leaves a concrete problem unsolved. That gets you the de-mystified repo, the honest proof-status report, and the first real abstraction seam without detonating the proof-heavy witness layer. The plan is saved in session memory and ready for handoff if this matches what you want.