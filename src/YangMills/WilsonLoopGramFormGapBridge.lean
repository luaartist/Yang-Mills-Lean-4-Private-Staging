import DouglasTheoremTransport

/-!
# Explicit 729-Channel Wilson-Loop Gram Projector & Quadratic-Form Gap Bridge

Machine-checked formalization of the two milestone surfaces recommended for the
regulated Wilson-to-continuum spine:

1. **§1. Oriented Closed Lattice Loops & `(ℤ/9ℤ)³` Heisenberg-Indexed 729 Features:**
   - Arbitrary oriented lattice paths `ValidOrientedPath L p r` (`forward = true` for `U_e`,
     `forward = false` for `U_e⁻¹`) and closed loops `ClosedLatticeLoop L` on
     `FiniteLatticeLinks.LinkField L`.
   - Exact `SU(3)` gauge covariance `pathHolonomy_gauge_covariant` and gauge invariance
     `normalizedLoopTrace_gauge_invariant` of `W(U) = (1/3) Re Tr(∏ U_e^{±1})`.
   - Non-abelian discrete Heisenberg group `HeisenbergZ9Label` on `(ℤ/9ℤ)³` of exact
     cardinality `729`, with smeared loop feature maps `Shell729FeatureMap L`.

2. **§2. Physical Vacuum Centering & Moore–Penrose Gram Projector `P = Φ G⁺ Φ†`:**
   - Vacuum centering `vacuumCenter Ω w = w - ⟨Ω, w⟩ Ω` orthogonal to unit vacuum `Ω`.
   - Physical Gram matrix `G_{hk} = ⟨φ_h, φ_k⟩` (`Gᵀ = G`, `⟨c, G c⟩ = ‖Φ c‖² ≥ 0`,
     and `G c = 0 ↔ Φ c = 0` characterizing rank deficiency `< 729`).
   - Explicit Gram projector `P ψ = Φ (G⁺ (Φ† ψ))` from any symmetric Moore–Penrose
     generalized inverse `G⁺` (`G G⁺ G = G`, `G⁺ G G⁺ = G⁺`, `(G⁺)ᵀ = G⁺`), proved:
     - Self-adjoint: `⟨P ψ₁, ψ₂⟩ = ⟨ψ₁, P ψ₂⟩`,
     - Idempotent: `P (P ψ) = P ψ`,
     - Contractive / Pythagorean (`0 ≤ P ≤ I`): `‖ψ‖² = ‖P ψ‖² + ‖ψ - P ψ‖²`,
     - Exact channel fixation even when `G` is singular: `P φ_h = φ_h` for all `h`,
     - Basis-change invariant: any invertible recombination `φ̃ = Φ ∘ S` yields the
       identical Hilbert-space projector `P̃ ψ = P ψ` unless an intertwining group
       action on `H` distinguishes the basis.

3. **§3. Relative Quadratic-Form Block Gap Inequality & `HasMassGap` Bridge:**
   - Proves that if an energy quadratic form splits across `p = P ψ` and `q = ψ - P ψ` as
     `𝔥(ψ) = 𝔞(p) + 𝔡(q) + 2 𝔟(p, q)` with `𝔞(p) ≥ Δ_str ‖p‖²`, `𝔡(q) ≥ M_rem ‖q‖²`, and
     form-bounded cross coupling `|𝔟(p, q)| ≤ η √(𝔞(p) 𝔡(q))` (`0 ≤ η < 1`), then
     `(1 - η) min(Δ_str, M_rem) ‖ψ‖² ≤ 𝔥(ψ)` with strictly positive gap, without requiring
     boundedness of the off-diagonal operator in Hilbert norm.
   - Derives the scalar off-diagonal bound `|𝔟(p, q)| ≤ V ‖p‖ ‖q‖` (`V < √(Δ_str M_rem)`)
     as a special case with `η = V / √(Δ_str M_rem) < 1`, and wires the result directly
     into `MillenniumYangMillsDefs.HasMassGap`.
-/

noncomputable section

open scoped BigOperators Matrix
open MillenniumYangMills MillenniumYangMillsDefs

namespace WilsonLoopGramFormGapBridge

/-! ## §1. Oriented Closed Lattice Loops & `(ℤ/9ℤ)³` Heisenberg 729-Channel Features -/

/-- A single oriented step along a lattice link (`forward = true` traverses `source → target`
    with `U_e`; `forward = false` traverses `target → source` with `U_e⁻¹`). -/
structure OrientedLinkStep (L : Nat) where
  link : FiniteLatticeLinks.LatticeLink L
  forward : Bool
deriving DecidableEq

/-- Initial lattice site of an oriented link step. -/
def OrientedLinkStep.startSite {L : Nat} (s : OrientedLinkStep L) :
    FiniteTorusReflection.FiniteTorus4 L :=
  if s.forward then s.link.source else s.link.target

/-- Terminal lattice site of an oriented link step. -/
def OrientedLinkStep.endSite {L : Nat} (s : OrientedLinkStep L) :
    FiniteTorusReflection.FiniteTorus4 L :=
  if s.forward then s.link.target else s.link.source

/-- `SU(3)` parallel transport factor `U_e^{±1}` for one oriented step. -/
def OrientedLinkStep.evalLink {L : Nat} (U : FiniteLatticeLinks.LinkField L)
    (s : OrientedLinkStep L) : SU3 :=
  if s.forward then U s.link else (U s.link)⁻¹

/-- Every oriented link step transforms covariantly as `g(start) * U_step * g(end)⁻¹`. -/
theorem OrientedLinkStep.evalLink_gauge_covariant {L : Nat}
    (g : FiniteTorusReflection.FiniteTorus4 L → SU3)
    (U : FiniteLatticeLinks.LinkField L)
    (s : OrientedLinkStep L) :
    s.evalLink (DouglasTheoremTransport.gaugeTransformLinkField g U) =
      g s.startSite * s.evalLink U * (g s.endSite)⁻¹ := by
  unfold OrientedLinkStep.evalLink OrientedLinkStep.startSite OrientedLinkStep.endSite
    DouglasTheoremTransport.gaugeTransformLinkField
  cases s.forward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    group
  · simp only [↓reduceIte]

/-- Composable sequence of head-to-tail oriented lattice link steps from `p` to `r`. -/
inductive ValidOrientedPath (L : Nat) :
    FiniteTorusReflection.FiniteTorus4 L →
    FiniteTorusReflection.FiniteTorus4 L → Type where
  | nil (p : FiniteTorusReflection.FiniteTorus4 L) : ValidOrientedPath L p p
  | cons {p q r : FiniteTorusReflection.FiniteTorus4 L}
      (step : OrientedLinkStep L)
      (hstart : step.startSite = p)
      (hend : step.endSite = q)
      (rest : ValidOrientedPath L q r) : ValidOrientedPath L p r

/-- Ordered `SU(3)` holonomy along any `ValidOrientedPath`. -/
def pathHolonomy {L : Nat} (U : FiniteLatticeLinks.LinkField L)
    {p r : FiniteTorusReflection.FiniteTorus4 L} :
    ValidOrientedPath L p r → SU3
  | .nil _ => 1
  | .cons step _ _ rest => step.evalLink U * pathHolonomy U rest

/-- **Exact Path Gauge Covariance:**
    Holonomy along any oriented lattice path from `p` to `r` transforms as `g(p) * U_γ * g(r)⁻¹`. -/
theorem pathHolonomy_gauge_covariant {L : Nat}
    (g : FiniteTorusReflection.FiniteTorus4 L → SU3)
    (U : FiniteLatticeLinks.LinkField L)
    {p r : FiniteTorusReflection.FiniteTorus4 L}
    (γ : ValidOrientedPath L p r) :
    pathHolonomy (DouglasTheoremTransport.gaugeTransformLinkField g U) γ =
      g p * pathHolonomy U γ * (g r)⁻¹ := by
  induction γ with
  | nil p =>
    unfold pathHolonomy
    group
  | cons step hstart hend rest ih =>
    unfold pathHolonomy
    rw [OrientedLinkStep.evalLink_gauge_covariant, hstart, hend, ih]
    group

/-- A closed oriented lattice loop rooted at `base`. -/
structure ClosedLatticeLoop (L : Nat) where
  base : FiniteTorusReflection.FiniteTorus4 L
  loop : ValidOrientedPath L base base

/-- Normalized real Wilson loop observable `(1/3) Re Tr (∏_{e ∈ γ} U_e^{σ(e,γ)})`. -/
def normalizedLoopTrace {L : Nat} (U : FiniteLatticeLinks.LinkField L)
    (C : ClosedLatticeLoop L) : ℝ :=
  (Matrix.trace ((pathHolonomy U C.loop : SU3) : Matrix (Fin 3) (Fin 3) ℂ)).re / 3

/-- **Exact Gauge Invariance of Arbitrary Oriented Closed Wilson Loops:** -/
theorem normalizedLoopTrace_gauge_invariant {L : Nat}
    (g : FiniteTorusReflection.FiniteTorus4 L → SU3)
    (U : FiniteLatticeLinks.LinkField L)
    (C : ClosedLatticeLoop L) :
    normalizedLoopTrace (DouglasTheoremTransport.gaugeTransformLinkField g U) C =
      normalizedLoopTrace U C := by
  unfold normalizedLoopTrace
  rw [pathHolonomy_gauge_covariant, DouglasTheoremTransport.su3_trace_conj_invariant]

/-- Discrete Heisenberg channel index `(x, y, z) ∈ (ℤ/9ℤ)³` (`9³ = 729` candidate labels). -/
structure HeisenbergZ9Label where
  x : ZMod 9
  y : ZMod 9
  z : ZMod 9
deriving DecidableEq

/-- Equivalence with `(ZMod 9) × (ZMod 9) × (ZMod 9)` providing `Fintype` of cardinality `729`. -/
def heisenbergZ9ProdEquiv : HeisenbergZ9Label ≃ ZMod 9 × ZMod 9 × ZMod 9 where
  toFun a := (a.x, a.y, a.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv a := by cases a; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

instance : Fintype HeisenbergZ9Label :=
  Fintype.ofEquiv (ZMod 9 × ZMod 9 × ZMod 9) heisenbergZ9ProdEquiv.symm

theorem card_heisenbergZ9Label : Fintype.card HeisenbergZ9Label = 729 := by
  rw [Fintype.card_congr heisenbergZ9ProdEquiv]
  simp [Fintype.card_prod]

/-- Non-abelian discrete Heisenberg group law `(x,y,z)(x',y',z') = (x+x', y+y', z+z'+xy') mod 9`. -/
instance : Mul HeisenbergZ9Label :=
  ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩

instance : One HeisenbergZ9Label := ⟨⟨0, 0, 0⟩⟩

instance : Inv HeisenbergZ9Label :=
  ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

@[simp] lemma heisenbergZ9_mul_def (a b : HeisenbergZ9Label) :
    a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl

@[simp] lemma heisenbergZ9_one_def :
    (1 : HeisenbergZ9Label) = ⟨0, 0, 0⟩ := rfl

@[simp] lemma heisenbergZ9_inv_def (a : HeisenbergZ9Label) :
    a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

instance : Group HeisenbergZ9Label where
  mul_assoc a b c := by
    simp only [heisenbergZ9_mul_def]
    congr 1 <;> ring
  one_mul a := by
    cases a
    simp only [heisenbergZ9_mul_def, heisenbergZ9_one_def]
    congr 1 <;> ring
  mul_one a := by
    cases a
    simp only [heisenbergZ9_mul_def, heisenbergZ9_one_def]
    congr 1 <;> ring
  inv_mul_cancel a := by
    cases a
    simp only [heisenbergZ9_mul_def, heisenbergZ9_one_def, heisenbergZ9_inv_def]
    congr 1 <;> ring

theorem heisenbergZ9_non_abelian :
    ∃ a b : HeisenbergZ9Label, a * b ≠ b * a := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
  intro h
  have hz : ((⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : HeisenbergZ9Label)).z =
      ((⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ : HeisenbergZ9Label)).z := congrArg HeisenbergZ9Label.z h
  change ((0 : ZMod 9) + 0 + 1 * 1) = (0 + 0 + 0 * 0) at hz
  revert hz
  decide

/-- Smeared single-shell Wilson-loop observable `W_h(U) = ∑_j w_{h,j} (1/3) Re Tr U(γ_{h,j})`. -/
structure SmearedLoopObservable (L : Nat) where
  terms : List (ℝ × ClosedLatticeLoop L)

/-- Evaluate a smeared Wilson-loop observable on a link field `U`. -/
def SmearedLoopObservable.eval {L : Nat}
    (W : SmearedLoopObservable L) (U : FiniteLatticeLinks.LinkField L) : ℝ :=
  (W.terms.map fun p => p.1 * normalizedLoopTrace U p.2).sum

theorem SmearedLoopObservable.eval_gauge_invariant {L : Nat}
    (W : SmearedLoopObservable L)
    (g : FiniteTorusReflection.FiniteTorus4 L → SU3)
    (U : FiniteLatticeLinks.LinkField L) :
    W.eval (DouglasTheoremTransport.gaugeTransformLinkField g U) = W.eval U := by
  unfold SmearedLoopObservable.eval
  congr 1
  apply List.map_congr_left
  intro p _
  rw [normalizedLoopTrace_gauge_invariant]

/-- Full 729-channel smeared Wilson-loop feature map indexed by `HeisenbergZ9Label`. -/
abbrev Shell729FeatureMap (L : Nat) := HeisenbergZ9Label → SmearedLoopObservable L

theorem eval729Features_gauge_invariant {L : Nat}
    (F : Shell729FeatureMap L)
    (g : FiniteTorusReflection.FiniteTorus4 L → SU3)
    (U : FiniteLatticeLinks.LinkField L) :
    (fun h => (F h).eval (DouglasTheoremTransport.gaugeTransformLinkField g U)) =
      (fun h => (F h).eval U) := by
  funext h
  exact (F h).eval_gauge_invariant g U

/-! ## §2. Vacuum Centering & Physical Moore–Penrose Gram Projector `P = Φ G⁺ Φ†` -/

section GramProjector

set_option linter.unusedSectionVars false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Vacuum-centered physical state `φ_h = w_h - ⟨Ω, w_h⟩ Ω`. -/
def vacuumCenter (Ω w : H) : H :=
  w - inner ℝ Ω w • Ω

/-- Vacuum centering produces a vector strictly orthogonal to any normalized vacuum `‖Ω‖ = 1`. -/
theorem inner_vacuum_vacuumCenter_eq_zero {Ω : H} (hΩ : ‖Ω‖ = 1) (w : H) :
    inner ℝ Ω (vacuumCenter Ω w) = 0 := by
  unfold vacuumCenter
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ]
  ring

/-- Synthesis operator `Φ : (ι → ℝ) → H` sending coefficient vector `c` to `∑_h c_h φ_h`. -/
def channelSynthesis (φ : ι → H) (c : ι → ℝ) : H :=
  ∑ h : ι, c h • φ h

lemma channelSynthesis_add (φ : ι → H) (c d : ι → ℝ) :
    channelSynthesis φ (c + d) = channelSynthesis φ c + channelSynthesis φ d := by
  unfold channelSynthesis
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma channelSynthesis_sub (φ : ι → H) (c d : ι → ℝ) :
    channelSynthesis φ (c - d) = channelSynthesis φ c - channelSynthesis φ d := by
  unfold channelSynthesis
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma channelSynthesis_zero (φ : ι → H) :
    channelSynthesis φ 0 = 0 := by
  unfold channelSynthesis
  simp

/-- Analysis operator `Φ† : H → (ι → ℝ)` sending `ψ` to `(⟨φ_k, ψ⟩)_k`. -/
def channelAnalysis (φ : ι → H) (ψ : H) : ι → ℝ :=
  fun k => inner ℝ (φ k) ψ

/-- Physical Hilbert-space Gram matrix `G_{hk} = ⟨φ_h, φ_k⟩`. -/
def physicalGramMatrix (φ : ι → H) : Matrix ι ι ℝ :=
  fun h k => inner ℝ (φ h) (φ k)

/-- Adjoint identity `⟨Φ c, ψ⟩_H = ⟨c, Φ† ψ⟩_{ℝ^ι}`. -/
theorem inner_channelSynthesis_eq_dotProduct (φ : ι → H) (c : ι → ℝ) (ψ : H) :
    inner ℝ (channelSynthesis φ c) ψ = dotProduct c (channelAnalysis φ ψ) := by
  unfold channelSynthesis channelAnalysis dotProduct
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro h _
  rw [inner_smul_left]
  simp

/-- Composition identity `Φ† (Φ c) = G c`. -/
theorem channelAnalysis_channelSynthesis (φ : ι → H) (c : ι → ℝ) :
    channelAnalysis φ (channelSynthesis φ c) = (physicalGramMatrix φ).mulVec c := by
  funext k
  unfold channelAnalysis channelSynthesis physicalGramMatrix Matrix.mulVec dotProduct
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [inner_smul_right, mul_comm]

/-- The physical Gram matrix is symmetric: `Gᵀ = G`. -/
theorem physicalGramMatrix_transpose (φ : ι → H) :
    (physicalGramMatrix φ)ᵀ = physicalGramMatrix φ := by
  ext h k
  simp only [Matrix.transpose_apply, physicalGramMatrix, real_inner_comm]

/-- Quadratic form identity `‖Φ c‖² = ⟨c, G c⟩ ≥ 0` (Gram positive semidefiniteness). -/
theorem norm_sq_channelSynthesis_eq_gram_quadForm (φ : ι → H) (c : ι → ℝ) :
    ‖channelSynthesis φ c‖ ^ 2 = dotProduct c ((physicalGramMatrix φ).mulVec c) := by
  rw [← real_inner_self_eq_norm_sq, inner_channelSynthesis_eq_dotProduct,
    channelAnalysis_channelSynthesis]

theorem physicalGramMatrix_posSemidef (φ : ι → H) (c : ι → ℝ) :
    0 ≤ dotProduct c ((physicalGramMatrix φ).mulVec c) := by
  rw [← norm_sq_channelSynthesis_eq_gram_quadForm]
  exact sq_nonneg _

/-- **Rank-Deficiency Characterization:**
    `G c = 0` holds if and only if `∑_h c_h φ_h = 0` in the physical Hilbert space `H`. -/
theorem physicalGramMatrix_mulVec_eq_zero_iff (φ : ι → H) (c : ι → ℝ) :
    (physicalGramMatrix φ).mulVec c = 0 ↔ channelSynthesis φ c = 0 := by
  constructor
  · intro hGc
    have hsq : ‖channelSynthesis φ c‖ ^ 2 = 0 := by
      rw [norm_sq_channelSynthesis_eq_gram_quadForm, hGc]
      simp
    have hnorm : ‖channelSynthesis φ c‖ = 0 := sq_eq_zero_iff.mp hsq
    exact norm_eq_zero.mp hnorm
  · intro hΦ
    rw [← channelAnalysis_channelSynthesis, hΦ]
    funext k
    simp [channelAnalysis]

/-- Symmetric Moore–Penrose / reflexive generalized inverse `G⁺` of a symmetric Gram matrix `G`.
    Every real symmetric matrix admits a canonical spectral generalized inverse satisfying these
    three identities even when `G` is singular (`rank(G) < |ι|`). -/
structure SymmetricGeneralizedInverse (G : Matrix ι ι ℝ) where
  pinv : Matrix ι ι ℝ
  symm : pinvᵀ = pinv
  mul_pinv_mul : G * pinv * G = G
  pinv_mul_pinv : pinv * G * pinv = pinv

/-- **Explicit Physical Gram Projector `P = Φ G⁺ Φ†`:**
    `P ψ = ∑_h (∑_k (G⁺)_{hk} ⟨φ_k, ψ⟩) φ_h`. -/
def gramProjector (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ : H) : H :=
  channelSynthesis φ (ginv.pinv.mulVec (channelAnalysis φ ψ))

private lemma dotProduct_mulVec_of_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M)
    (u v : ι → ℝ) :
    dotProduct (M.mulVec u) v = dotProduct u (M.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : M j i = M i j := by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

theorem gramProjector_add (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ₁ ψ₂ : H) :
    gramProjector φ ginv (ψ₁ + ψ₂) =
      gramProjector φ ginv ψ₁ + gramProjector φ ginv ψ₂ := by
  unfold gramProjector
  have hana : channelAnalysis φ (ψ₁ + ψ₂) = channelAnalysis φ ψ₁ + channelAnalysis φ ψ₂ := by
    funext k
    simp [channelAnalysis, inner_add_right]
  rw [hana, Matrix.mulVec_add, channelSynthesis_add]

theorem gramProjector_smul (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (r : ℝ) (ψ : H) :
    gramProjector φ ginv (r • ψ) = r • gramProjector φ ginv ψ := by
  unfold gramProjector
  have hana : channelAnalysis φ (r • ψ) = r • channelAnalysis φ ψ := by
    funext k
    simp [channelAnalysis, inner_smul_right]
  rw [hana, Matrix.mulVec_smul]
  unfold channelSynthesis
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **Self-Adjointness of `P = Φ G⁺ Φ†`:** -/
theorem gramProjector_selfAdjoint (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ₁ ψ₂ : H) :
    inner ℝ (gramProjector φ ginv ψ₁) ψ₂ = inner ℝ ψ₁ (gramProjector φ ginv ψ₂) := by
  unfold gramProjector
  rw [inner_channelSynthesis_eq_dotProduct, real_inner_comm _ ψ₁,
    inner_channelSynthesis_eq_dotProduct,
    dotProduct_mulVec_of_symm ginv.symm, dotProduct_comm]

/-- **Idempotence of `P = Φ G⁺ Φ†` (`P² = P`):** -/
theorem gramProjector_idem (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ : H) :
    gramProjector φ ginv (gramProjector φ ginv ψ) = gramProjector φ ginv ψ := by
  unfold gramProjector
  rw [channelAnalysis_channelSynthesis, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ginv.pinv_mul_pinv]

/-- Norm-square identity `‖P ψ‖² = ⟨ψ, P ψ⟩` (`P ≥ 0`). -/
theorem gramProjector_norm_sq_eq_inner (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ : H) :
    ‖gramProjector φ ginv ψ‖ ^ 2 = inner ℝ ψ (gramProjector φ ginv ψ) := by
  rw [← real_inner_self_eq_norm_sq, gramProjector_selfAdjoint, gramProjector_idem]

/-- Orthogonality of retained state `P ψ` and remainder `ψ - P ψ`. -/
theorem inner_gramProjector_sub_self_eq_zero (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ : H) :
    inner ℝ (gramProjector φ ginv ψ) (ψ - gramProjector φ ginv ψ) = 0 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, gramProjector_norm_sq_eq_inner,
    real_inner_comm]
  ring

/-- **Pythagorean Decomposition & Contraction (`0 ≤ P ≤ I`):** -/
theorem gramProjector_pythagorean (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (ψ : H) :
    ‖ψ‖ ^ 2 = ‖gramProjector φ ginv ψ‖ ^ 2 + ‖ψ - gramProjector φ ginv ψ‖ ^ 2 ∧
    ‖gramProjector φ ginv ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  set p := gramProjector φ ginv ψ
  set q := ψ - p
  have horth : inner ℝ p q = 0 := inner_gramProjector_sub_self_eq_zero φ ginv ψ
  have hsum : p + q = ψ := by dsimp [q]; abel
  have hpyth : ‖ψ‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [← hsum, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm p q, horth]
    ring
  refine ⟨hpyth, ?_⟩
  have hq : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
  linarith

/-- **Exact Span Projection (Valid Even When `G` Is Singular):**
    `P (Φ c) = Φ c` for every coefficient vector `c : ι → ℝ`, and in particular `P φ_h = φ_h`. -/
theorem gramProjector_fixes_channelSynthesis (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (c : ι → ℝ) :
    gramProjector φ ginv (channelSynthesis φ c) = channelSynthesis φ c := by
  unfold gramProjector
  rw [channelAnalysis_channelSynthesis, Matrix.mulVec_mulVec]
  apply sub_eq_zero.mp
  rw [← channelSynthesis_sub]
  apply (physicalGramMatrix_mulVec_eq_zero_iff φ _).mp
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ginv.mul_pinv_mul, sub_self]

theorem gramProjector_fixes_channel (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)) (h₀ : ι) :
    gramProjector φ ginv (φ h₀) = φ h₀ := by
  let e₀ : ι → ℝ := fun h => if h = h₀ then 1 else 0
  have hsingle : channelSynthesis φ e₀ = φ h₀ := by
    unfold channelSynthesis
    have hrew : ∀ h : ι, e₀ h • φ h = if h = h₀ then φ h₀ else 0 := by
      intro h
      dsimp [e₀]
      by_cases hh : h = h₀
      · subst hh; simp
      · simp [hh]
    simp_rw [hrew]
    simp
  rw [← hsingle]
  exact gramProjector_fixes_channelSynthesis φ ginv e₀

/-- Vacuum annihilation: if every channel `φ_h` is vacuum-centered (`⟨Ω, φ_h⟩ = 0`), then `P Ω = 0`. -/
theorem gramProjector_annihilates_vacuum (φ : ι → H)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ))
    {Ω : H} (hCenter : ∀ h : ι, inner ℝ Ω (φ h) = 0) :
    gramProjector φ ginv Ω = 0 := by
  unfold gramProjector
  have hana : channelAnalysis φ Ω = 0 := by
    funext k
    unfold channelAnalysis
    rw [real_inner_comm, hCenter k]
    rfl
  rw [hana, Matrix.mulVec_zero, channelSynthesis_zero]

/-- **Basis-Change & Heisenberg Re-Indexing Invariance of `P`:**
    Transforming `φ` by any invertible matrix `S` (`S * S_inv = 1`) leaves the physical
    projector `P ψ` unchanged at every state `ψ ∈ H`, independent of generalized-inverse choice. -/
theorem gramProjector_invariant_under_invertible_basis_change
    (φ : ι → H) (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ))
    (S S_inv : Matrix ι ι ℝ) (hSS : S * S_inv = 1)
    (φ' : ι → H) (hφ' : ∀ i : ι, φ' i = channelSynthesis φ (fun h => S h i))
    (ginv' : SymmetricGeneralizedInverse (physicalGramMatrix φ'))
    (ψ : H) :
    gramProjector φ' ginv' ψ = gramProjector φ ginv ψ := by
  set p := gramProjector φ ginv ψ
  set p' := gramProjector φ' ginv' ψ
  have hP_fixes_φ' : ∀ i : ι, gramProjector φ ginv (φ' i) = φ' i := by
    intro i
    rw [hφ']
    exact gramProjector_fixes_channelSynthesis φ ginv _
  have hP_fixes_p' : gramProjector φ ginv p' = p' := by
    dsimp [p', gramProjector, channelSynthesis]
    have hsum :
        ∀ (s : Finset ι) (c : ι → ℝ),
          gramProjector φ ginv (∑ i ∈ s, c i • φ' i) = ∑ i ∈ s, c i • φ' i := by
      intro s c
      refine Finset.induction_on s ?_ ?_
      · have h0 : gramProjector φ ginv 0 = 0 := by
          simpa using gramProjector_smul φ ginv 0 0
        simpa using h0
      · intro i s hi ih
        rw [Finset.sum_insert hi,
          gramProjector_add, gramProjector_smul, hP_fixes_φ' i, ih]
    exact hsum Finset.univ _
  have hφ_in_φ' : ∀ h₀ : ι, φ h₀ = channelSynthesis φ' (fun i => S_inv i h₀) := by
    intro h₀
    have hstep1 :
        channelSynthesis φ' (fun i => S_inv i h₀) =
          ∑ i : ι, ∑ h : ι, (S_inv i h₀ * S h i) • φ h := by
      unfold channelSynthesis
      apply Finset.sum_congr rfl
      intro i _
      rw [hφ']
      unfold channelSynthesis
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [mul_smul]
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        (∑ h : ι, ∑ i : ι, (S_inv i h₀ * S h i) • φ h) =
          ∑ h : ι, (if h = h₀ then φ h₀ else 0) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.sum_smul]
      have hentry : (∑ i : ι, S h i * S_inv i h₀) = (1 : Matrix ι ι ℝ) h h₀ := by
        rw [← hSS]
        rfl
      have hcomm : (∑ i : ι, S_inv i h₀ * S h i) = ∑ i : ι, S h i * S_inv i h₀ := by
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hcomm, hentry]
      by_cases hh : h = h₀
      · subst hh; simp
      · simp [Matrix.one_apply_ne hh, hh]
    rw [hstep2]
    simp
  have hP'_fixes_φ : ∀ h₀ : ι, gramProjector φ' ginv' (φ h₀) = φ h₀ := by
    intro h₀
    rw [hφ_in_φ' h₀]
    exact gramProjector_fixes_channelSynthesis φ' ginv' _
  have hP'_fixes_p : gramProjector φ' ginv' p = p := by
    dsimp [p, gramProjector, channelSynthesis]
    have hsum :
        ∀ (s : Finset ι) (c : ι → ℝ),
          gramProjector φ' ginv' (∑ h ∈ s, c h • φ h) = ∑ h ∈ s, c h • φ h := by
      intro s c
      refine Finset.induction_on s ?_ ?_
      · have h0 : gramProjector φ' ginv' 0 = 0 := by
          simpa using gramProjector_smul φ' ginv' 0 0
        simpa using h0
      · intro h s hh ih
        rw [Finset.sum_insert hh,
          gramProjector_add, gramProjector_smul, hP'_fixes_φ h, ih]
    exact hsum Finset.univ _
  have horth1 : inner ℝ (ψ - p) (p' - p) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have hp1 : inner ℝ ψ p' = inner ℝ p p' := by
      calc inner ℝ ψ p' = inner ℝ ψ (gramProjector φ ginv p') := by rw [hP_fixes_p']
        _ = inner ℝ p p' := (gramProjector_selfAdjoint φ ginv ψ p').symm
    have hp2 : inner ℝ ψ p = inner ℝ p p := by
      rw [real_inner_self_eq_norm_sq, gramProjector_norm_sq_eq_inner]
    linarith
  have horth2 : inner ℝ (ψ - p') (p' - p) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have hp1 : inner ℝ ψ p = inner ℝ p' p := by
      calc inner ℝ ψ p = inner ℝ ψ (gramProjector φ' ginv' p) := by rw [hP'_fixes_p]
        _ = inner ℝ p' p := (gramProjector_selfAdjoint φ' ginv' ψ p).symm
    have hp2 : inner ℝ ψ p' = inner ℝ p' p' := by
      rw [real_inner_self_eq_norm_sq, gramProjector_norm_sq_eq_inner]
    linarith
  have hnorm0 : ‖p' - p‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hdiff : p' - p = (ψ - p) - (ψ - p') := by abel
    calc inner ℝ (p' - p) (p' - p)
        = inner ℝ ((ψ - p) - (ψ - p')) (p' - p) := by rw [← hdiff]
      _ = inner ℝ (ψ - p) (p' - p) - inner ℝ (ψ - p') (p' - p) := inner_sub_left _ _ _
      _ = 0 := by rw [horth1, horth2, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

end GramProjector

/-! ## §3. Relative Quadratic-Form Block Gap Inequality & `HasMassGap` Bridge -/

/-- **Quadratic-Form Kato–Schur Remainder Inequality:**
    For any orthogonal split `ψ = p + q` (`⟨p, q⟩ = 0`) with retained sector bound
    `𝔞 ≥ Δ_str ‖p‖²`, remainder bound `𝔡 ≥ M_rem ‖q‖²`, and form-relative cross-coupling
    `|𝔟| ≤ η √(𝔞 𝔡)` (`0 ≤ η < 1`), the full quadratic energy `𝔥 = 𝔞 + 𝔡 + 2 𝔟` obeys
    `(1 - η) min(Δ_str, M_rem) ‖p + q‖² ≤ 𝔥` with strictly positive gap. -/
theorem quadratic_form_gap_of_relative_coupling
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (horth : inner ℝ p q = 0)
    {𝔞 𝔡 𝔟 Δ_str M_rem η : ℝ}
    (hΔ : 0 < Δ_str) (hM : 0 < M_rem)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ha : Δ_str * ‖p‖ ^ 2 ≤ 𝔞)
    (hd : M_rem * ‖q‖ ^ 2 ≤ 𝔡)
    (hb : |𝔟| ≤ η * Real.sqrt (𝔞 * 𝔡)) :
    0 < (1 - η) * min Δ_str M_rem ∧
      ((1 - η) * min Δ_str M_rem) * ‖p + q‖ ^ 2 ≤ 𝔞 + 𝔡 + 2 * 𝔟 := by
  have ha_nonneg : 0 ≤ 𝔞 := le_trans (mul_nonneg (le_of_lt hΔ) (sq_nonneg _)) ha
  have hd_nonneg : 0 ≤ 𝔡 := le_trans (mul_nonneg (le_of_lt hM) (sq_nonneg _)) hd
  have hsqrt_am_gm : 2 * Real.sqrt (𝔞 * 𝔡) ≤ 𝔞 + 𝔡 := by
    rw [Real.sqrt_mul ha_nonneg]
    have hsq : 0 ≤ (Real.sqrt 𝔞 - Real.sqrt 𝔡) ^ 2 := sq_nonneg _
    have hsq_a : Real.sqrt 𝔞 ^ 2 = 𝔞 := Real.sq_sqrt ha_nonneg
    have hsq_d : Real.sqrt 𝔡 ^ 2 = 𝔡 := Real.sq_sqrt hd_nonneg
    nlinarith
  have hb_lower : -(η * Real.sqrt (𝔞 * 𝔡)) ≤ 𝔟 := neg_le_of_abs_le hb
  have hcross : (1 - η) * (𝔞 + 𝔡) ≤ 𝔞 + 𝔡 + 2 * 𝔟 := by
    have hmul : 2 * (η * Real.sqrt (𝔞 * 𝔡)) ≤ η * (𝔞 + 𝔡) := by
      calc 2 * (η * Real.sqrt (𝔞 * 𝔡))
          = η * (2 * Real.sqrt (𝔞 * 𝔡)) := by ring
        _ ≤ η * (𝔞 + 𝔡) := mul_le_mul_of_nonneg_left hsqrt_am_gm hη0
    linarith
  have hpyth : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm p q, horth]
    ring
  have hmin_p : min Δ_str M_rem * ‖p‖ ^ 2 ≤ Δ_str * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hmin_q : min Δ_str M_rem * ‖q‖ ^ 2 ≤ M_rem * ‖q‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hsum_floor : min Δ_str M_rem * ‖p + q‖ ^ 2 ≤ 𝔞 + 𝔡 := by
    rw [hpyth, mul_add]
    linarith
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hgap_pos : 0 < (1 - η) * min Δ_str M_rem :=
    mul_pos h1η (lt_min hΔ hM)
  refine ⟨hgap_pos, ?_⟩
  calc ((1 - η) * min Δ_str M_rem) * ‖p + q‖ ^ 2
      = (1 - η) * (min Δ_str M_rem * ‖p + q‖ ^ 2) := by ring
    _ ≤ (1 - η) * (𝔞 + 𝔡) := mul_le_mul_of_nonneg_left hsum_floor (le_of_lt h1η)
    _ ≤ 𝔞 + 𝔡 + 2 * 𝔟 := hcross

/-- **Scalar Off-Diagonal Corollary (`V² < Δ_str M_rem`):**
    A Hilbert-norm off-diagonal bound `|𝔟| ≤ V ‖p‖ ‖q‖` with `0 ≤ V < √(Δ_str M_rem)`
    implies the form-relative bound with `η = V / √(Δ_str M_rem) < 1`. -/
theorem relative_coupling_of_scalar_offdiag
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H)
    {𝔞 𝔡 𝔟 Δ_str M_rem V : ℝ}
    (hΔ : 0 < Δ_str) (hM : 0 < M_rem)
    (hV0 : 0 ≤ V) (hV_lt : V < Real.sqrt (Δ_str * M_rem))
    (ha : Δ_str * ‖p‖ ^ 2 ≤ 𝔞)
    (hd : M_rem * ‖q‖ ^ 2 ≤ 𝔡)
    (hb : |𝔟| ≤ V * ‖p‖ * ‖q‖) :
    0 ≤ V / Real.sqrt (Δ_str * M_rem) ∧
      V / Real.sqrt (Δ_str * M_rem) < 1 ∧
      |𝔟| ≤ (V / Real.sqrt (Δ_str * M_rem)) * Real.sqrt (𝔞 * 𝔡) := by
  have hprod_pos : 0 < Δ_str * M_rem := mul_pos hΔ hM
  have hsqrt_pos : 0 < Real.sqrt (Δ_str * M_rem) := Real.sqrt_pos.mpr hprod_pos
  have hη0 : 0 ≤ V / Real.sqrt (Δ_str * M_rem) := div_nonneg hV0 (le_of_lt hsqrt_pos)
  have hη1 : V / Real.sqrt (Δ_str * M_rem) < 1 := (div_lt_one hsqrt_pos).mpr hV_lt
  have hprod_le : (Δ_str * M_rem) * (‖p‖ * ‖q‖) ^ 2 ≤ 𝔞 * 𝔡 := by
    have h1 : 0 ≤ Δ_str * ‖p‖ ^ 2 := mul_nonneg (le_of_lt hΔ) (sq_nonneg _)
    have h2 : 0 ≤ 𝔡 := le_trans (mul_nonneg (le_of_lt hM) (sq_nonneg _)) hd
    calc (Δ_str * M_rem) * (‖p‖ * ‖q‖) ^ 2
        = (Δ_str * ‖p‖ ^ 2) * (M_rem * ‖q‖ ^ 2) := by ring
      _ ≤ 𝔞 * 𝔡 := mul_le_mul ha hd (mul_nonneg (le_of_lt hM) (sq_nonneg _))
          (le_trans h1 ha)
  have hsqrt_le : Real.sqrt (Δ_str * M_rem) * (‖p‖ * ‖q‖) ≤ Real.sqrt (𝔞 * 𝔡) := by
    have hrew : Real.sqrt ((Δ_str * M_rem) * (‖p‖ * ‖q‖) ^ 2) =
        Real.sqrt (Δ_str * M_rem) * (‖p‖ * ‖q‖) := by
      rw [Real.sqrt_mul (le_of_lt hprod_pos),
        Real.sqrt_sq (mul_nonneg (norm_nonneg p) (norm_nonneg q))]
    rw [← hrew]
    exact Real.sqrt_le_sqrt hprod_le
  refine ⟨hη0, hη1, ?_⟩
  calc |𝔟|
      ≤ V * ‖p‖ * ‖q‖ := hb
    _ = (V / Real.sqrt (Δ_str * M_rem)) * (Real.sqrt (Δ_str * M_rem) * (‖p‖ * ‖q‖)) := by
        field_simp [ne_of_gt hsqrt_pos]
    _ ≤ (V / Real.sqrt (Δ_str * M_rem)) * Real.sqrt (𝔞 * 𝔡) :=
        mul_le_mul_of_nonneg_left hsqrt_le hη0

/-- Bundled Gram-projected quadratic-form split data on a physical QFT Hilbert space. -/
structure GramProjectedFormSplitData
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  φ : ι → qft.hilbertSpace
  ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)
  𝔞 : qft.hilbertSpace → ℝ
  𝔡 : qft.hilbertSpace → ℝ
  𝔟 : qft.hilbertSpace → qft.hilbertSpace → ℝ
  Δ_str : ℝ
  M_rem : ℝ
  η : ℝ
  Δ_str_pos : 0 < Δ_str
  M_rem_pos : 0 < M_rem
  η_nonneg : 0 ≤ η
  η_lt_one : η < 1
  energy_decomp : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      let q := ψ - p
      inner ℝ (qft.wightman.hamiltonian ψ) ψ = 𝔞 p + 𝔡 q + 2 * 𝔟 p q
  retained_floor : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      Δ_str * ‖p‖ ^ 2 ≤ 𝔞 p
  remainder_floor : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      let q := ψ - p
      M_rem * ‖q‖ ^ 2 ≤ 𝔡 q
  relative_coupling : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      let q := ψ - p
      |𝔟 p q| ≤ η * Real.sqrt (𝔞 p * 𝔡 q)

/-- **Conditional Form-Gap Theorem (`GramProjectedFormSplitData → HasMassGap`):**
    Any 729-channel (or `ι`-channel) Gram-projected quadratic-form split with
    `Δ_str > 0`, `M_rem > 0`, and `0 ≤ η < 1` establishes `HasMassGap G qft` at
    `Δ = (1 - η) min(Δ_str, M_rem) > 0`. -/
theorem GramProjectedFormSplitData.to_hasMassGap
    {G : Type} [CompactGaugeGroup G]
    {qft : QuantumYangMillsTheory G}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : GramProjectedFormSplitData G qft ι) :
    HasMassGap G qft ((1 - D.η) * min D.Δ_str D.M_rem) := by
  refine ⟨mul_pos (sub_pos.mpr D.η_lt_one) (lt_min D.Δ_str_pos D.M_rem_pos), ?_⟩
  intro ψ hψ
  let p := gramProjector D.φ D.ginv ψ
  let q := ψ - p
  have horth : inner ℝ p q = 0 := inner_gramProjector_sub_self_eq_zero D.φ D.ginv ψ
  have hsum : p + q = ψ := by dsimp [q]; abel
  have hmain := (quadratic_form_gap_of_relative_coupling p q horth
    D.Δ_str_pos D.M_rem_pos D.η_nonneg D.η_lt_one
    (D.retained_floor ψ hψ) (D.remainder_floor ψ hψ) (D.relative_coupling ψ hψ)).2
  rw [hsum] at hmain
  rw [D.energy_decomp ψ hψ, real_inner_self_eq_norm_sq]
  exact hmain

/-- Transport the certified Gram-projected quadratic-form gap to any target gap
    `Δ₀ > 0` dominated by `(1 - η) min(Δ_str, M_rem)` (such as `inherited_gap`). -/
theorem GramProjectedFormSplitData.to_hasMassGap_of_le
    {G : Type} [CompactGaugeGroup G]
    {qft : QuantumYangMillsTheory G}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : GramProjectedFormSplitData G qft ι)
    {Δ₀ : ℝ} (hΔ₀_pos : 0 < Δ₀)
    (hΔ₀_le : Δ₀ ≤ (1 - D.η) * min D.Δ_str D.M_rem) :
    HasMassGap G qft Δ₀ := by
  refine ⟨hΔ₀_pos, ?_⟩
  intro ψ hψ
  have hbase := (D.to_hasMassGap).2 ψ hψ
  have hnorm : 0 ≤ inner ℝ ψ ψ := real_inner_self_nonneg
  exact le_trans (mul_le_mul_of_nonneg_right hΔ₀_le hnorm) hbase

/-! ## §4. Electric-Energy Comparison Remainder Floor & Vacuum-Depletion Certificate

Formalizes the infinite-dimensional operator-comparison route for certifying a concrete
remainder threshold `M_*` on `Ω^⊥ ∩ ker P` without assuming finite-volume gap inheritance:
1. Write `H = H_E + H_B` in a convention with `H_B ≥ 0`, let `S_Λ` be an orthogonal
   spectral projector of `H_E` onto electric energies below `Λ` (`‖x‖² = ‖S_Λ x‖² + ‖x - S_Λ x‖²`
   and `Λ ‖x - S_Λ x‖² ≤ 𝔥_E(x)`), and let `E₀ ≤ E₀_upper` be a certified variational
   upper bound on the interacting ground-state energy `E₀`.
2. If `‖S_Λ q‖ ≤ ε ‖q‖` for remainder states `q = ψ - P ψ`, then
   `(Λ (1 - ε²) - E₀_upper) ‖q‖² ≤ 𝔥(q)`.
3. Non-circular Eckhart / Courant–Fischer vacuum-depletion bound: when `H ≥ Λ_min` on
   `vac₀^⊥` and `E_bar := ⟨vac₀, H vac₀⟩ < Λ_min`, the vacuum depletion satisfies
   `1 - ⟨Ω, vac₀⟩² ≤ ‖(H - E_bar) vac₀‖² / (Λ_min - E_bar)²`, bounding `‖S_Λ q‖` on
   `Ω^⊥ ∩ ker P` whenever all non-vacuum states in `ran S_Λ` lie in the retained bank. -/

/-- **Electric-Energy Comparison Remainder Floor:**
    For `H = H_E + H_B` with `H_B ≥ 0`, electric projector `S_Λ` (`Λ ‖q - S_Λ q‖² ≤ 𝔥_E q`),
    certified ground-state upper bound `E₀ ≤ E₀_upper`, and low-electric overlap bound
    `‖S_Λ q‖ ≤ ε ‖q‖` (`0 ≤ ε`), every remainder state `q` satisfies
    `(Λ * (1 - ε ^ 2) - E₀_upper) * ‖q‖ ^ 2 ≤ 𝔥 q`. -/
theorem electric_comparison_remainder_floor
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S_Λ : H → H)
    (𝔥 𝔥_E 𝔥_B : H → ℝ)
    (q : H)
    {Λ ε E₀ E₀_upper : ℝ}
    (hΛ : 0 ≤ Λ)
    (hε : 0 ≤ ε)
    (h_pyth : ‖q‖ ^ 2 = ‖S_Λ q‖ ^ 2 + ‖q - S_Λ q‖ ^ 2)
    (hE_high : Λ * ‖q - S_Λ q‖ ^ 2 ≤ 𝔥_E q)
    (hB_nonneg : 0 ≤ 𝔥_B q)
    (hE0_le : E₀ ≤ E₀_upper)
    (h_decomp : 𝔥_E q + 𝔥_B q - E₀ * ‖q‖ ^ 2 ≤ 𝔥 q)
    (h_overlap : ‖S_Λ q‖ ≤ ε * ‖q‖) :
    (Λ * (1 - ε ^ 2) - E₀_upper) * ‖q‖ ^ 2 ≤ 𝔥 q := by
  have hS_sq : ‖S_Λ q‖ ^ 2 ≤ ε ^ 2 * ‖q‖ ^ 2 := by
    have hmul : ‖S_Λ q‖ * ‖S_Λ q‖ ≤ (ε * ‖q‖) * (ε * ‖q‖) :=
      mul_le_mul h_overlap h_overlap (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))
    nlinarith
  have h_rem_sq : (1 - ε ^ 2) * ‖q‖ ^ 2 ≤ ‖q - S_Λ q‖ ^ 2 := by
    nlinarith [h_pyth, hS_sq]
  have hE_lb : Λ * ((1 - ε ^ 2) * ‖q‖ ^ 2) ≤ 𝔥_E q :=
    le_trans (mul_le_mul_of_nonneg_left h_rem_sq hΛ) hE_high
  have hE0_term : -E₀_upper * ‖q‖ ^ 2 ≤ -E₀ * ‖q‖ ^ 2 := by
    nlinarith [hE0_le, sq_nonneg ‖q‖]
  nlinarith [hE_lb, hB_nonneg, hE0_term, h_decomp]

/-- Certifies a preregistered numerical remainder threshold `M_*` whenever
    `M_* ≤ Λ * (1 - ε ^ 2) - E₀_upper`. -/
theorem electric_comparison_certifies_threshold
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S_Λ : H → H)
    (𝔥 𝔥_E 𝔥_B : H → ℝ)
    (q : H)
    {Λ ε E₀ E₀_upper M_star : ℝ}
    (hΛ : 0 ≤ Λ)
    (hε : 0 ≤ ε)
    (h_pyth : ‖q‖ ^ 2 = ‖S_Λ q‖ ^ 2 + ‖q - S_Λ q‖ ^ 2)
    (hE_high : Λ * ‖q - S_Λ q‖ ^ 2 ≤ 𝔥_E q)
    (hB_nonneg : 0 ≤ 𝔥_B q)
    (hE0_le : E₀ ≤ E₀_upper)
    (h_decomp : 𝔥_E q + 𝔥_B q - E₀ * ‖q‖ ^ 2 ≤ 𝔥 q)
    (h_overlap : ‖S_Λ q‖ ≤ ε * ‖q‖)
    (hM_star : M_star ≤ Λ * (1 - ε ^ 2) - E₀_upper) :
    M_star * ‖q‖ ^ 2 ≤ 𝔥 q := by
  have hfloor := electric_comparison_remainder_floor S_Λ 𝔥 𝔥_E 𝔥_B q
    hΛ hε h_pyth hE_high hB_nonneg hE0_le h_decomp h_overlap
  exact le_trans (mul_le_mul_of_nonneg_right hM_star (sq_nonneg ‖q‖)) hfloor

/-- **Cauchy–Schwarz Bare-Vacuum Leakage on `Ω^⊥`:**
    If `vac₀ = c₀ • Ω + u_perp` with `inner ℝ Ω u_perp = 0`, then for every state `q`
    orthogonal to the interacting vacuum (`inner ℝ Ω q = 0`),
    `‖inner ℝ vac₀ q • vac₀‖ ≤ ‖u_perp‖ * ‖q‖` when `‖vac₀‖ = 1`. -/
theorem bare_vacuum_projection_norm_le_of_orth
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω vac₀ u_perp q : H} {c₀ : ℝ}
    (hvac_norm : ‖vac₀‖ = 1)
    (hdecomp : vac₀ = c₀ • Ω + u_perp)
    (hq_orth : inner ℝ Ω q = 0) :
    ‖inner ℝ vac₀ q • vac₀‖ ≤ ‖u_perp‖ * ‖q‖ := by
  have h_inner : inner ℝ vac₀ q = inner ℝ u_perp q := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, hq_orth]
    ring
  rw [norm_smul, hvac_norm, mul_one, Real.norm_eq_abs, h_inner]
  exact abs_real_inner_le_norm u_perp q

/-- **Non-Circular Eckhart / Courant–Fischer Vacuum-Depletion Bound:**
    Suppose `vac₀ = c₀ • Ω + u_perp` with `‖vac₀‖ = 1`, `‖Ω‖ = 1`, `inner ℝ Ω u_perp = 0`,
    and the residual `r := (H - E_bar) vac₀` splits orthogonally as
    `r = (E₀ - E_bar) • (c₀ • Ω) + y_perp` with `inner ℝ Ω y_perp = 0` and spectral floor
    `(Λ_min - E_bar) * ‖u_perp‖ ≤ ‖y_perp‖` (`E_bar < Λ_min`).
    Then `‖u_perp‖ ^ 2 = 1 - c₀ ^ 2` and `‖u_perp‖ ≤ ‖r‖ / (Λ_min - E_bar)`. -/
theorem vacuum_depletion_norm_le_of_spectral_floor
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω vac₀ u_perp r y_perp : H} {c₀ E₀ E_bar Λ_min : ℝ}
    (hvac_norm : ‖vac₀‖ = 1)
    (hΩ_norm : ‖Ω‖ = 1)
    (hdecomp : vac₀ = c₀ • Ω + u_perp)
    (hu_orth : inner ℝ Ω u_perp = 0)
    (hr_decomp : r = ((E₀ - E_bar) * c₀) • Ω + y_perp)
    (hy_orth : inner ℝ Ω y_perp = 0)
    (hgap : E_bar < Λ_min)
    (hy_floor : (Λ_min - E_bar) * ‖u_perp‖ ≤ ‖y_perp‖) :
    ‖u_perp‖ ^ 2 = 1 - c₀ ^ 2 ∧ ‖u_perp‖ ≤ ‖r‖ / (Λ_min - E_bar) := by
  have h_unit : c₀ ^ 2 + ‖u_perp‖ ^ 2 = 1 := by
    have h1 : ‖c₀ • Ω + u_perp‖ ^ 2 = 1 := by rw [← hdecomp, hvac_norm]; norm_num
    have horth_c : inner ℝ (c₀ • Ω) u_perp = 0 := by
      rw [real_inner_smul_left, hu_orth, mul_zero]
    rw [norm_add_sq_real, horth_c, norm_smul, Real.norm_eq_abs, hΩ_norm] at h1
    nlinarith [sq_abs c₀]
  have hy_le_r : ‖y_perp‖ ≤ ‖r‖ := by
    have horth_r : inner ℝ (((E₀ - E_bar) * c₀) • Ω) y_perp = 0 := by
      rw [real_inner_smul_left, hy_orth, mul_zero]
    have hr_sq : ‖y_perp‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      rw [hr_decomp, norm_add_sq_real, horth_r]
      nlinarith [sq_nonneg ‖((E₀ - E_bar) * c₀) • Ω‖]
    nlinarith [norm_nonneg y_perp, norm_nonneg r, hr_sq]
  have hpos : 0 < Λ_min - E_bar := sub_pos.mpr hgap
  refine ⟨by linarith, (le_div_iff₀ hpos).mpr ?_⟩
  linarith [hy_floor, hy_le_r]

/-- Explicit data package constructing `GramProjectedFormSplitData` via the
    electric-energy operator comparison `H = H_E + H_B` (`H_B ≥ 0`), keeping the
    analytic bridge vs. physical operator hypotheses completely transparent for `#print axioms`. -/
structure ElectricComparisonFormSplitData
    (G : Type) [CompactGaugeGroup G]
    (qft : QuantumYangMillsTheory G)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  φ : ι → qft.hilbertSpace
  ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ)
  S_Λ : qft.hilbertSpace → qft.hilbertSpace
  𝔞 : qft.hilbertSpace → ℝ
  𝔡 : qft.hilbertSpace → ℝ
  𝔥_E : qft.hilbertSpace → ℝ
  𝔥_B : qft.hilbertSpace → ℝ
  𝔟 : qft.hilbertSpace → qft.hilbertSpace → ℝ
  Δ_str : ℝ
  Λ : ℝ
  ε : ℝ
  E₀ : ℝ
  E₀_upper : ℝ
  η : ℝ
  Δ_str_pos : 0 < Δ_str
  Λ_nonneg : 0 ≤ Λ
  ε_nonneg : 0 ≤ ε
  threshold_pos : 0 < Λ * (1 - ε ^ 2) - E₀_upper
  η_nonneg : 0 ≤ η
  η_lt_one : η < 1
  E₀_le_upper : E₀ ≤ E₀_upper
  energy_decomp : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      let q := ψ - p
      inner ℝ (qft.wightman.hamiltonian ψ) ψ = 𝔞 p + 𝔡 q + 2 * 𝔟 p q
  retained_floor : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      Δ_str * ‖p‖ ^ 2 ≤ 𝔞 p
  rem_pythagorean : ∀ q : qft.hilbertSpace, ‖q‖ ^ 2 = ‖S_Λ q‖ ^ 2 + ‖q - S_Λ q‖ ^ 2
  electric_high : ∀ q : qft.hilbertSpace, Λ * ‖q - S_Λ q‖ ^ 2 ≤ 𝔥_E q
  magnetic_nonneg : ∀ q : qft.hilbertSpace, 0 ≤ 𝔥_B q
  rem_hamiltonian_lb : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let q := ψ - gramProjector φ ginv ψ
      𝔥_E q + 𝔥_B q - E₀ * ‖q‖ ^ 2 ≤ 𝔡 q
  low_electric_defect : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let q := ψ - gramProjector φ ginv ψ
      ‖S_Λ q‖ ≤ ε * ‖q‖
  relative_coupling : ∀ ψ : qft.hilbertSpace,
    inner ℝ ψ qft.wightman.vacuum = 0 →
      let p := gramProjector φ ginv ψ
      let q := ψ - p
      |𝔟 p q| ≤ η * Real.sqrt (𝔞 p * 𝔡 q)

/-- Construct `GramProjectedFormSplitData` with certified remainder floor
    `M_rem = Λ * (1 - ε ^ 2) - E₀_upper > 0` from electric-energy comparison data. -/
def ElectricComparisonFormSplitData.toGramProjectedFormSplitData
    {G : Type} [CompactGaugeGroup G]
    {qft : QuantumYangMillsTheory G}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : ElectricComparisonFormSplitData G qft ι) :
    GramProjectedFormSplitData G qft ι where
  φ := E.φ
  ginv := E.ginv
  𝔞 := E.𝔞
  𝔡 := E.𝔡
  𝔟 := E.𝔟
  Δ_str := E.Δ_str
  M_rem := E.Λ * (1 - E.ε ^ 2) - E.E₀_upper
  η := E.η
  Δ_str_pos := E.Δ_str_pos
  M_rem_pos := E.threshold_pos
  η_nonneg := E.η_nonneg
  η_lt_one := E.η_lt_one
  energy_decomp := E.energy_decomp
  retained_floor := E.retained_floor
  remainder_floor := by
    intro ψ hψ
    let q := ψ - gramProjector E.φ E.ginv ψ
    exact electric_comparison_remainder_floor E.S_Λ E.𝔡 E.𝔥_E E.𝔥_B q
      E.Λ_nonneg E.ε_nonneg (E.rem_pythagorean q) (E.electric_high q)
      (E.magnetic_nonneg q) E.E₀_le_upper (E.rem_hamiltonian_lb ψ hψ)
      (E.low_electric_defect ψ hψ)
  relative_coupling := E.relative_coupling

/-- **Combined Electric-Comparison Form-Gap Theorem (`ElectricComparisonFormSplitData → HasMassGap`):**
    Yields `HasMassGap G qft ((1 - η) * min Δ_str (Λ * (1 - ε ^ 2) - E₀_upper))`. -/
theorem ElectricComparisonFormSplitData.to_hasMassGap
    {G : Type} [CompactGaugeGroup G]
    {qft : QuantumYangMillsTheory G}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : ElectricComparisonFormSplitData G qft ι) :
    HasMassGap G qft ((1 - E.η) * min E.Δ_str (E.Λ * (1 - E.ε ^ 2) - E.E₀_upper)) :=
  E.toGramProjectedFormSplitData.to_hasMassGap

/-! ## §5. Character vs. Osterwalder–Schrader Plaquette Projectors & Rational `3³` Certificates

Resolves the exact distinction between:
1. **Analytic Character Projector (`P_char`):** Retains the vacuum-centered Peter–Weyl electric
   plaquette state `ϕ_char = f_plaq - ⟨Ω, f_plaq⟩ Ω` where `f_plaq = W_plaq vac₀`. Every
   `q ∈ Ω^⊥ ∩ ker P_char` satisfies `⟨f_plaq, q⟩ = 0` identically, so on the rank-2
   low-electric space `span{vac₀, f_plaq}`, `‖S₂ q‖² ≤ ‖u_perp‖² ‖q‖²`.
2. **Projector Mismatch Route (`‖Q f_plaq‖ ≤ δ`):** For any projector `P` on `Ω^⊥` whose
   remainder admits `|⟨f_plaq, q⟩| ≤ δ ‖q‖`, `‖S₂ q‖² ≤ (‖u_perp‖² + δ²) ‖q‖²`.
3. **Multiplicative Osterwalder–Schrader Projector (`P_OS`):** Retains the physical OS state
   `ϕ_OS = W_plaq Ω - ⟨Ω, W_plaq Ω⟩ Ω`. Applying `W_plaq` to `vac₀ = c₀ • Ω + u_perp` leaves
   exact dressing residual `⟨W_plaq vac₀, q⟩ = ⟨W_plaq u_perp, q⟩`, proving
   `‖S₂ q‖² ≤ (1 + M_W²) ‖u_perp‖² ‖q‖²` where `‖W_plaq x‖ ≤ M_W ‖x‖` (`M_W² = (27√2)² = 1458`
   on `3³`).
4. **Purely Rational `3³` Strong-Coupling Certificates (`E₀ ≤ 243 / g²`):** Eliminates all
   floating-point Ritz eigenvalues by using the bare electric vacuum expectation `243 / g²`. -/

/-- **Character-Projector Rank-2 Defect Bound (`P_char`):**
    When `ϕ_char = f_plaq - inner ℝ Ω f_plaq • Ω` is retained, every `q` with
    `inner ℝ Ω q = 0` and `inner ℝ ϕ_char q = 0` satisfies `inner ℝ f_plaq q = 0`, so
    `‖S₂ q‖ ^ 2 ≤ ‖u_perp‖ ^ 2 * ‖q‖ ^ 2`. -/
theorem character_plaquette_projector_rank2_defect_sq_le
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S₂ : H → H) {Ω vac₀ u_perp f_plaq ϕ_char q : H} {c₀ : ℝ}
    (hdecomp : vac₀ = c₀ • Ω + u_perp)
    (hϕ_char : ϕ_char = f_plaq - inner ℝ Ω f_plaq • Ω)
    (hq_Ω : inner ℝ Ω q = 0)
    (hq_char : inner ℝ ϕ_char q = 0)
    (hS2_sq : ‖S₂ q‖ ^ 2 = (inner ℝ vac₀ q) ^ 2 + (inner ℝ f_plaq q) ^ 2) :
    ‖S₂ q‖ ^ 2 ≤ ‖u_perp‖ ^ 2 * ‖q‖ ^ 2 := by
  have hf_orth : inner ℝ f_plaq q = 0 := by
    have hf_eq : f_plaq = ϕ_char + inner ℝ Ω f_plaq • Ω := by rw [hϕ_char]; abel
    rw [hf_eq, inner_add_left, real_inner_smul_left, hq_char, hq_Ω]
    ring
  have h1_eq : inner ℝ vac₀ q = inner ℝ u_perp q := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, hq_Ω]
    ring
  have hb1 : |inner ℝ u_perp q| ≤ ‖u_perp‖ * ‖q‖ := abs_real_inner_le_norm u_perp q
  have hb1_sq : (inner ℝ u_perp q) ^ 2 ≤ ‖u_perp‖ ^ 2 * ‖q‖ ^ 2 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (inner ℝ u_perp q)) hb1
    nlinarith [sq_abs (inner ℝ u_perp q)]
  rw [hS2_sq, h1_eq, hf_orth]
  nlinarith

/-- **General Projector Mismatch Route (`‖S₂ q‖² ≤ (‖u_perp‖² + δ²) ‖q‖²`):**
    Quantifies how much mismatch `|inner ℝ f_plaq q| ≤ δ * ‖q‖` between an arbitrary
    projector `P` and `f_plaq` the rank-2 electric comparison tolerates. -/
theorem general_projector_rank2_defect_sq_le
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S₂ : H → H) {Ω vac₀ u_perp f_plaq q : H} {c₀ δ : ℝ}
    (hδ : 0 ≤ δ)
    (hdecomp : vac₀ = c₀ • Ω + u_perp)
    (hq_Ω : inner ℝ Ω q = 0)
    (hq_def : |inner ℝ f_plaq q| ≤ δ * ‖q‖)
    (hS2_sq : ‖S₂ q‖ ^ 2 = (inner ℝ vac₀ q) ^ 2 + (inner ℝ f_plaq q) ^ 2) :
    ‖S₂ q‖ ^ 2 ≤ (‖u_perp‖ ^ 2 + δ ^ 2) * ‖q‖ ^ 2 := by
  have h1_eq : inner ℝ vac₀ q = inner ℝ u_perp q := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, hq_Ω]
    ring
  have hb1 : |inner ℝ u_perp q| ≤ ‖u_perp‖ * ‖q‖ := abs_real_inner_le_norm u_perp q
  have hb1_sq : (inner ℝ u_perp q) ^ 2 ≤ ‖u_perp‖ ^ 2 * ‖q‖ ^ 2 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (inner ℝ u_perp q)) hb1
    nlinarith [sq_abs (inner ℝ u_perp q)]
  have hb2_sq : (inner ℝ f_plaq q) ^ 2 ≤ δ ^ 2 * ‖q‖ ^ 2 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (inner ℝ f_plaq q)) hq_def
    nlinarith [sq_abs (inner ℝ f_plaq q), mul_nonneg hδ (norm_nonneg q)]
  rw [hS2_sq, h1_eq]
  nlinarith

/-- **Multiplicative Osterwalder–Schrader Projector Rank-2 Defect Bound (`P_OS`):**
    When `ϕ_OS = W Ω - inner ℝ Ω (W Ω) • Ω` is retained for a bounded linear loop operator
    `W : H →ₗ[ℝ] H` (`∀ x, ‖W x‖ ≤ M_W * ‖x‖`), writing `vac₀ = c₀ • Ω + u_perp` yields
    `inner ℝ (W vac₀) q = inner ℝ (W u_perp) q` on `Ω^⊥ ∩ ker P_OS`, certifying
    `‖S₂ q‖ ^ 2 ≤ (1 + M_W ^ 2) * ‖u_perp‖ ^ 2 * ‖q‖ ^ 2`. -/
theorem os_plaquette_projector_rank2_defect_sq_le
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S₂ : H → H) (W : H →ₗ[ℝ] H)
    {Ω vac₀ u_perp ϕ_OS q : H} {c₀ M_W : ℝ}
    (hMW : 0 ≤ M_W)
    (hW_bound : ∀ x : H, ‖W x‖ ≤ M_W * ‖x‖)
    (hdecomp : vac₀ = c₀ • Ω + u_perp)
    (hϕ_OS : ϕ_OS = W Ω - inner ℝ Ω (W Ω) • Ω)
    (hq_Ω : inner ℝ Ω q = 0)
    (hq_OS : inner ℝ ϕ_OS q = 0)
    (hS2_sq : ‖S₂ q‖ ^ 2 = (inner ℝ vac₀ q) ^ 2 + (inner ℝ (W vac₀) q) ^ 2) :
    ‖S₂ q‖ ^ 2 ≤ (1 + M_W ^ 2) * ‖u_perp‖ ^ 2 * ‖q‖ ^ 2 := by
  have hWΩ_orth : inner ℝ (W Ω) q = 0 := by
    have hW_eq : W Ω = ϕ_OS + inner ℝ Ω (W Ω) • Ω := by rw [hϕ_OS]; abel
    rw [hW_eq, inner_add_left, real_inner_smul_left, hq_OS, hq_Ω]
    ring
  have h1_eq : inner ℝ vac₀ q = inner ℝ u_perp q := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, hq_Ω]
    ring
  have hW_eq : inner ℝ (W vac₀) q = inner ℝ (W u_perp) q := by
    rw [hdecomp, map_add, map_smul, inner_add_left, real_inner_smul_left, hWΩ_orth]
    ring
  have hb1 : |inner ℝ u_perp q| ≤ ‖u_perp‖ * ‖q‖ := abs_real_inner_le_norm u_perp q
  have hb1_sq : (inner ℝ u_perp q) ^ 2 ≤ ‖u_perp‖ ^ 2 * ‖q‖ ^ 2 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (inner ℝ u_perp q)) hb1
    nlinarith [sq_abs (inner ℝ u_perp q)]
  have hb2 : |inner ℝ (W u_perp) q| ≤ (M_W * ‖u_perp‖) * ‖q‖ := by
    calc |inner ℝ (W u_perp) q|
        ≤ ‖W u_perp‖ * ‖q‖ := abs_real_inner_le_norm (W u_perp) q
      _ ≤ (M_W * ‖u_perp‖) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (hW_bound u_perp) (norm_nonneg q)
  have hb2_sq : (inner ℝ (W u_perp) q) ^ 2 ≤ M_W ^ 2 * ‖u_perp‖ ^ 2 * ‖q‖ ^ 2 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (inner ℝ (W u_perp) q)) hb2
    nlinarith [sq_abs (inner ℝ (W u_perp) q), mul_nonneg hMW (norm_nonneg u_perp), norm_nonneg q]
  rw [hS2_sq, h1_eq, hW_eq]
  nlinarith

/-- **Purely Rational `3³` Strong-Coupling Remainder Bounds (`E₀_upper = 243 / g²`):**
    Machine-checked rational inequalities for `N_p = 81, a = 1` without floating-point Ritz values:
    1. `P_char` at `g² = 10`: `40 * (1 - (81/200) / (80/3 - 243/10)²) - 243/10 = 645637 / 50410 > 12`.
    2. `P_char` at `g² = 15`: `60 * (1 - (81/450) / (40 - 243/15)²) - 243/15 > 42 > 40`.
    3. `P_OS` (`1 + M_W² = 1459`) at `g² = 15`: `60 * (1 - 1459 * (81/450) / (40 - 243/15)²) - 243/15 > 15`.
    4. `P_OS` (`1 + M_W² = 1459`) at `g² = 25`: `100 * (1 - 1459 * (81/1250) / (200/3 - 243/25)²) - 243/25 > 85 > 200/3`. -/
theorem su3_3x3x3_strong_coupling_rational_thresholds :
    (12 : ℝ) < 40 * (1 - (81 / 200 : ℝ) / (80 / 3 - 243 / 10) ^ 2) - 243 / 10 ∧
    (42 : ℝ) < 60 * (1 - (81 / 450 : ℝ) / (40 - 243 / 15) ^ 2) - 243 / 15 ∧
    (15 : ℝ) < 60 * (1 - 1459 * ((81 / 450 : ℝ) / (40 - 243 / 15) ^ 2)) - 243 / 15 ∧
    (85 : ℝ) < 100 * (1 - 1459 * ((81 / 1250 : ℝ) / (200 / 3 - 243 / 25) ^ 2)) - 243 / 25 ∧
    (200 / 3 : ℝ) < 85 := by
  norm_num

/-! ## §6. Conditional Hardware-Twin Bounds & Simultaneous Whitened Matrix Enclosure -/

/-- **Conditional Rational `3σ` Floor from `FakeFez` Simulator Inputs:**
    Machine-checked rational arithmetic on the simulator-derived marginal `3σ` inputs
    `Δ_str = 2.24759`, `M_rem = 3.9799`, `η = 0.22406` (`FakeFez` 156q Heron r2 snapshot,
    `g² = 1.2`), certifying `(1 - η) min(Δ_str, M_rem) > 1.74399`.
    Note: This certifies exact arithmetic conditional on those input bounds; simultaneous
    Gram-positivity and operator-norm whitening propagation are proved below in
    `simultaneous_whitened_rayleigh_enclosure`. -/
theorem fakefez_3sigma_rational_form_floor :
    (174399 / 100000 : ℝ) <
      (1 - 22406 / 100000) * min (224759 / 100000) (39799 / 10000) := by
  norm_num

/-- **Conditional Quadratic-Form Gap Bound from `FakeFez` Simulator Inputs:**
    Any orthogonal retained/remainder split `ψ = p + q` (`⟨p, q⟩ = 0`) whose quadratic
    expectation values satisfy the conditional input bounds
    `(224759 / 100000) * ‖p‖² ≤ 𝔞`, `(39799 / 10000) * ‖q‖² ≤ 𝔡`, and
    `|𝔟| ≤ (22406 / 100000) * √(𝔞 𝔡)` satisfies `(174399 / 100000) * ‖p + q‖² ≤ 𝔞 + 𝔡 + 2 𝔟`. -/
theorem fakefez_3sigma_quadratic_form_gap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (horth : inner ℝ p q = 0)
    {𝔞 𝔡 𝔟 : ℝ}
    (ha : (224759 / 100000 : ℝ) * ‖p‖ ^ 2 ≤ 𝔞)
    (hd : (39799 / 10000 : ℝ) * ‖q‖ ^ 2 ≤ 𝔡)
    (hb : |𝔟| ≤ (22406 / 100000 : ℝ) * Real.sqrt (𝔞 * 𝔡)) :
    (174399 / 100000 : ℝ) * ‖p + q‖ ^ 2 ≤ 𝔞 + 𝔡 + 2 * 𝔟 := by
  have hmain :=
    (quadratic_form_gap_of_relative_coupling p q horth
      (by norm_num : (0 : ℝ) < 224759 / 100000)
      (by norm_num : (0 : ℝ) < 39799 / 10000)
      (by norm_num : (0 : ℝ) ≤ 22406 / 100000)
      (by norm_num : (22406 / 100000 : ℝ) < 1)
      ha hd hb).2
  have hfloor :
      (174399 / 100000 : ℝ) * ‖p + q‖ ^ 2 ≤
        ((1 - 22406 / 100000 : ℝ) * min (224759 / 100000) (39799 / 10000)) * ‖p + q‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right (le_of_lt fakefez_3sigma_rational_form_floor) (sq_nonneg _)
  exact le_trans hfloor hmain

/-- **Simultaneous Gram-Positivity & Whitened Rayleigh Perturbation Enclosure:**
    Suppose at a coordinate vector `v` on a chosen support, an empirical Gram quadratic form
    `g_hat` satisfies `γ₀ * ‖v‖² ≤ g_hat` (`γ₀ > 0`) and an empirical centered Hamiltonian form
    `k_hat` satisfies `Λ₀ * g_hat ≤ k_hat`. For any true forms `(g, k)` in the simultaneous
    operator-norm enclosure `|g - g_hat| ≤ δ_G * ‖v‖²` (`0 ≤ δ_G < γ₀`) and
    `|k - k_hat| ≤ δ_K * ‖v‖²` (`0 ≤ δ_K ≤ Λ₀ * γ₀` — where `δ_G, δ_K` may sum both simultaneous
    shot-noise radii and systematic hardware bias):
    1. **Gram positivity is preserved:** `(γ₀ - δ_G) * ‖v‖² ≤ g`, and
    2. **Whitened Rayleigh lower bound propagates simultaneously:**
       `((Λ₀ * γ₀ - δ_K) / (γ₀ + δ_G)) * g ≤ k`. -/
theorem simultaneous_whitened_rayleigh_enclosure
    {V : Type} [SeminormedAddCommGroup V] (v : V)
    {g_hat k_hat g k γ₀ Λ₀ δ_G δ_K : ℝ}
    (hγ : 0 < γ₀)
    (hδG0 : 0 ≤ δ_G) (hδG1 : δ_G < γ₀)
    (hδK0 : 0 ≤ δ_K) (hδK1 : δ_K ≤ Λ₀ * γ₀)
    (hg_hat : γ₀ * ‖v‖ ^ 2 ≤ g_hat)
    (hk_hat : Λ₀ * g_hat ≤ k_hat)
    (hg_err : |g - g_hat| ≤ δ_G * ‖v‖ ^ 2)
    (hk_err : |k - k_hat| ≤ δ_K * ‖v‖ ^ 2) :
    0 < γ₀ - δ_G ∧
      (γ₀ - δ_G) * ‖v‖ ^ 2 ≤ g ∧
      ((Λ₀ * γ₀ - δ_K) / (γ₀ + δ_G)) * g ≤ k := by
  have hg_low : g_hat - δ_G * ‖v‖ ^ 2 ≤ g := by linarith [(abs_le.mp hg_err).1]
  have hg_high : g ≤ g_hat + δ_G * ‖v‖ ^ 2 := by linarith [(abs_le.mp hg_err).2]
  have hk_low : k_hat - δ_K * ‖v‖ ^ 2 ≤ k := by linarith [(abs_le.mp hk_err).1]
  have hΛ0 : 0 ≤ Λ₀ := by
    by_contra hneg
    have hneg' : Λ₀ < 0 := lt_of_not_ge hneg
    have : Λ₀ * γ₀ < 0 := mul_neg_of_neg_of_pos hneg' hγ
    linarith
  have hden : 0 < γ₀ + δ_G := by linarith
  have hnum : 0 ≤ Λ₀ * γ₀ - δ_K := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hkey :
      0 ≤ (Λ₀ * δ_G + δ_K) * (g_hat - γ₀ * ‖v‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by linarith)
  have hstep1 :
      (Λ₀ * γ₀ - δ_K) * g ≤ (Λ₀ * γ₀ - δ_K) * (g_hat + δ_G * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hg_high hnum
  have hstep2 :
      (Λ₀ * γ₀ - δ_K) * (g_hat + δ_G * ‖v‖ ^ 2) ≤ (Λ₀ * g_hat - δ_K * ‖v‖ ^ 2) * (γ₀ + δ_G) := by
    nlinarith [hkey]
  have hstep3 :
      (Λ₀ * g_hat - δ_K * ‖v‖ ^ 2) * (γ₀ + δ_G) ≤ k * (γ₀ + δ_G) :=
    mul_le_mul_of_nonneg_right (by linarith [hk_hat, hk_low]) (le_of_lt hden)
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- **Projective Scale-Aligned Simultaneous Whitened Rayleigh Enclosure:**
    Because the generalized Rayleigh quotient `k / g` is invariant under common positive
    contraction `(g, k) ↦ (α * g, α * k)` (`α > 0`, modeling global depolarizing survival),
    bounding the scale-aligned residuals `|α * g - g_hat| ≤ δ_G * ‖v‖²` (`δ_G < γ₀`) and
    `|α * k - k_hat| ≤ δ_K * ‖v‖²` (`δ_K ≤ Λ₀ * γ₀`) certifies both exact Gram positivity
    `((γ₀ - δ_G) / α) * ‖v‖² ≤ g` and the exact unscaled Rayleigh floor
    `((Λ₀ * γ₀ - δ_K) / (γ₀ + δ_G)) * g ≤ k`. -/
theorem projective_scale_aligned_whitened_rayleigh_enclosure
    {V : Type} [SeminormedAddCommGroup V] (v : V)
    {g_hat k_hat g k α γ₀ Λ₀ δ_G δ_K : ℝ}
    (hα : 0 < α)
    (hγ : 0 < γ₀)
    (hδG0 : 0 ≤ δ_G) (hδG1 : δ_G < γ₀)
    (hδK0 : 0 ≤ δ_K) (hδK1 : δ_K ≤ Λ₀ * γ₀)
    (hg_hat : γ₀ * ‖v‖ ^ 2 ≤ g_hat)
    (hk_hat : Λ₀ * g_hat ≤ k_hat)
    (hg_align : |α * g - g_hat| ≤ δ_G * ‖v‖ ^ 2)
    (hk_align : |α * k - k_hat| ≤ δ_K * ‖v‖ ^ 2) :
    0 < (γ₀ - δ_G) / α ∧
      ((γ₀ - δ_G) / α) * ‖v‖ ^ 2 ≤ g ∧
      ((Λ₀ * γ₀ - δ_K) / (γ₀ + δ_G)) * g ≤ k := by
  obtain ⟨hpos, hg_sc, hk_sc⟩ :=
    simultaneous_whitened_rayleigh_enclosure v hγ hδG0 hδG1 hδK0 hδK1 hg_hat hk_hat hg_align hk_align
  refine ⟨div_pos hpos hα, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hα]
    linarith
  · have hmul : α * (((Λ₀ * γ₀ - δ_K) / (γ₀ + δ_G)) * g) ≤ α * k := by linarith [hk_sc]
    exact le_of_mul_le_mul_left hmul hα

/-- **Live `ibm_kingston` Heron r2 Phase 1 Electric-Energy Calibration Certificate
    (`job_id: dc0ik7ts2omc7389c0a0`, `qpu_charge_time_seconds = 7`):**
    Certifies rational arithmetic on the measured TREX-mitigated encoded single-plaquette
    electric energy `E_TREX = 3.995224` (`g² = 1.5, a = 1`, exact reference `8 g² / (3 a) = 4`),
    confirming `< 0.12%` (`12 / 10000`) relative error and `3σ` enclosure `[3.948318, 4.042130]`. -/
theorem ibm_kingston_phase1_live_electric_calibration_error_bound :
    |(3995224 / 1000000 : ℝ) - 4| / 4 < 12 / 10000 ∧
      (3948318 / 1000000 : ℝ) < 4 ∧
      (4 : ℝ) < 4042130 / 1000000 := by
  norm_num

/-! ## §7. Cross-Slice Blocking Pullback & Euclidean Correlator Leakage Bounds ("Spaghetti Sieve") -/

/-- **Live `ibm_kingston` Phase 2 Interacting 1-Direction Rayleigh Enclosure Arithmetic
    (`job_id: dc0ke5lhdvas73bjks9g`, `qpu_charge_time_seconds = 136`, `221` circuits × `2,048` shots):**
    Records the rational arithmetic of the measured hardware Rayleigh quotient `2.75133` for the
    trial excitation `M_re |Ω_CC⟩` on the encoded 2×2 qutrit model (`g² = 1.2`): the exact
    reference `2.99583` lies inside the empirical `99.73%` bootstrap interval `[2.34116, 3.10256]`,
    and the raw-discrepancy guarded floor `1.65137` is strictly positive.
    Scope: a variational Rayleigh quotient of one trial state is an upper bound on the lowest
    excitation in its sector, NOT a lower bound on the spectral gap. -/
theorem ibm_kingston_phase2_interacting_rayleigh_arithmetic :
    (234116 / 100000 : ℝ) < 299583 / 100000 ∧
      (299583 / 100000 : ℝ) < 310256 / 100000 ∧
      (0 : ℝ) < 165137 / 100000 ∧
      |(275133 / 100000 : ℝ) - 299583 / 100000| / (299583 / 100000) < 82 / 1000 := by
  norm_num

section CrossSliceBlockingSieve

variable {H_coarse H_fine : Type}
variable [NormedAddCommGroup H_coarse] [InnerProductSpace ℝ H_coarse]
variable [NormedAddCommGroup H_fine] [InnerProductSpace ℝ H_fine]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Exact Cross-Slice Pullback Capture vs. Leakage Split:**
    Given any linear or nonlinear pullback `pullback : H_coarse → H_fine` induced by a
    coarse-graining / blocking map `U_c = B(U_f)` and any physical fine-slice dictionary
    `φ_fine : ι → H_fine` with Moore–Penrose Gram projector `P_fine = Φ_f G_f⁺ Φ_f†`, every
    pulled-back coarse observable splits orthogonally on the fine Hilbert space:
    `‖pullback ψ_c‖² = ‖P_fine (pullback ψ_c)‖² + ‖pullback ψ_c - P_fine (pullback ψ_c)‖²`. -/
theorem blocking_pullback_capture_pythagorean
    (pullback : H_coarse → H_fine)
    (φ_fine : ι → H_fine)
    (ginv : SymmetricGeneralizedInverse (physicalGramMatrix φ_fine))
    (ψ_c : H_coarse) :
    ‖pullback ψ_c‖ ^ 2 =
      ‖gramProjector φ_fine ginv (pullback ψ_c)‖ ^ 2 +
        ‖pullback ψ_c - gramProjector φ_fine ginv (pullback ψ_c)‖ ^ 2 :=
  (gramProjector_pythagorean φ_fine ginv (pullback ψ_c)).1

/-- **Energy-Sensitive Euclidean Correlator Distortion Bound Under Omitted Fine Directions:**
    Let `T : H_fine →ₗ[ℝ] H_fine` be a symmetric fine-slice Euclidean transfer operator
    (`∀ x y, ⟨T x, y⟩ = ⟨x, T y⟩`), and let `ψ = p + q` (`p = P_fine (pullback ψ_c)`,
    `q = pullback ψ_c - p`) be the retained vs. omitted ("spaghetti leakage") split on the fine
    Hilbert space. If `T` suppresses the omitted component as `‖T q‖ ≤ τ_rem * ‖q‖` (`0 ≤ τ_rem`),
    then the error between the full fine-slice correlator `⟨ψ, T ψ⟩` and the dictionary-projected
    correlator `⟨p, T p⟩` is bounded by:
    `|⟨ψ, T ψ⟩ - ⟨p, T p⟩| ≤ τ_rem * (2 * ‖p‖ + ‖q‖) * ‖q‖`. -/
theorem correlator_transfer_error_of_pullback_leakage
    (T : H_fine →ₗ[ℝ] H_fine)
    (hT_symm : ∀ x y : H_fine, inner ℝ (T x) y = inner ℝ x (T y))
    {p q : H_fine} {τ_rem : ℝ}
    (_hτ : 0 ≤ τ_rem)
    (hTq : ‖T q‖ ≤ τ_rem * ‖q‖) :
    |inner ℝ (p + q) (T (p + q)) - inner ℝ p (T p)| ≤
      τ_rem * (2 * ‖p‖ + ‖q‖) * ‖q‖ := by
  have hexpand :
      inner ℝ (p + q) (T (p + q)) - inner ℝ p (T p) =
        2 * inner ℝ p (T q) + inner ℝ q (T q) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym : inner ℝ q (T p) = inner ℝ p (T q) :=
      (real_inner_comm (T p) q).trans (hT_symm p q)
    linarith
  have hpq : |inner ℝ p (T q)| ≤ ‖p‖ * (τ_rem * ‖q‖) := by
    calc |inner ℝ p (T q)|
        ≤ ‖p‖ * ‖T q‖ := abs_real_inner_le_norm p (T q)
      _ ≤ ‖p‖ * (τ_rem * ‖q‖) := mul_le_mul_of_nonneg_left hTq (norm_nonneg p)
  have hqq : |inner ℝ q (T q)| ≤ ‖q‖ * (τ_rem * ‖q‖) := by
    calc |inner ℝ q (T q)|
        ≤ ‖q‖ * ‖T q‖ := abs_real_inner_le_norm q (T q)
      _ ≤ ‖q‖ * (τ_rem * ‖q‖) := mul_le_mul_of_nonneg_left hTq (norm_nonneg q)
  rw [hexpand]
  calc |2 * inner ℝ p (T q) + inner ℝ q (T q)|
      ≤ |2 * inner ℝ p (T q)| + |inner ℝ q (T q)| := abs_add_le _ _
    _ = 2 * |inner ℝ p (T q)| + |inner ℝ q (T q)| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * (‖p‖ * (τ_rem * ‖q‖)) + ‖q‖ * (τ_rem * ‖q‖) := by linarith
    _ = τ_rem * (2 * ‖p‖ + ‖q‖) * ‖q‖ := by ring

end CrossSliceBlockingSieve

/-! ## §8. Noncommuting Projector Composition, Periodic Cosh Convexity & Vacuum Variance Brackets

Formalizes the exact operator-geometric and spectral-measure bounds governing multi-slice
spatial blocking (`12³ × 12 → 6³ × 12 → 3³ × 12`) and periodic Euclidean correlator inference:
1. **Noncommuting Two-Step Orthogonal Projector Composition:**
   For ANY orthogonal fine-slice Gram projector `P₀ = Φ₀ G₀⁺ Φ₀†` and ANY intermediate map
   `P₁ : H → H` (not required to commute with `P₀`, nor even to be linear or idempotent),
   `y - P₀(P₁ y) = (y - P₀ y) + P₀(y - P₁ y)` is an exact orthogonal split in `H`, yielding
   `‖y - P₀(P₁ y)‖² = ‖y - P₀ y‖² + ‖P₀(y - P₁ y)‖²`, together with the noncommuting `ℝ²`
   witness `37 / 4 = 9 + 1 / 4`.
2. **Periodic Euclidean Kernel Recurrence & 3-Point Cosh Convexity:**
   Proves `K_μ(t - 1) + K_μ(t + 1) = 2 cosh(μ) K_μ(t)` for `K_μ(t) = e^{-μ t} + e^{-μ(N_t - t)}`
   and shows the symmetric 3-point ratio `(C(t - 1) + C(t + 1)) / (2 C(t))` bounds `cosh(μ_min)`
   from above for any nonnegative mixture (explaining why periodic cosh effective masses are upper
   bounds on the lowest contributing transition energy, including thermal constant modes `μ = 0`).
3. **Thermal-Guarded Two-Sided Vacuum Variance Fraction Bracket:**
   Distinguishes periodic transition weights from zero-temperature vacuum spectral measures and
   proves the exact two-sided interval for `f = ‖P_* y‖² / ‖y‖²` under spectral support above
   `μ₂ > μ_*` and explicit thermal discrepancy `|R_per(t) - R_vac(t)| ≤ δ_th`, plus the exact
   rational benchmark `11 / 15 ≤ f ≤ 4 / 5` at `a₁ = 1/2, a₂ = 1/8, R = 2/5`. -/

section MultiSliceCompositionAndPeriodicBounds

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]

lemma gramProjector_sub (φ₀ : ι₀ → H)
    (ginv₀ : SymmetricGeneralizedInverse (physicalGramMatrix φ₀)) (x y : H) :
    gramProjector φ₀ ginv₀ (x - y) =
      gramProjector φ₀ ginv₀ x - gramProjector φ₀ ginv₀ y := by
  have hrew : x - y = x + (-1 : ℝ) • y := by simp [sub_eq_add_neg]
  rw [hrew, gramProjector_add, gramProjector_smul]
  simp [sub_eq_add_neg]

lemma inner_gramProjector_ker_eq_zero (φ₀ : ι₀ → H)
    (ginv₀ : SymmetricGeneralizedInverse (physicalGramMatrix φ₀)) (z y : H) :
    inner ℝ (gramProjector φ₀ ginv₀ z) (y - gramProjector φ₀ ginv₀ y) = 0 := by
  rw [gramProjector_selfAdjoint, gramProjector_sub, gramProjector_idem, sub_self, inner_zero_right]

/-- **Exact Noncommuting Two-Step Projector Bottleneck Identity:**
    Only the fine-slice projector `P₀ = gramProjector φ₀ ginv₀` needs to be orthogonal; `P₁`
    can be any intermediate coarse-to-middle approximation or nonlinear compression map and
    need NOT commute with `P₀`. The two-step error splits orthogonally into direct fine leakage
    plus the fine-projected middle-slice bottleneck loss:
    `‖y - P₀ (P₁ y)‖² = ‖y - P₀ y‖² + ‖P₀ (y - P₁ y)‖²`. -/
theorem two_step_sieve_pythagorean_bottleneck
    (φ₀ : ι₀ → H)
    (ginv₀ : SymmetricGeneralizedInverse (physicalGramMatrix φ₀))
    (P₁ : H → H) (y : H) :
    ‖y - gramProjector φ₀ ginv₀ (P₁ y)‖ ^ 2 =
      ‖y - gramProjector φ₀ ginv₀ y‖ ^ 2 +
        ‖gramProjector φ₀ ginv₀ (y - P₁ y)‖ ^ 2 := by
  set u := y - gramProjector φ₀ ginv₀ y
  set v := gramProjector φ₀ ginv₀ (y - P₁ y)
  have hsum : y - gramProjector φ₀ ginv₀ (P₁ y) = u + v := by
    dsimp [u, v]
    rw [gramProjector_sub]
    abel
  have horth_vu : inner ℝ v u = 0 :=
    inner_gramProjector_ker_eq_zero φ₀ ginv₀ (y - P₁ y) y
  have horth_uv : inner ℝ u v = 0 := by
    rw [real_inner_comm, horth_vu]
  rw [hsum, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    horth_uv, horth_vu]
  ring

/-- **Per-Step Error Propagation Bound for Two-Step Sieve Composition:**
    Makes per-step error hypotheses explicit: since `‖P₀ z‖ ≤ ‖z‖`, if the middle slice captures
    `y` within `‖y - P₁ y‖ ≤ ε₁` and the fine slice directly captures `y` within `‖y - P₀ y‖ ≤ ε₀`,
    then `‖y - P₀ (P₁ y)‖² ≤ ε₀² + ε₁²`. -/
theorem two_step_sieve_explicit_step_error_sq_le
    (φ₀ : ι₀ → H)
    (ginv₀ : SymmetricGeneralizedInverse (physicalGramMatrix φ₀))
    (P₁ : H → H) (y : H) {ε₀ ε₁ : ℝ}
    (_hε₀ : 0 ≤ ε₀) (_hε₁ : 0 ≤ ε₁)
    (herr₀ : ‖y - gramProjector φ₀ ginv₀ y‖ ≤ ε₀)
    (herr₁ : ‖y - P₁ y‖ ≤ ε₁) :
    ‖y - gramProjector φ₀ ginv₀ (P₁ y)‖ ^ 2 ≤ ε₀ ^ 2 + ε₁ ^ 2 := by
  have hpyth := two_step_sieve_pythagorean_bottleneck φ₀ ginv₀ P₁ y
  have hcontr : ‖gramProjector φ₀ ginv₀ (y - P₁ y)‖ ^ 2 ≤ ‖y - P₁ y‖ ^ 2 :=
    (gramProjector_pythagorean φ₀ ginv₀ (y - P₁ y)).2
  have hsq₀ : ‖y - gramProjector φ₀ ginv₀ y‖ ^ 2 ≤ ε₀ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) herr₀
    nlinarith
  have hsq₁ : ‖y - P₁ y‖ ^ 2 ≤ ε₁ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) herr₁
    nlinarith
  linarith

/-- **Noncommuting `ℝ²` Witness (`37 / 4 = 9 + 1 / 4`):**
    With `P₀(x₁, x₂) = (x₁, 0)` and `P₁(x₁, x₂) = ((x₁ + x₂)/2, (x₁ + x₂)/2)` at `y = (2, 3)`,
    `P₀` and `P₁` do not commute (`(P₀(P₁(0, 2))).1 = 1 ≠ 0 = (P₁(P₀(0, 2))).1`), while
    `‖y - P₀(P₁ y)‖² = 37/4 = 9 + 1/4 = ‖y - P₀ y‖² + ‖P₀(y - P₁ y)‖²`. -/
theorem noncommuting_projector_r2_witness_37_quarter :
    ((0 + 2 : ℝ) / 2 ≠ (0 + 0 : ℝ) / 2) ∧
    (2 - (2 + 3 : ℝ) / 2) ^ 2 + (3 - 0 : ℝ) ^ 2 = 37 / 4 ∧
    (2 - 2 : ℝ) ^ 2 + (3 - 0 : ℝ) ^ 2 = 9 ∧
    (2 - (2 + 3 : ℝ) / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 = 1 / 4 ∧
    (37 / 4 : ℝ) = 9 + 1 / 4 := by
  norm_num

/-- Periodic Euclidean transition kernel `K_μ(t) = e^{-μ t} + e^{-μ (N_t - t)}`. -/
noncomputable def periodicCoshKernel (μ t Nt : ℝ) : ℝ :=
  Real.exp (-μ * t) + Real.exp (-μ * (Nt - t))

/-- **Exact Single-Kernel Symmetric Cosh Recurrence:**
    `K_μ(t - 1) + K_μ(t + 1) = 2 cosh(μ) K_μ(t)` identically for all real `μ, t, N_t`. -/
theorem periodicCoshKernel_recurrence (μ t Nt : ℝ) :
    periodicCoshKernel μ (t - 1) Nt + periodicCoshKernel μ (t + 1) Nt =
      2 * Real.cosh μ * periodicCoshKernel μ t Nt := by
  unfold periodicCoshKernel
  have h1 : Real.exp (-μ * (t - 1)) = Real.exp (-μ * t) * Real.exp μ := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-μ * (t + 1)) = Real.exp (-μ * t) * Real.exp (-μ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-μ * (Nt - (t - 1))) = Real.exp (-μ * (Nt - t)) * Real.exp (-μ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-μ * (Nt - (t + 1))) = Real.exp (-μ * (Nt - t)) * Real.exp μ := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, h4, Real.cosh_eq]
  ring

/-- **Convex-Average Lower Bound for the Symmetric 3-Point Periodic Ratio:**
    For any finite nonnegative spectral mixture `C(t) = ∑_i v_i > 0` where
    `C(t - 1) + C(t + 1) = 2 ∑_i v_i cosh(μ_i)` (`v_i = w_i K_{μ_i}(t) ≥ 0`), if every
    contributing transition satisfies `c_min ≤ cosh(μ_i)`, then
    `c_min ≤ (C(t - 1) + C(t + 1)) / (2 C(t))`, proving `μ_eff(t)` bounds the lowest
    contributing transition energy from above. -/
theorem periodic_three_point_cosh_convex_lower_bound
    {κ : Type} (s : Finset κ) (v μ : κ → ℝ) {C_prev C_mid C_next c_min : ℝ}
    (hv_nonneg : ∀ i ∈ s, 0 ≤ v i)
    (hc_floor : ∀ i ∈ s, c_min ≤ Real.cosh (μ i))
    (hC_mid_eq : C_mid = ∑ i ∈ s, v i)
    (hC_mid_pos : 0 < C_mid)
    (hC_rec : C_prev + C_next = 2 * ∑ i ∈ s, v i * Real.cosh (μ i)) :
    c_min ≤ (C_prev + C_next) / (2 * C_mid) := by
  have hsum_le : c_min * ∑ i ∈ s, v i ≤ ∑ i ∈ s, v i * Real.cosh (μ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have := mul_le_mul_of_nonneg_left (hc_floor i hi) (hv_nonneg i hi)
    linarith
  have h2pos : 0 < 2 * C_mid := by linarith
  rw [le_div_iff₀ h2pos]
  calc c_min * (2 * C_mid)
      = 2 * (c_min * ∑ i ∈ s, v i) := by rw [hC_mid_eq]; ring
    _ ≤ 2 * ∑ i ∈ s, v i * Real.cosh (μ i) := by linarith [hsum_le]
    _ = C_prev + C_next := hC_rec.symm

/-- **Thermal-Guarded Two-Sided Vacuum Variance Fraction Bracket:**
    Let `f = ‖P_* y‖² / ‖y‖² ∈ [0, 1]` be the zero-temperature vacuum variance fraction of `y`
    in the `μ_*` eigenspace (`a₁ = e^{-t μ_*} > 0`), with remaining vacuum spectral weight of `y`
    supported at or above `μ₂ > μ_*` (`0 ≤ a₂ = e^{-t μ₂} < a₁`), so that
    `a₁ * f ≤ R_vac ≤ a₁ * f + a₂ * (1 - f)`. If a periodic correlator ratio `R_per` satisfies
    the thermal contamination bound `|R_per - R_vac| ≤ δ_th` (`0 ≤ δ_th`), then:
    `max 0 ((R_per - δ_th - a₂) / (a₁ - a₂)) ≤ f ∧ f ≤ min 1 ((R_per + δ_th) / a₁)`. -/
theorem thermal_guarded_vacuum_variance_bracket
    {f a₁ a₂ R_vac R_per δ_th : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (ha₁ : 0 < a₁) (_ha₂ : 0 ≤ a₂) (hgap : a₂ < a₁)
    (h_vac_lb : a₁ * f ≤ R_vac)
    (h_vac_ub : R_vac ≤ a₁ * f + a₂ * (1 - f))
    (_hδ : 0 ≤ δ_th)
    (h_th : |R_per - R_vac| ≤ δ_th) :
    max 0 ((R_per - δ_th - a₂) / (a₁ - a₂)) ≤ f ∧
      f ≤ min 1 ((R_per + δ_th) / a₁) := by
  have hR_low : R_per - δ_th ≤ R_vac := by linarith [(abs_le.mp h_th).2]
  have hR_high : R_vac ≤ R_per + δ_th := by linarith [(abs_le.mp h_th).1]
  have hden : 0 < a₁ - a₂ := sub_pos.mpr hgap
  refine ⟨max_le hf0 ?_, le_min hf1 ?_⟩
  · rw [div_le_iff₀ hden]
    nlinarith [hR_low, h_vac_ub]
  · rw [le_div_iff₀ ha₁]
    nlinarith [h_vac_lb, hR_high]

/-- Exact rational check of the benchmark `a₁ = 1/2, a₂ = 1/8, R_vac = 2/5` (`δ_th = 0`),
    giving `11 / 15 ≤ f ≤ 4 / 5` (`0.7333... ≤ f ≤ 0.8`), together with Necco–Sommer Eq. (2.6)
    polynomial values at `β = 5.70, 5.85, 6.00`. -/
theorem vacuum_bracket_benchmark_and_necco_sommer_poly :
    ((2 / 5 : ℝ) - 1 / 8) / (1 / 2 - 1 / 8) = 11 / 15 ∧
    (2 / 5 : ℝ) / (1 / 2) = 4 / 5 ∧
    (16804 / 10000 : ℝ) + (17331 / 10000) * (-3 / 10) - (7849 / 10000) * (-3 / 10) ^ 2 +
      (4428 / 10000) * (-3 / 10) ^ 3 = 10778734 / 10000000 ∧
    (16804 / 10000 : ℝ) + (17331 / 10000) * (-15 / 100) - (7849 / 10000) * (-15 / 100) ^ 2 +
      (4428 / 10000) * (-15 / 100) ^ 3 = 14012803 / 10000000 ∧
    (16804 / 10000 : ℝ) + (17331 / 10000) * 0 - (7849 / 10000) * 0 ^ 2 +
      (4428 / 10000) * 0 ^ 3 = 16804 / 10000 := by
  norm_num

end MultiSliceCompositionAndPeriodicBounds

end WilsonLoopGramFormGapBridge
