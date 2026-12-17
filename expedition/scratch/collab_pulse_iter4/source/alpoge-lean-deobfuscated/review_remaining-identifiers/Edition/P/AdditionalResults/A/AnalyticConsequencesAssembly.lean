/- Reading edition
Combines weighted norm, evaluation, slicing, axis restriction and layer decomposition
lemmas to derive analytic Weierstrass division, truncated expansion bounds,
monomial-relation decompositions and constant-rank curves.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.AnalyticConsequences

open scoped NNReal ENNReal Topology
open Filter ModularFiniteness.B

noncomputable section

theorem coeff_eq_apply {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem analyticAt_of_map_add_map_smul2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (hAdd2 : ∀ x y, L (x + y) = L x + L y) (hSmul14 : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := hAdd2, map_smul' := hSmul14 } : E →ₗ[ℂ] F)).analyticAt x

theorem tendsto_zero_of_map_add_map_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (hAdd2 : ∀ x y, L (x + y) = L x + L y) (hSmul14 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using hSmul14 0 0
  have := (analyticAt_of_map_add_map_smul2 L hAdd2 hSmul14 0).continuousAt.tendsto
  rwa [h0] at this

theorem exists_uniform_lower_bound {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem exists_common_radius (hExistsRadius : normMonotone) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ convergentSeries σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, weightedNorm2 (fun _ => δ') (F i) < ⊤ := by
  simp only [convergentSeries, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := exists_uniform_lower_bound (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' hDeltaLe i => lt_of_le_of_lt
    (hExistsRadius σ _ _ (fun j => hDeltaLe.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem convergent_of_const_radius {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : weightedNorm2 (fun _ => δ) f < ⊤) : f ∈ convergentSeries σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem ev_props (hClosure5 : evalHomomorphismProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ boundedSeries ρ) (hg : g ∈ boundedSeries ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • monomialValue5 y α) (ev f y) ∧
      ‖ev f y‖ ≤ (weightedNorm2 ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  hClosure5 σ ℂ (by simp) ρ y hy f hf g hg

theorem add_mem2 (hMajorant : normSeminormProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ boundedSeries ρ) (hg : g ∈ boundedSeries ρ) : f + g ∈ boundedSeries ρ :=
  lt_of_le_of_lt (hMajorant σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem smul_mem2 (hMajorant : normSeminormProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ boundedSeries ρ) : c • f ∈ boundedSeries ρ := by
  show weightedNorm2 ρ (c • f) < ⊤
  rw [(hMajorant σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem sub_eq_add_neg_one_smul {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem sub_mem2 (hMajorant : normSeminormProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ boundedSeries ρ) (hg : g ∈ boundedSeries ρ) : f - g ∈ boundedSeries ρ := by
  rw [sub_eq_add_neg_one_smul]; exact add_mem2 hMajorant hf (smul_mem2 hMajorant _ hg)

theorem mul_mem_boundedSeries (hMulMem : normSubmultiplicative) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ boundedSeries ρ) (hg : g ∈ boundedSeries ρ) : f * g ∈ boundedSeries ρ :=
  lt_of_le_of_lt (hMulMem σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem sum_mem_boundedSeries (hMajorant : normSeminormProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ boundedSeries ρ) : ∑ i ∈ s, F i ∈ boundedSeries ρ := by
  refine Finset.sum_induction F (fun g => g ∈ boundedSeries ρ) (fun a b ha hb => add_mem2 hMajorant ha hb) ?_ h
  show weightedNorm2 ρ 0 < ⊤
  rw [weightedNorm_zero2]; exact ENNReal.zero_lt_top

theorem ev_sub3 (hMajorant : normSeminormProps) (hClosure5 : evalHomomorphismProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ boundedSeries ρ) (hg : g ∈ boundedSeries ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [sub_eq_add_neg_one_smul, (ev_props hClosure5 hy hf (smul_mem2 hMajorant (-1) hg)).2.2.1, (ev_props hClosure5 hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem ev_finset_sum (hMajorant : normSeminormProps) (hClosure5 : evalHomomorphismProps) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ boundedSeries ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev evalPowerSeries; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (ev_props hClosure5 hy (h a (Finset.mem_insert_self a s))
        (sum_mem_boundedSeries hMajorant s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem monomialEval_zero_point {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    monomialValue5 (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold monomialValue5
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem ev_at_zero {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev evalPowerSeries
  rw [tsum_eq_single 0]
  · simp [monomialEval_zero_point]
  · intro b hb; simp [monomialEval_zero_point, hb]

theorem ev_monomial_one {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = monomialValue5 y α := by
  classical
  unfold ev evalPowerSeries
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem weightedNorm_monomial {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    weightedNorm2 ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold weightedNorm2
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem analyticAt_eval4 (hCompAux6 : analyticIffConvergent) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ convergentSeries σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (hCompAux6 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem eventually_norm_lt_nhds_zero {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem nnnorm_le_of_norm_le_toReal {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem wt_const_ne_zero {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem wt_ne_top {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem lt_top_of_mul_lt_top {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem constant_rank_curve_analytic (hInvFun : constantRankCurve) : ModularFiniteness.F.constantRankCurveStmt := by
  intro M r h hh hM hrk
  have hEvalIdx : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (base_scale_input h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [base_scale_input, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := hInvFun (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ hEq2 => by
      rw [hEvalIdx] at hEq2
      filter_upwards [hM k e₁ e₂ hEq2] with x hx
      rw [hEvalIdx]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (base_scale_input h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank base_scale_input
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def splitTriple {Λ Index12 I : Type} (v : Λ ⊕ (Index12 ⊕ I) → ℂ) : (Λ → ℂ) × (Index12 → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def joinTriple {Λ Index12 I : Type} (w : (Λ → ℂ) × (Index12 → ℂ) × (I → ℂ)) : Λ ⊕ (Index12 ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem tendsto_joinTriple {Λ Index12 I : Type} [Fintype Λ] [Fintype Index12] [Fintype I] :
    Tendsto (joinTriple (Λ := Λ) (Index12 := Index12) (I := I)) (𝓝 0) (𝓝 0) :=
  tendsto_zero_of_map_add_map_smul _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def finExponent {Index12 I : Type} [Fintype Index12] [Fintype I] {n : ℕ} (α : I → Fin n) : Index12 ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem finExponent_apply {Index12 I : Type} [Fintype Index12] [Fintype I] {n : ℕ} (α : I → Fin n) (k : Index12 ⊕ I) :
    finExponent α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def archimedeanSum (Index12 I : Type) [Fintype I] : Finset (Index12 ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem ev_truncation_eq_finite_sum (Index12 I : Type) [Fintype Index12] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (Index12 ⊕ I) ℂ) (ν : Index12 → ℂ) (t : I → ℂ) :
    ev (truncateOn (archimedeanSum Index12 I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (finExponent α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have hInjective : Function.Injective (finExponent (Index12 := Index12) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [finExponent_apply, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : Index12 ⊕ I →₀ ℕ, ∑ k ∈ archimedeanSum Index12 I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [archimedeanSum, Finset.sum_map]
  unfold ev evalPowerSeries
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image finExponent)]
  · rw [Finset.sum_image (fun a _ b _ h => hInjective h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have hSupport : (∑ k ∈ archimedeanSum Index12 I, (finExponent α) k) < n ∧ ∀ k, k ∉ archimedeanSum Index12 I → (finExponent α) k = 0 := by
        refine ⟨by rw [hS]; simpa [finExponent_apply] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [archimedeanSum]) hk
      simp only [coeff_eq_apply, truncateOn]
      rw [if_pos hSupport]
      simp [monomialValue5, Fintype.prod_sum_type, finExponent_apply, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [coeff_eq_apply, truncateOn]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ archimedeanSum Index12 I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [archimedeanSum])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [finExponent_apply]; exact (hc.2 (Sum.inl j) (by simp [archimedeanSum])).symm
        · rfl
    · simp

theorem weightedNorm_truncation_le {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : weightedNorm2 ρ (truncateOn S n f) ≤ weightedNorm2 ρ f := by
  unfold weightedNorm2
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [coeff_eq_apply, truncateOn]
  split_ifs <;> simp

def partialEval {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem truncated_expansion_bound (hMajorant : normSeminormProps) (hExistsRadius : normMonotone) (hClosure5 : evalHomomorphismProps) (hCompAux6 : analyticIffConvergent) (hWeightBound26 : truncationTailBound) (hSmallSolution : normSliceDecomposition)
    (hProdClosed : evalSliceCompat) : ModularFiniteness.F.taylorApproximationBound := by
  intro Λ Index12 I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (splitTriple v)) 0 :=
    AnalyticAt.comp (g := φ) (f := splitTriple) (x := 0) hφ
      (analyticAt_of_map_add_map_smul2 (splitTriple (Λ := Λ) (Index12 := Index12) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, hfsSpec, hfe⟩ := (hCompAux6 _ _).mp hφ'
  obtain ⟨ρ₀, hRho0, hTripleMem⟩ := exists_common_radius hExistsRadius (fun _ : Unit => fs) (fun _ => hfsSpec)
  have hW : weightedNorm2 (fun _ => ρ₀) fs < ⊤ := hTripleMem ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : Index12 ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : weightedNorm2 (fun _ => ρ₀) fs =
      ∑' β : Index12 ⊕ I →₀ ℕ, weightedNorm2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := hSmallSolution Λ (Index12 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have hSliceFinite : ∀ β : Index12 ⊕ I →₀ ℕ, weightedNorm2 (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : weightedNorm2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ weightedNorm2 (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => weightedNorm2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact lt_top_of_mul_lt_top (lt_of_le_of_lt h1 hW) (wt_const_ne_zero hRho0 β)
  set W₀ : ℝ := (weightedNorm2 (fun _ => ρ₀) fs).toReal with hWZero
  set sliceNormSum : ℝ := ∑ α : I → Fin n', (weightedNorm2 (fun _ : Λ => ρ₀) (slice fs (finExponent (Index12 := Index12) α))).toReal
    with hCAux
  have hSumNonneg : 0 ≤ sliceNormSum := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hW0Nonneg : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨sliceNormSum + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (finExponent (Index12 := Index12) α)),
    fun α => analyticAt_eval4 hCompAux6 (convergent_of_const_radius hRho0 (hSliceFinite _)), ?_⟩
  have hPhiEv : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Index12 → ℂ) × (I → ℂ)), φ w = ev fs (joinTriple w) :=
    tendsto_joinTriple.eventually hfe
  filter_upwards [hPhiEv, eventually_norm_lt_nhds_zero (E := (Λ → ℂ) × (Index12 → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast hRho0)] with w hw hOff2
  rcases w with ⟨lam, ν, t⟩
  have hLamLt : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) hOff2
  have hNuLt : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) hOff2
  have hTLt : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) hOff2
  have hLamCoord : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans hLamLt.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans hNuLt.le
    · exact (norm_le_pi_norm t i).trans hTLt.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (finExponent (Index12 := Index12) α)) lam‖ ≤ sliceNormSum := by
    intro α
    refine ((ev_props hClosure5 (ρ := fun _ => ρ₀) hLamCoord (hSliceFinite (finExponent α)) (hSliceFinite (finExponent α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (weightedNorm2 (fun _ : Λ => ρ₀) (slice fs (finExponent (Index12 := Index12) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (Index12 ⊕ I) ℂ := partialEval fs lam with hg
  have hNormMono : weightedNorm2 (fun _ => ρ₀) g ≤ weightedNorm2 (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold weightedNorm2
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact nnnorm_le_of_norm_le_toReal (hSliceFinite β).ne
      (ev_props hClosure5 (ρ := fun _ => ρ₀) hLamCoord (hSliceFinite β) (hSliceFinite β)).2.1
  have hGFinite : weightedNorm2 (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt hNormMono hW
  have hFsFinite : weightedNorm2 (Sum.elim (fun _ : Λ => ρ₀) (fun _ : Index12 ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have hEvEq : ev g (Sum.elim ν t) = ev fs (joinTriple (lam, ν, t)) :=
    (hProdClosed.1 Λ (Index12 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs hFsFinite lam (Sum.elim ν t) hLamCoord hx).tsum_eq
  have hMemBall : truncateOn (archimedeanSum Index12 I) n' g ∈ boundedSeries (fun _ => ρ₀) :=
    lt_of_le_of_lt (weightedNorm_truncation_le _ _ _ _) hGFinite
  have hsub := ev_sub3 hMajorant hClosure5 hx (show g ∈ boundedSeries (fun _ => ρ₀) from hGFinite) hMemBall
  have hBound := ev_truncation_eq_finite_sum Index12 I n' g ν t
  have hB := hWeightBound26 (Index12 ⊕ I) (archimedeanSum Index12 I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) hRho0
    (by exact_mod_cast hTLt.le) (by exact_mod_cast hNuLt.le) hGFinite
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [archimedeanSum])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [archimedeanSum]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (finExponent (Index12 := Index12) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - truncateOn (archimedeanSum Index12 I) n' g) (Sum.elim ν t) := by
    rw [hsub, hBound, hEvEq, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have hGLeW0 : (weightedNorm2 (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne hNormMono
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have hNuNonneg : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right hGLeW0 hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg hW0Nonneg (mul_nonneg (pow_nonneg hq n') hNuNonneg),
    mul_nonneg hW0Nonneg (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg hSumNonneg (add_nonneg (pow_nonneg hr1 n') hNuNonneg),
    mul_nonneg hW0Nonneg (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg hW0Nonneg (mul_nonneg hq hNuNonneg)]

def axisPoint2 {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def axisExponent {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def axisRestriction {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (axisExponent k)

theorem axisExponent_injective {Y : Type} : Function.Injective (axisExponent (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [axisExponent] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem monomialEval_axisPoint {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    monomialValue5 (axisPoint2 (Y := Y) u) (axisExponent k) = u ^ (k ()) := by
  simp [monomialValue5, Fintype.prod_option, axisPoint2, axisExponent, Finsupp.single_apply]

theorem monomialEval_unit (v : Unit → ℂ) (k : Unit →₀ ℕ) : monomialValue5 v k = v () ^ (k ()) := by
  simp [monomialValue5]

theorem ev_axisPoint {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (axisPoint2 u) = ev (axisRestriction P) (fun _ => u) := by
  unfold ev evalPowerSeries
  rw [← (axisExponent_injective (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • monomialValue5 (axisPoint2 u) α)]
  · refine tsum_congr fun k => ?_
    simp only [coeff_eq_apply, axisRestriction, monomialEval_axisPoint, monomialEval_unit]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : monomialValue5 (axisPoint2 u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold monomialValue5
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [axisPoint2, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [axisExponent]
    · simp [axisExponent, hz y]

theorem wt_axisExponent {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (axisExponent k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, axisExponent, Finsupp.single_apply]

theorem weightedNorm_axisRestriction_le {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    weightedNorm2 (fun _ => ρ) (axisRestriction P) ≤ weightedNorm2 (fun _ => ρ) P := by
  unfold weightedNorm2
  have := ENNReal.tsum_comp_le_tsum_of_injective (axisExponent_injective (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [wt_axisExponent] at this
  exact this

theorem axis_order_coeff_conditions (hMulMem : normSubmultiplicative) (hExistsRadius : normMonotone) (hClosure5 : evalHomomorphismProps) (hCompAux6 : analyticIffConvergent) (hRing : seriesUniqueOneVar)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ convergentSeries (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (hOrder14 : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have hTendsto : Tendsto (axisPoint2 (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendsto_zero_of_map_add_map_smul _ (fun x y => by funext o; rcases o with _ | y <;> simp [axisPoint2])
      (fun c x => by funext o; rcases o with _ | y <;> simp [axisPoint2])
  have hAnalytic : AnalyticAt ℂ (fun u : ℂ => P (axisPoint2 u)) 0 :=
    AnalyticAt.comp (g := P) (f := axisPoint2) (x := 0)
      (by have h0 : axisPoint2 (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (analyticAt_of_map_add_map_smul2 _ (fun x y => by funext o; rcases o with _ | y <;> simp [axisPoint2])
        (fun c x => by funext o; rcases o with _ | y <;> simp [axisPoint2]) 0)
  obtain ⟨g, hg, hg0, hEq⟩ := (hAnalytic.analyticOrderAt_eq_natCast).mp hOrder14
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendsto_zero_of_map_add_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (analyticAt_of_map_add_map_smul2 _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, hGtEq⟩ := (hCompAux6 Unit _).mp hG
  obtain ⟨ρ₁, hRho1, hGtMem⟩ := exists_common_radius hExistsRadius (fun _ : Unit => gt) (fun _ => hgt)
  have hGtConv : gt ∈ boundedSeries (fun _ : Unit => ρ₁) := hGtMem ρ₁ le_rfl ()
  set mono4 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with hXScale
  have hXB : mono4 ∈ boundedSeries (fun _ : Unit => ρ₁) := by
    show weightedNorm2 _ mono4 < ⊤
    rw [hXScale, weightedNorm_monomial]; exact lt_top_iff_ne_top.mpr (wt_ne_top _ _)
  have hProdMem2 := mul_mem_boundedSeries hMulMem hXB hGtConv
  have hq : axisRestriction Ps ∈ convergentSeries Unit := by
    obtain ⟨ρ₂, hRho2, hPsMem⟩ := exists_common_radius hExistsRadius (fun _ : Unit => Ps) (fun _ => hPs)
    exact convergent_of_const_radius hRho2 (lt_of_le_of_lt (weightedNorm_axisRestriction_le ρ₂ Ps) (hPsMem ρ₂ le_rfl ()))
  have heq : axisRestriction Ps = mono4 * gt := by
    refine hRing _ hq _ (convergent_of_const_radius hRho1 hProdMem2) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (axisPoint2 (v ())) = ev Ps (axisPoint2 (v ())) :=
      (hTendsto.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (axisPoint2 (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually hEq
    filter_upwards [h1, h2, hGtEq, eventually_norm_lt_nhds_zero (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast hRho1)]
      with v hv1 hvConst hvCoeff hvNormLt
    have hUnitFun : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans hvNormLt.le
    rw [(ev_props hClosure5 hy hXB hGtConv).2.2.2.1, hXScale, ev_monomial_one, monomialEval_unit, ← hUnitFun, ← ev_axisPoint, ← hv1, hvConst]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [hUnitFun, ← hvCoeff]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (mono4 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (axisExponent (Finsupp.single () k))
    simp [axisExponent]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, hXScale, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, hXScale, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← ev_at_zero, ← hGtEq.self_of_nhds]
    exact hg0

def layerExponent {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem layerExponent_apply {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    layerExponent γ i o = o.elim i fun y => γ y := rfl

def layerCoeff {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (layerExponent γ i)

theorem layerExponent_injective {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => layerExponent γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [layerExponent_apply] using DFunLike.congr_fun h (some y)

theorem wt_layerExponent {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (layerExponent γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, layerExponent_apply]

theorem monomialEval_layerExponent {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    monomialValue5 w (layerExponent γ i) = w none ^ i * monomialValue5 (fun y => w (some y)) γ := by
  simp [monomialValue5, Fintype.prod_option, layerExponent_apply]

theorem layerCoeff_mem_boundedSeries {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ boundedSeries (fun _ => ρ)) (i : ℕ) : layerCoeff R i ∈ boundedSeries (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * weightedNorm2 (fun _ => ρ) (layerCoeff R i) ≤ weightedNorm2 (fun _ => ρ) R := by
    unfold weightedNorm2
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (layerExponent_injective (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [wt_layerExponent] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [coeff_eq_apply, layerCoeff]; ring
  have h2 : weightedNorm2 (fun _ => ρ) (layerCoeff R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact lt_top_of_mul_lt_top h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem ev_eq_layer_sum {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (layerCoeff R i) • monomialValue5 (fun y => w (some y)) γ)
      (ev (layerCoeff R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (layerCoeff R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • monomialValue5 w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (layerCoeff R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (layerExponent_injective (Y := Y) i).hasSum_iff]
    · have hComp : (F i ∘ fun γ => layerExponent γ i) = fun γ =>
          (MvPowerSeries.coeff γ (layerCoeff R i) • monomialValue5 (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, layerExponent_apply, Option.elim_none, if_true, coeff_eq_apply, layerCoeff,
          monomialEval_layerExponent, smul_eq_mul]
        ring
      rw [hComp]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [layerExponent_apply, h]⟩ hα
      · rfl
  have hSum := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev evalPowerSeries at *
  rw [← hSum.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem weierstrass_division_analytic (hMajorant : normSeminormProps) (hMulMem : normSubmultiplicative) (hExistsRadius : normMonotone) (hClosure5 : evalHomomorphismProps) (hCompAux6 : analyticIffConvergent) (hRing : seriesUniqueOneVar)
    (hSumClosed : weierstrassDivision) : ModularFiniteness.F.weierstrassDivisionStmt := by
  intro Y _ P μ hP hOrder14 f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (hCompAux6 _ P).mp hP
  obtain ⟨fs, hfsSpec, hfe⟩ := (hCompAux6 _ f).mp hf
  obtain ⟨hk, hμ⟩ := axis_order_coeff_conditions hMulMem hExistsRadius hClosure5 hCompAux6 hRing P μ Ps hPs hPe hP hOrder14
  obtain ⟨h, hh, hR⟩ := hSumClosed Y Ps μ hPs hk hμ fs hfsSpec
  obtain ⟨ρ, hρ, hTripleMem⟩ := exists_common_radius hExistsRadius ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have hPsMem2 : Ps ∈ boundedSeries (fun _ => ρ) := by show weightedNorm2 _ _ < ⊤; simpa using hTripleMem ρ le_rfl 0
  have hfB : fs ∈ boundedSeries (fun _ => ρ) := by show weightedNorm2 _ _ < ⊤; simpa using hTripleMem ρ le_rfl 1
  have hhMem : h ∈ boundedSeries (fun _ => ρ) := by show weightedNorm2 _ _ < ⊤; simpa using hTripleMem ρ le_rfl 2
  set R := fs - h * Ps with hRDef
  have hProdMem : h * Ps ∈ boundedSeries (fun _ => ρ) := mul_mem_boundedSeries hMulMem hhMem hPsMem2
  have hRMem : R ∈ boundedSeries (fun _ => ρ) := sub_mem2 hMajorant hfB hProdMem
  refine ⟨ev h, fun i => ev (layerCoeff R i), analyticAt_eval4 hCompAux6 hh,
    fun i => analyticAt_eval4 hCompAux6 (convergent_of_const_radius hρ (layerCoeff_mem_boundedSeries hρ R hRMem i)), ?_⟩
  filter_upwards [hPe, hfe, eventually_norm_lt_nhds_zero (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 hwSmall hwNormLt
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans hwNormLt.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have hDecomp := ev_eq_layer_sum μ R hR w
    (fun i => (ev_props hClosure5 hy' (layerCoeff_mem_boundedSeries hρ R hRMem i) (layerCoeff_mem_boundedSeries hρ R hRMem i)).1)
  have hFsDecomp : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [hwSmall, hFsDecomp, (ev_props hClosure5 hy hRMem hProdMem).2.2.1, (ev_props hClosure5 hy hhMem hPsMem2).2.2.2.1, hDecomp, hw1]
  ring

theorem analyticAt_comp_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (hAdd2 : ∀ x y, L (x + y) = L x + L y) (hSmul14 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using hSmul14 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (analyticAt_of_map_add_map_smul2 L hAdd2 hSmul14 0)

theorem weightedNorm_slice_lt_top (hSmallSolution : normSliceDecomposition) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : weightedNorm2 (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    weightedNorm2 (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := hSmallSolution Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : weightedNorm2 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ weightedNorm2 (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => weightedNorm2 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact lt_top_of_mul_lt_top (lt_of_le_of_lt h1 hf) (wt_const_ne_zero hδ β)

theorem triangularWeight_inl {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    sumMultiIndex γ β (Sum.inl a) = γ a := by
  simp [sumMultiIndex, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem triangularWeight_inr {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    sumMultiIndex γ β (Sum.inr x) = β x := by
  simp [sumMultiIndex, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem sumEquiv_fst_apply {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem sumEquiv_snd_apply {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem lastExponent_apply {Y R Index12 : Type} (γ : Y ⊕ (R ⊕ Index12) →₀ ℕ) (j : Index12) :
    lastExponent γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [lastExponent, sumEquiv_snd_apply]

open Classical in
theorem slice_embedLeft {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (embedLeft (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, embedLeft, sumMultiIndex, coeff_eq_apply, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem weightedNorm_embedLeft (hSmallSolution : normSliceDecomposition) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : weightedNorm2 (fun _ => δ) (embedLeft (X := X) a) = weightedNorm2 (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := hSmallSolution Λ X (fun _ => δ) (fun _ => δ) (embedLeft (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [slice_embedLeft, wt]
  · intro b hb; simp [slice_embedLeft, hb, weightedNorm_zero2]

theorem mono_eq_monomialEval {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : ModularFiniteness.F.mono v α = monomialValue5 v α := by
  unfold ModularFiniteness.F.mono monomialValue5
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem mono_sum_elim {I Index12 : Type} [Fintype I] [Fintype Index12] (t : I → ℂ) (ν : Index12 → ℂ)
    (β : I ⊕ Index12 →₀ ℕ) :
    monomialValue5 (Sum.elim t ν) β = ModularFiniteness.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      ModularFiniteness.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [mono_eq_monomialEval, mono_eq_monomialEval]
  simp only [monomialValue5, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, sumEquiv_fst_apply, sumEquiv_snd_apply]

theorem ev_rightMonomial {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (monomialSeries (Λ := Λ) β) (Sum.elim l x) = monomialValue5 x β := by
  unfold monomialSeries
  rw [ev_monomial_one]
  simp [monomialValue5, Fintype.prod_sum_type, triangularWeight_inl, triangularWeight_inr]

theorem weightedNorm_rightMonomial {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    weightedNorm2 (fun _ => δ) (monomialSeries (Λ := Λ) β) < ⊤ := by
  unfold monomialSeries
  rw [weightedNorm_monomial]; exact lt_top_iff_ne_top.mpr (wt_ne_top _ _)

theorem equivMapDomain_symm_self {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem wt_const_equivMapDomain {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem weightedNorm_renameSeries {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : weightedNorm2 (fun _ => δ) (renameSeries e f) = weightedNorm2 (fun _ => δ) f := by
  unfold weightedNorm2
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, wt_const_equivMapDomain]
  simp only [coeff_eq_apply, renameSeries, equivMapDomain_symm_self]

def swapMiddleEquiv (Λ I R Index12 : Type) : (Λ ⊕ I) ⊕ (R ⊕ Index12) ≃ (Λ ⊕ R) ⊕ (I ⊕ Index12) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def joinNestedQuad {Λ R I Index12 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (Index12 → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ Index12) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def splitNestedTriple {Λ I Index12 : Type} (v : (Λ ⊕ I) ⊕ Index12 → ℂ) : (Λ → ℂ) × (I → ℂ) × (Index12 → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def coefficientNorm2 {Λ R I Index12 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (Index12 → ℂ)) : (Λ ⊕ I) ⊕ Index12 → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem monomial_relation_decomposition (hMajorant : normSeminormProps) (hMulMem : normSubmultiplicative) (hExistsRadius : normMonotone) (hClosure5 : evalHomomorphismProps) (hCompAux6 : analyticIffConvergent) (hSmallSolution : normSliceDecomposition)
    (hProdClosed : evalSliceCompat) (hTupleAux : AuxiliaryHypothesis) (hSiegel7 : MonomialReductionPrinciple) : ModularFiniteness.F.monomialRelationReduction := by
  intro Λ I Index12 _ _ _ ℓ lt hlt hAdd2 h0 κ
  classical
  obtain ⟨r, β, β', hββ', hReduction20⟩ := hSiegel7 (Λ ⊕ I) Index12 ℓ lt hlt hAdd2 h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have hPhiComp : AnalyticAt ℂ (fun v => Φ (splitNestedTriple v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := splitNestedTriple) (x := 0) hΦ
      (analyticAt_of_map_add_map_smul2 (splitNestedTriple (Λ := Λ) (I := I) (Index12 := Index12)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨phiPoly, hΦs, hPhiEv2⟩ := (hCompAux6 _ _).mp hPhiComp
  obtain ⟨psiPoly, hPsiMem2, hPsiDeg, radiusBase, hPsiCoeff, hRPos4, exponent, heval⟩ := hReduction20 phiPoly hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ Index12)) ℂ := renameSeries (swapMiddleEquiv Λ I (Fin r) Index12) psiPoly with hΨ
  have hPsiMem6 : Ψ ∈ convergentSeries _ := by
    obtain ⟨δ, hδ, hFamilyMem⟩ := exists_common_radius hExistsRadius (fun _ : Unit => psiPoly) (fun _ => hPsiMem2)
    exact convergent_of_const_radius hδ (by rw [hΨ, weightedNorm_renameSeries]; exact hFamilyMem δ le_rfl ())
  obtain ⟨A, U, hA, hU, hDecomp⟩ := hTupleAux (Λ ⊕ Fin r) (I ⊕ Index12) Ψ hPsiMem6
  obtain ⟨δ, hδ, hFamilyMem⟩ := exists_common_radius hExistsRadius
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact hPsiMem6
      · exact (hU b.1 b.2).1)
  have hPsiMem : Ψ ∈ boundedSeries (fun _ => δ) := hFamilyMem δ le_rfl none
  have hUMem : ∀ b ∈ A, U b ∈ boundedSeries (fun _ => δ) := fun b hb => hFamilyMem δ le_rfl (some ⟨b, hb⟩)
  have hSliceConv : ∀ b, slice Ψ b ∈ boundedSeries (fun _ => δ) := fun b => weightedNorm_slice_lt_top hSmallSolution hδ Ψ hPsiMem b
  have hSliceImageConv : ∀ b, embedLeft (X := I ⊕ Index12) (slice Ψ b) ∈ boundedSeries (fun _ => δ) := fun b => by
    show weightedNorm2 _ _ < ⊤; rw [weightedNorm_embedLeft hSmallSolution]; exact hSliceConv b
  have hMonomialConv : ∀ b : I ⊕ Index12 →₀ ℕ, monomialSeries (Λ := Λ ⊕ Fin r) b ∈ boundedSeries (fun _ => δ) :=
    fun b => weightedNorm_rightMonomial δ b
  have hTermConv : ∀ b ∈ A, embedLeft (X := I ⊕ Index12) (slice Ψ b) * monomialSeries b * U b ∈ boundedSeries (fun _ => δ) :=
    fun b hb => mul_mem_boundedSeries hMulMem (mul_mem_boundedSeries hMulMem (hSliceImageConv b) (hMonomialConv b)) (hUMem b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (joinNestedQuad w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨xPre, hxMem, rfl⟩ := hx
    obtain ⟨yPre, hyMem, rfl⟩ := hy
    obtain ⟨xIdx, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hxMem)
    obtain ⟨yIdx, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hyMem)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ Index12) →₀ ℕ, MvPowerSeries.coeff γ psiPoly ≠ 0 ∧
        lastExponent γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have hAb := hA b hb
      obtain ⟨nzIndex, hSliceNe⟩ : ∃ nzIndex, slice Ψ b nzIndex ≠ 0 := by
        by_contra hc; push Not at hc; exact hAb (funext hc)
      refine ⟨Finsupp.equivMapDomain (swapMiddleEquiv Λ I (Fin r) Index12).symm (sumMultiIndex nzIndex b), hSliceNe, ?_⟩
      ext j
      rw [lastExponent_apply, sumEquiv_snd_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact triangularWeight_inr nzIndex b (Sum.inr j)
    obtain ⟨preX, h1, e1⟩ := hnz xIdx hb1
    obtain ⟨preY, h2, e2⟩ := hnz yIdx hb2
    rw [← e1, ← e2] at hxy ⊢
    exact hPsiDeg preX preY h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨analyticAt_comp_linear (analyticAt_eval4 hCompAux6 (convergent_of_const_radius hδ (hSliceConv b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      analyticAt_comp_linear (analyticAt_eval4 hCompAux6 (hU b hb).1) joinNestedQuad
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : joinNestedQuad (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Index12 → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (joinNestedQuad 0) = 1
    rw [hc0, ev_at_zero]
    have h1 : MvPowerSeries.coeff (sumMultiIndex 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ Index12)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : sumMultiIndex (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ Index12 →₀ ℕ) = 0 := by simp [sumMultiIndex]
    rw [hs0] at h1
    rw [h1]; simp
  · have hTendsto2 : Tendsto (coefficientNorm2 (Λ := Λ) (R := Fin r) (I := I) (Index12 := Index12)) (𝓝 0) (𝓝 0) :=
      tendsto_zero_of_map_add_map_smul _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have hEventually := hTendsto2.eventually hPhiEv2
    have hε : 0 < min (min (radiusBase : ℝ) ((radiusBase : ℝ) ^ exponent)) (δ : ℝ) := by
      have : (0 : ℝ) < radiusBase := by exact_mod_cast hPsiCoeff
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [hEventually, eventually_norm_lt_nhds_zero (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Index12 → ℂ)) _ hε]
      with w hw1 hwSmall hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have hLNorm : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have hTNorm : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hNuNorm : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < radiusBase :=
      lt_of_lt_of_le hwSmall ((min_le_left _ _).trans (min_le_left _ _))
    have hNormLtPow : ‖(a, l, t, ν)‖ < (radiusBase : ℝ) ^ exponent :=
      lt_of_lt_of_le hwSmall ((min_le_left _ _).trans (min_le_right _ _))
    have hNormLtDelta : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le hwSmall (min_le_right _ _)
    have hEval := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans hTNorm) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans hNuNorm) hm1)
      (fun i => ((norm_le_pi_norm l i).trans hLNorm).trans hNormLtPow.le)
      (fun i => by rw [← mono_eq_monomialEval, ← mono_eq_monomialEval]; exact hrel i)
    have hCoordBound : ∀ k, ‖joinNestedQuad (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans hNormLtDelta.le
      · exact ((norm_le_pi_norm l i).trans hLNorm).trans hNormLtDelta.le
      · exact ((norm_le_pi_norm t i).trans hTNorm).trans hNormLtDelta.le
      · exact ((norm_le_pi_norm ν i).trans hNuNorm).trans hNormLtDelta.le
    have hEvPsi : ev Ψ (joinNestedQuad (a, l, t, ν)) = ev psiPoly (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, hProdClosed.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have hEvExpand : ev Ψ (joinNestedQuad (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        monomialValue5 (Sum.elim t ν) b * ev (U b) (joinNestedQuad (a, l, t, ν)) := by
      conv_lhs => rw [hDecomp]
      rw [ev_finset_sum hMajorant hClosure5 hCoordBound A (fun b => embedLeft (X := I ⊕ Index12) (slice Ψ b) * monomialSeries b * U b)
        hTermConv]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(ev_props hClosure5 hCoordBound (mul_mem_boundedSeries hMulMem (hSliceImageConv b) (hMonomialConv b)) (hUMem b hb)).2.2.2.1,
        (ev_props hClosure5 hCoordBound (hSliceImageConv b) (hMonomialConv b)).2.2.2.1]
      congr 2
      · exact hProdClosed.2.1 (Λ ⊕ Fin r) (I ⊕ Index12) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact ev_rightMonomial b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have hPhiEq : Φ (a, t, ν) = ev phiPoly (Sum.elim (Sum.elim a t) ν) := hw1
    rw [hPhiEq, ← hEval, ← hEvPsi, hEvExpand]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, mono_sum_elim]
    ring

end

end ModularFiniteness.B.AnalyticConsequences

namespace ModularFiniteness.B

theorem analytic_toolkit_assembly : ModularFiniteness.B.MainReduction := by
  intro hMajorant hMulMem hExistsRadius hComp19 hClosure5 hCompAux6 hRing hWeightBound26 hSmallSolution hSubst2 hProdClosed hUnit9 hInv8 hSumClosed hEval9 hDeriv8 hTupleAux hSiegel7
    hSecond7 hRest7
  exact ⟨AnalyticConsequences.weierstrass_division_analytic hMajorant hMulMem hExistsRadius hClosure5 hCompAux6 hRing hSumClosed,
    AnalyticConsequences.monomial_relation_decomposition hMajorant hMulMem hExistsRadius hClosure5 hCompAux6 hSmallSolution hProdClosed hTupleAux hSiegel7,
    AnalyticConsequences.truncated_expansion_bound hMajorant hExistsRadius hClosure5 hCompAux6 hWeightBound26 hSmallSolution hProdClosed, AnalyticConsequences.constant_rank_curve_analytic hSecond7, hRest7⟩

end ModularFiniteness.B
