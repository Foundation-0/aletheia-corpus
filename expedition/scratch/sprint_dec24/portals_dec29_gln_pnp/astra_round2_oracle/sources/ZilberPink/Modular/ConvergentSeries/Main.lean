import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.BAsm

open scoped NNReal ENNReal Topology
open Filter ZilberPinkModular.B

noncomputable section

theorem coeff_eq' {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem analyticAt_of_map_add_of_map_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := hadd, map_smul' := hsmul } : E →ₗ[ℂ] F)).analyticAt x

theorem tendsto_lin {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using hsmul 0 0
  have := (analyticAt_of_map_add_of_map_smul L hadd hsmul 0).continuousAt.tendsto
  rwa [h0] at this

theorem exists_le_all {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem convergentSeries_const_fam (hB1c : B1c) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ ConvergentSeries σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, wnorm (fun _ => δ') (F i) < ⊤ := by
  simp only [ConvergentSeries, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := exists_le_all (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' hδ' i => lt_of_le_of_lt
    (hB1c σ _ _ (fun j => hδ'.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem convergentSeries_of_const {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : wnorm (fun _ => δ) f < ⊤) : f ∈ ConvergentSeries σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem b2c (hB2a : B2a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • monoidMonomial y α) (ev f y) ∧
      ‖ev f y‖ ≤ (wnorm ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  hB2a σ ℂ (by simp) ρ y hy f hf g hg

theorem mem_add (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) : f + g ∈ Bρ ρ :=
  lt_of_le_of_lt (hB1a σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem mem_smul (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ Bρ ρ) : c • f ∈ Bρ ρ := by
  show wnorm ρ (c • f) < ⊤
  rw [(hB1a σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem sub_eq' {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem mem_sub (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) : f - g ∈ Bρ ρ := by
  rw [sub_eq']; exact mem_add hB1a hf (mem_smul hB1a _ hg)

theorem mem_mul (hB1b : B1b) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) : f * g ∈ Bρ ρ :=
  lt_of_le_of_lt (hB1b σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem mem_sum (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ Bρ ρ) : ∑ i ∈ s, F i ∈ Bρ ρ := by
  refine Finset.sum_induction F (fun g => g ∈ Bρ ρ) (fun a b ha hb => mem_add hB1a ha hb) ?_ h
  show wnorm ρ 0 < ⊤
  rw [wnorm_zero]; exact ENNReal.zero_lt_top

theorem ev_sub' (hB1a : B1a) (hB2a : B2a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [sub_eq', (b2c hB2a hy hf (mem_smul hB1a (-1) hg)).2.2.1, (b2c hB2a hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem ev_sum' (hB1a : B1a) (hB2a : B2a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ Bρ ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev evA; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (b2c hB2a hy (h a (Finset.mem_insert_self a s))
        (mem_sum hB1a s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem monomial_at_zero_eq_ite {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    monoidMonomial (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold monoidMonomial
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem ev_at_zero {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev evA
  rw [tsum_eq_single 0]
  · simp [monomial_at_zero_eq_ite]
  · intro b hb; simp [monomial_at_zero_eq_ite, hb]

theorem ev_monomial {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = monoidMonomial y α := by
  classical
  unfold ev evA
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem wnorm_monomial {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    wnorm ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold wnorm
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem analyticAt_ev_of_mem_convergentSeries (hB2' : B2') {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ ConvergentSeries σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (hB2' σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem ev_small {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem ennreal_nnnorm_le_of_norm_le_toReal {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem wt_ne_zero {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem wt_ne_top {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem lt_top_of_mul {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem germStatement_of_convergentStatement (hCR : CRc) : ZilberPinkModular.F.CRf := by
  intro M r h hh hmin hrk
  have hjac : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (jac h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [jac, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := hCR (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ hdet => by
      rw [hjac] at hdet
      filter_upwards [hmin k e₁ e₂ hdet] with x hx
      rw [hjac]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (jac h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank jac
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def splitRightAssocSum {Λ Nu I : Type} (v : Λ ⊕ (Nu ⊕ I) → ℂ) : (Λ → ℂ) × (Nu → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def fromW3 {Λ Nu I : Type} (w : (Λ → ℂ) × (Nu → ℂ) × (I → ℂ)) : Λ ⊕ (Nu ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem tendsto_fromW3 {Λ Nu I : Type} [Fintype Λ] [Fintype Nu] [Fintype I] :
    Tendsto (fromW3 (Λ := Λ) (Nu := Nu) (I := I)) (𝓝 0) (𝓝 0) :=
  tendsto_lin _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def exponentOnRightSummand {Nu I : Type} [Fintype Nu] [Fintype I] {n : ℕ} (α : I → Fin n) : Nu ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem exponentOnRightSummand_apply {Nu I : Type} [Fintype Nu] [Fintype I] {n : ℕ} (α : I → Fin n) (k : Nu ⊕ I) :
    exponentOnRightSummand α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def RightSummandIndexSet (Nu I : Type) [Fintype I] : Finset (Nu ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem ev_lowPart (Nu I : Type) [Fintype Nu] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (Nu ⊕ I) ℂ) (ν : Nu → ℂ) (t : I → ℂ) :
    ev (lowPart (RightSummandIndexSet Nu I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (exponentOnRightSummand α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have hemb : Function.Injective (exponentOnRightSummand (Nu := Nu) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [exponentOnRightSummand_apply, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : Nu ⊕ I →₀ ℕ, ∑ k ∈ RightSummandIndexSet Nu I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [RightSummandIndexSet, Finset.sum_map]
  unfold ev evA
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image exponentOnRightSummand)]
  · rw [Finset.sum_image (fun a _ b _ h => hemb h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have hcond : (∑ k ∈ RightSummandIndexSet Nu I, (exponentOnRightSummand α) k) < n ∧ ∀ k, k ∉ RightSummandIndexSet Nu I → (exponentOnRightSummand α) k = 0 := by
        refine ⟨by rw [hS]; simpa [exponentOnRightSummand_apply] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [RightSummandIndexSet]) hk
      simp only [coeff_eq', lowPart]
      rw [if_pos hcond]
      simp [monoidMonomial, Fintype.prod_sum_type, exponentOnRightSummand_apply, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [coeff_eq', lowPart]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ RightSummandIndexSet Nu I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [RightSummandIndexSet])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [exponentOnRightSummand_apply]; exact (hc.2 (Sum.inl j) (by simp [RightSummandIndexSet])).symm
        · rfl
    · simp

theorem wnorm_lowPart_le {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : wnorm ρ (lowPart S n f) ≤ wnorm ρ f := by
  unfold wnorm
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [coeff_eq', lowPart]
  split_ifs <;> simp

def gSer {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem taylor_expansion_uniform_of (hB1a : B1a) (hB1c : B1c) (hB2a : B2a) (hB2' : B2') (hB3a : B3a) (hB3b : B3b)
    (hB3d : B3d) : ZilberPinkModular.F.TaylorExpansionUniform := by
  intro Λ Nu I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (splitRightAssocSum v)) 0 :=
    AnalyticAt.comp (g := φ) (f := splitRightAssocSum) (x := 0) hφ
      (analyticAt_of_map_add_of_map_smul (splitRightAssocSum (Λ := Λ) (Nu := Nu) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, hfs, hfe⟩ := (hB2' _ _).mp hφ'
  obtain ⟨ρ₀, hρ₀, hρfin⟩ := convergentSeries_const_fam hB1c (fun _ : Unit => fs) (fun _ => hfs)
  have hW : wnorm (fun _ => ρ₀) fs < ⊤ := hρfin ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : Nu ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : wnorm (fun _ => ρ₀) fs =
      ∑' β : Nu ⊕ I →₀ ℕ, wnorm (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := hB3b Λ (Nu ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have hsl : ∀ β : Nu ⊕ I →₀ ℕ, wnorm (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : wnorm (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ wnorm (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => wnorm (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact lt_top_of_mul (lt_of_le_of_lt h1 hW) (wt_ne_zero hρ₀ β)
  set W₀ : ℝ := (wnorm (fun _ => ρ₀) fs).toReal with hW₀
  set Cc : ℝ := ∑ α : I → Fin n', (wnorm (fun _ : Λ => ρ₀) (slice fs (exponentOnRightSummand (Nu := Nu) α))).toReal
    with hCc
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨Cc + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (exponentOnRightSummand (Nu := Nu) α)),
    fun α => analyticAt_ev_of_mem_convergentSeries hB2' (convergentSeries_of_const hρ₀ (hsl _)), ?_⟩
  have hev : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Nu → ℂ) × (I → ℂ)), φ w = ev fs (fromW3 w) :=
    tendsto_fromW3.eventually hfe
  filter_upwards [hev, ev_small (E := (Λ → ℂ) × (Nu → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast hρ₀)] with w hw hsm
  rcases w with ⟨lam, ν, t⟩
  have hlamN : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) hsm
  have hνN : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) hsm
  have htN : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) hsm
  have hlam : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans hlamN.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans hνN.le
    · exact (norm_le_pi_norm t i).trans htN.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (exponentOnRightSummand (Nu := Nu) α)) lam‖ ≤ Cc := by
    intro α
    refine ((b2c hB2a (ρ := fun _ => ρ₀) hlam (hsl (exponentOnRightSummand α)) (hsl (exponentOnRightSummand α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (wnorm (fun _ : Λ => ρ₀) (slice fs (exponentOnRightSummand (Nu := Nu) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (Nu ⊕ I) ℂ := gSer fs lam with hg
  have hgle : wnorm (fun _ => ρ₀) g ≤ wnorm (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold wnorm
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact ennreal_nnnorm_le_of_norm_le_toReal (hsl β).ne
      (b2c hB2a (ρ := fun _ => ρ₀) hlam (hsl β) (hsl β)).2.1
  have hgfin : wnorm (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt hgle hW
  have hDerivationWord_sum : wnorm (Sum.elim (fun _ : Λ => ρ₀) (fun _ : Nu ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have hgev : ev g (Sum.elim ν t) = ev fs (fromW3 (lam, ν, t)) :=
    (hB3d.1 Λ (Nu ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs hDerivationWord_sum lam (Sum.elim ν t) hlam hx).tsum_eq
  have hlow : lowPart (RightSummandIndexSet Nu I) n' g ∈ Bρ (fun _ => ρ₀) :=
    lt_of_le_of_lt (wnorm_lowPart_le _ _ _ _) hgfin
  have hsub := ev_sub' hB1a hB2a hx (show g ∈ Bρ (fun _ => ρ₀) from hgfin) hlow
  have hlp := ev_lowPart Nu I n' g ν t
  have hB := hB3a (Nu ⊕ I) (RightSummandIndexSet Nu I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) hρ₀
    (by exact_mod_cast htN.le) (by exact_mod_cast hνN.le) hgfin
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [RightSummandIndexSet])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [RightSummandIndexSet]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (exponentOnRightSummand (Nu := Nu) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - lowPart (RightSummandIndexSet Nu I) n' g) (Sum.elim ν t) := by
    rw [hsub, hlp, hgev, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have hWg : (wnorm (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne hgle
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have hr2 : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right hWg hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg hW0 (mul_nonneg (pow_nonneg hq n') hr2),
    mul_nonneg hW0 (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg hCc0 (add_nonneg (pow_nonneg hr1 n') hr2),
    mul_nonneg hW0 (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg hW0 (mul_nonneg hq hr2)]

def ptO {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def eNone {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def qSer {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (eNone k)

theorem eNone_inj {Y : Type} : Function.Injective (eNone (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [eNone] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem monomial_ptO_eq {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    monoidMonomial (ptO (Y := Y) u) (eNone k) = u ^ (k ()) := by
  simp [monoidMonomial, Fintype.prod_option, ptO, eNone, Finsupp.single_apply]

theorem monomial_unit_eq_pow (v : Unit → ℂ) (k : Unit →₀ ℕ) : monoidMonomial v k = v () ^ (k ()) := by
  simp [monoidMonomial]

theorem ev_q {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (ptO u) = ev (qSer P) (fun _ => u) := by
  unfold ev evA
  rw [← (eNone_inj (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • monoidMonomial (ptO u) α)]
  · refine tsum_congr fun k => ?_
    simp only [coeff_eq', qSer, monomial_ptO_eq, monomial_unit_eq_pow]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : monoidMonomial (ptO u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold monoidMonomial
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [ptO, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [eNone]
    · simp [eNone, hz y]

theorem wt_eNone {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (eNone k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, eNone, Finsupp.single_apply]

theorem wnorm_qSer_le {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    wnorm (fun _ => ρ) (qSer P) ≤ wnorm (fun _ => ρ) P := by
  unfold wnorm
  have := ENNReal.tsum_comp_le_tsum_of_injective (eNone_inj (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [wt_eNone] at this
  exact this

theorem coeff_of_order (hB1b : B1b) (hB1c : B1c) (hB2a : B2a) (hB2' : B2') (hConvergentSeriesIdentity : ConvergentSeriesIdentity)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ ConvergentSeries (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (hord : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have hlin : Tendsto (ptO (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendsto_lin _ (fun x y => by funext o; rcases o with _ | y <;> simp [ptO])
      (fun c x => by funext o; rcases o with _ | y <;> simp [ptO])
  have hPu : AnalyticAt ℂ (fun u : ℂ => P (ptO u)) 0 :=
    AnalyticAt.comp (g := P) (f := ptO) (x := 0)
      (by have h0 : ptO (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (analyticAt_of_map_add_of_map_smul _ (fun x y => by funext o; rcases o with _ | y <;> simp [ptO])
        (fun c x => by funext o; rcases o with _ | y <;> simp [ptO]) 0)
  obtain ⟨g, hg, hg0, hge⟩ := (hPu.analyticOrderAt_eq_natCast).mp hord
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendsto_lin _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (analyticAt_of_map_add_of_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, hgte⟩ := (hB2' Unit _).mp hG
  obtain ⟨ρ₁, hρ₁, hρ₁fin⟩ := convergentSeries_const_fam hB1c (fun _ : Unit => gt) (fun _ => hgt)
  have hgtB : gt ∈ Bρ (fun _ : Unit => ρ₁) := hρ₁fin ρ₁ le_rfl ()
  set Xμ : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with hXμ
  have hXB : Xμ ∈ Bρ (fun _ : Unit => ρ₁) := by
    show wnorm _ Xμ < ⊤
    rw [hXμ, wnorm_monomial]; exact lt_top_iff_ne_top.mpr (wt_ne_top _ _)
  have hprodB := mem_mul hB1b hXB hgtB
  have hq : qSer Ps ∈ ConvergentSeries Unit := by
    obtain ⟨ρ₂, hρ₂, hρ₂fin⟩ := convergentSeries_const_fam hB1c (fun _ : Unit => Ps) (fun _ => hPs)
    exact convergentSeries_of_const hρ₂ (lt_of_le_of_lt (wnorm_qSer_le ρ₂ Ps) (hρ₂fin ρ₂ le_rfl ()))
  have heq : qSer Ps = Xμ * gt := by
    refine hConvergentSeriesIdentity _ hq _ (convergentSeries_of_const hρ₁ hprodB) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (ptO (v ())) = ev Ps (ptO (v ())) :=
      (hlin.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (ptO (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually hge
    filter_upwards [h1, h2, hgte, ev_small (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast hρ₁)]
      with v hv1 hv2 hv3 hv4
    have hvv : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans hv4.le
    rw [(b2c hB2a hy hXB hgtB).2.2.2.1, hXμ, ev_monomial, monomial_unit_eq_pow, ← hvv, ← ev_q, ← hv1, hv2]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [hvv, ← hv3]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (Xμ * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (eNone (Finsupp.single () k))
    simp [eNone]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, hXμ, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, hXμ, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← ev_at_zero, ← hgte.self_of_nhds]
    exact hg0

def optionExponent {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem optionExponent_apply {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    optionExponent γ i o = o.elim i fun y => γ y := rfl

def CoeffSeriesInFirstVar {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (optionExponent γ i)

theorem optionExponent_injective {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => optionExponent γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [optionExponent_apply] using DFunLike.congr_fun h (some y)

theorem wt_optionExponent {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (optionExponent γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, optionExponent_apply]

theorem monomial_extO_eq_pow_mul {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    monoidMonomial w (optionExponent γ i) = w none ^ i * monoidMonomial (fun y => w (some y)) γ := by
  simp [monoidMonomial, Fintype.prod_option, optionExponent_apply]

theorem coeffSeriesInFirstVar_mem {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ Bρ (fun _ => ρ)) (i : ℕ) : CoeffSeriesInFirstVar R i ∈ Bρ (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * wnorm (fun _ => ρ) (CoeffSeriesInFirstVar R i) ≤ wnorm (fun _ => ρ) R := by
    unfold wnorm
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (optionExponent_injective (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [wt_optionExponent] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [coeff_eq', CoeffSeriesInFirstVar]; ring
  have h2 : wnorm (fun _ => ρ) (CoeffSeriesInFirstVar R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact lt_top_of_mul h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem ev_decomp {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (CoeffSeriesInFirstVar R i) • monoidMonomial (fun y => w (some y)) γ)
      (ev (CoeffSeriesInFirstVar R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (CoeffSeriesInFirstVar R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • monoidMonomial w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (CoeffSeriesInFirstVar R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (optionExponent_injective (Y := Y) i).hasSum_iff]
    · have hfun : (F i ∘ fun γ => optionExponent γ i) = fun γ =>
          (MvPowerSeries.coeff γ (CoeffSeriesInFirstVar R i) • monoidMonomial (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, optionExponent_apply, Option.elim_none, if_true, coeff_eq', CoeffSeriesInFirstVar,
          monomial_extO_eq_pow_mul, smul_eq_mul]
        ring
      rw [hfun]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [optionExponent_apply, h]⟩ hα
      · rfl
  have hall := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev evA at *
  rw [← hall.tsum_eq]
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

theorem weierstrass_division_of (hB1a : B1a) (hB1b : B1b) (hB1c : B1c) (hB2a : B2a) (hB2' : B2') (hConvergentSeriesIdentity : ConvergentSeriesIdentity)
    (hB5b : B5b) : ZilberPinkModular.F.WeierstrassDivision := by
  intro Y _ P μ hP hord f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (hB2' _ P).mp hP
  obtain ⟨fs, hfs, hfe⟩ := (hB2' _ f).mp hf
  obtain ⟨hk, hμ⟩ := coeff_of_order hB1b hB1c hB2a hB2' hConvergentSeriesIdentity P μ Ps hPs hPe hP hord
  obtain ⟨h, hh, hR⟩ := hB5b Y Ps μ hPs hk hμ fs hfs
  obtain ⟨ρ, hρ, hρfin⟩ := convergentSeries_const_fam hB1c ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have hPB : Ps ∈ Bρ (fun _ => ρ) := by show wnorm _ _ < ⊤; simpa using hρfin ρ le_rfl 0
  have hfB : fs ∈ Bρ (fun _ => ρ) := by show wnorm _ _ < ⊤; simpa using hρfin ρ le_rfl 1
  have hhB : h ∈ Bρ (fun _ => ρ) := by show wnorm _ _ < ⊤; simpa using hρfin ρ le_rfl 2
  set R := fs - h * Ps with hRdef
  have hhP : h * Ps ∈ Bρ (fun _ => ρ) := mem_mul hB1b hhB hPB
  have hRB : R ∈ Bρ (fun _ => ρ) := mem_sub hB1a hfB hhP
  refine ⟨ev h, fun i => ev (CoeffSeriesInFirstVar R i), analyticAt_ev_of_mem_convergentSeries hB2' hh,
    fun i => analyticAt_ev_of_mem_convergentSeries hB2' (convergentSeries_of_const hρ (coeffSeriesInFirstVar_mem hρ R hRB i)), ?_⟩
  filter_upwards [hPe, hfe, ev_small (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 hw2 hw3
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans hw3.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have hdec := ev_decomp μ R hR w
    (fun i => (b2c hB2a hy' (coeffSeriesInFirstVar_mem hρ R hRB i) (coeffSeriesInFirstVar_mem hρ R hRB i)).1)
  have hfs' : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [hw2, hfs', (b2c hB2a hy hRB hhP).2.2.1, (b2c hB2a hy hhB hPB).2.2.2.1, hdec, hw1]
  ring

theorem analyticAt_comp_of_map_add_of_map_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using hsmul 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (analyticAt_of_map_add_of_map_smul L hadd hsmul 0)

theorem slice_fin (hB3b : B3b) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : wnorm (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    wnorm (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := hB3b Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : wnorm (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ wnorm (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => wnorm (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact lt_top_of_mul (lt_of_le_of_lt h1 hf) (wt_ne_zero hδ β)

theorem sumExp_inl {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    sumExp γ β (Sum.inl a) = γ a := by
  simp [sumExp, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem sumExp_inr {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    sumExp γ β (Sum.inr x) = β x := by
  simp [sumExp, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem E_fst {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem E_snd {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem nuPart_apply {Y R Nu : Type} (γ : Y ⊕ (R ⊕ Nu) →₀ ℕ) (j : Nu) :
    nuPart γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [nuPart, E_snd]

open Classical in
theorem slice_includeLeftSeries {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (includeLeftSeries (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, includeLeftSeries, sumExp, coeff_eq', Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem wnorm_includeLeftSeries (hB3b : B3b) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : wnorm (fun _ => δ) (includeLeftSeries (X := X) a) = wnorm (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := hB3b Λ X (fun _ => δ) (fun _ => δ) (includeLeftSeries (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [slice_includeLeftSeries, wt]
  · intro b hb; simp [slice_includeLeftSeries, hb, wnorm_zero]

theorem mono_eq_monomial {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : ZilberPinkModular.F.mono v α = monoidMonomial v α := by
  unfold ZilberPinkModular.F.mono monoidMonomial
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem monomial_sumElim_eq_mul {I Nu : Type} [Fintype I] [Fintype Nu] (t : I → ℂ) (ν : Nu → ℂ)
    (β : I ⊕ Nu →₀ ℕ) :
    monoidMonomial (Sum.elim t ν) β = ZilberPinkModular.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      ZilberPinkModular.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [mono_eq_monomial, mono_eq_monomial]
  simp only [monoidMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, E_fst, E_snd]

theorem ev_rightMonomial {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (rightMonomial (Λ := Λ) β) (Sum.elim l x) = monoidMonomial x β := by
  unfold rightMonomial
  rw [ev_monomial]
  simp [monoidMonomial, Fintype.prod_sum_type, sumExp_inl, sumExp_inr]

theorem wnorm_rightMonomial {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    wnorm (fun _ => δ) (rightMonomial (Λ := Λ) β) < ⊤ := by
  unfold rightMonomial
  rw [wnorm_monomial]; exact lt_top_iff_ne_top.mpr (wt_ne_top _ _)

theorem equivMapDomain_symm_equivMapDomain {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem wt_equivMapDomain {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem weightedNorm_rename_equiv {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : wnorm (fun _ => δ) (renameSeriesEquiv e f) = wnorm (fun _ => δ) f := by
  unfold wnorm
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, wt_equivMapDomain]
  simp only [coeff_eq', renameSeriesEquiv, equivMapDomain_symm_equivMapDomain]

def sumSumInterchangeEquiv (Λ I R Nu : Type) : (Λ ⊕ I) ⊕ (R ⊕ Nu) ≃ (Λ ⊕ R) ⊕ (I ⊕ Nu) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def sumCoordinates {Λ R I Nu : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (Nu → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ Nu) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def splitLeftAssocSum {Λ I Nu : Type} (v : (Λ ⊕ I) ⊕ Nu → ℂ) : (Λ → ℂ) × (I → ℂ) × (Nu → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def L1 {Λ R I Nu : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (Nu → ℂ)) : (Λ ⊕ I) ⊕ Nu → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem monomial_preparation_of (hB1a : B1a) (hB1b : B1b) (hB1c : B1c) (hB2a : B2a) (hB2' : B2') (hB3b : B3b)
    (hB3d : B3d) (hB7 : B7) (hB8 : B8) : ZilberPinkModular.F.MonomialPreparation := by
  intro Λ I Nu _ _ _ ℓ lt hlt hadd h0 κ
  classical
  obtain ⟨r, β, β', hββ', hΦ8⟩ := hB8 (Λ ⊕ I) Nu ℓ lt hlt hadd h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have hΦ' : AnalyticAt ℂ (fun v => Φ (splitLeftAssocSum v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := splitLeftAssocSum) (x := 0) hΦ
      (analyticAt_of_map_add_of_map_smul (splitLeftAssocSum (Λ := Λ) (I := I) (Nu := Nu)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨Φs, hΦs, hΦe⟩ := (hB2' _ _).mp hΦ'
  obtain ⟨Φo, hΦo, hinj8, ρ8, hρ8, hρ81, C8, heval⟩ := hΦ8 Φs hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ Nu)) ℂ := renameSeriesEquiv (sumSumInterchangeEquiv Λ I (Fin r) Nu) Φo with hΨ
  have hΨo : Ψ ∈ ConvergentSeries _ := by
    obtain ⟨δ, hδ, hδfin⟩ := convergentSeries_const_fam hB1c (fun _ : Unit => Φo) (fun _ => hΦo)
    exact convergentSeries_of_const hδ (by rw [hΨ, weightedNorm_rename_equiv]; exact hδfin δ le_rfl ())
  obtain ⟨A, U, hA, hU, hdec⟩ := hB7 (Λ ⊕ Fin r) (I ⊕ Nu) Ψ hΨo
  obtain ⟨δ, hδ, hδfin⟩ := convergentSeries_const_fam hB1c
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact hΨo
      · exact (hU b.1 b.2).1)
  have hΨB : Ψ ∈ Bρ (fun _ => δ) := hδfin δ le_rfl none
  have hUB : ∀ b ∈ A, U b ∈ Bρ (fun _ => δ) := fun b hb => hδfin δ le_rfl (some ⟨b, hb⟩)
  have hslB : ∀ b, slice Ψ b ∈ Bρ (fun _ => δ) := fun b => slice_fin hB3b hδ Ψ hΨB b
  have hinclB : ∀ b, includeLeftSeries (X := I ⊕ Nu) (slice Ψ b) ∈ Bρ (fun _ => δ) := fun b => by
    show wnorm _ _ < ⊤; rw [wnorm_includeLeftSeries hB3b]; exact hslB b
  have hmonoB : ∀ b : I ⊕ Nu →₀ ℕ, rightMonomial (Λ := Λ ⊕ Fin r) b ∈ Bρ (fun _ => δ) :=
    fun b => wnorm_rightMonomial δ b
  have htermB : ∀ b ∈ A, includeLeftSeries (X := I ⊕ Nu) (slice Ψ b) * rightMonomial b * U b ∈ Bρ (fun _ => δ) :=
    fun b hb => mem_mul hB1b (mem_mul hB1b (hinclB b) (hmonoB b)) (hUB b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (sumCoordinates w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨q1, hq1, rfl⟩ := hx
    obtain ⟨q2, hq2, rfl⟩ := hy
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq1)
    obtain ⟨b2, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq2)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ Nu) →₀ ℕ, MvPowerSeries.coeff γ Φo ≠ 0 ∧
        nuPart γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have hne := hA b hb
      obtain ⟨γ0, hγ0⟩ : ∃ γ0, slice Ψ b γ0 ≠ 0 := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      refine ⟨Finsupp.equivMapDomain (sumSumInterchangeEquiv Λ I (Fin r) Nu).symm (sumExp γ0 b), hγ0, ?_⟩
      ext j
      rw [nuPart_apply, E_snd, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact sumExp_inr γ0 b (Sum.inr j)
    obtain ⟨γ1, h1, e1⟩ := hnz b1 hb1
    obtain ⟨γ2, h2, e2⟩ := hnz b2 hb2
    rw [← e1, ← e2] at hxy ⊢
    exact hinj8 γ1 γ2 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨analyticAt_comp_of_map_add_of_map_smul (analyticAt_ev_of_mem_convergentSeries hB2' (convergentSeries_of_const hδ (hslB b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      analyticAt_comp_of_map_add_of_map_smul (analyticAt_ev_of_mem_convergentSeries hB2' (hU b hb).1) sumCoordinates
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : sumCoordinates (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Nu → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (sumCoordinates 0) = 1
    rw [hc0, ev_at_zero]
    have h1 : MvPowerSeries.coeff (sumExp 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ Nu)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : sumExp (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ Nu →₀ ℕ) = 0 := by simp [sumExp]
    rw [hs0] at h1
    rw [h1]; simp
  · have hL1 : Tendsto (L1 (Λ := Λ) (R := Fin r) (I := I) (Nu := Nu)) (𝓝 0) (𝓝 0) :=
      tendsto_lin _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have hev1 := hL1.eventually hΦe
    have hε : 0 < min (min (ρ8 : ℝ) ((ρ8 : ℝ) ^ C8)) (δ : ℝ) := by
      have : (0 : ℝ) < ρ8 := by exact_mod_cast hρ8
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [hev1, ev_small (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Nu → ℂ)) _ hε]
      with w hw1 hw2 hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have n2 : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have n3 : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have n4 : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < ρ8 :=
      lt_of_lt_of_le hw2 ((min_le_left _ _).trans (min_le_left _ _))
    have hm2 : ‖(a, l, t, ν)‖ < (ρ8 : ℝ) ^ C8 :=
      lt_of_lt_of_le hw2 ((min_le_left _ _).trans (min_le_right _ _))
    have hm3 : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le hw2 (min_le_right _ _)
    have h8 := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans n3) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans n4) hm1)
      (fun i => ((norm_le_pi_norm l i).trans n2).trans hm2.le)
      (fun i => by rw [← mono_eq_monomial, ← mono_eq_monomial]; exact hrel i)
    have hcrd : ∀ k, ‖sumCoordinates (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans hm3.le
      · exact ((norm_le_pi_norm l i).trans n2).trans hm3.le
      · exact ((norm_le_pi_norm t i).trans n3).trans hm3.le
      · exact ((norm_le_pi_norm ν i).trans n4).trans hm3.le
    have hΨev : ev Ψ (sumCoordinates (a, l, t, ν)) = ev Φo (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, hB3d.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have hsumev : ev Ψ (sumCoordinates (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        monoidMonomial (Sum.elim t ν) b * ev (U b) (sumCoordinates (a, l, t, ν)) := by
      conv_lhs => rw [hdec]
      rw [ev_sum' hB1a hB2a hcrd A (fun b => includeLeftSeries (X := I ⊕ Nu) (slice Ψ b) * rightMonomial b * U b)
        htermB]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(b2c hB2a hcrd (mem_mul hB1b (hinclB b) (hmonoB b)) (hUB b hb)).2.2.2.1,
        (b2c hB2a hcrd (hinclB b) (hmonoB b)).2.2.2.1]
      congr 2
      · exact hB3d.2.1 (Λ ⊕ Fin r) (I ⊕ Nu) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact ev_rightMonomial b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have hw1' : Φ (a, t, ν) = ev Φs (Sum.elim (Sum.elim a t) ν) := hw1
    rw [hw1', ← h8, ← hΨev, hsumev]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, monomial_sumElim_eq_mul]
    ring

end

end ZilberPinkModular.B.BAsm

namespace ZilberPinkModular.B

theorem main_implication_holds : ZilberPinkModular.B.ConvergentSeriesImplications := by
  intro hB1a hB1b hB1c _hB1d hB2a hB2' hConvergentSeriesIdentity hB3a hB3b _hB3c hB3d _hB4 _hB5a hB5b _hB6a _hB6b hB7 hB8
    hCRc hCommonPrimesBound
  exact ⟨BAsm.weierstrass_division_of hB1a hB1b hB1c hB2a hB2' hConvergentSeriesIdentity hB5b,
    BAsm.monomial_preparation_of hB1a hB1b hB1c hB2a hB2' hB3b hB3d hB7 hB8,
    BAsm.taylor_expansion_uniform_of hB1a hB1c hB2a hB2' hB3a hB3b hB3d, BAsm.germStatement_of_convergentStatement hCRc, hCommonPrimesBound⟩

end ZilberPinkModular.B
