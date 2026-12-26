import Conjectures.KoiranRealTau.FiniteDiff

/-!
# Encoding finite differences as the difference of two products
-/

namespace KoiranRealTau

open Finset Filter Topology Complex

noncomputable section

/-- The real function `1 / (1 + exp (exp s))`. -/
def gr (s : ℝ) : ℝ := (1 + Real.exp (Real.exp s))⁻¹

lemma g_ofReal (s : ℝ) : g (s : ℂ) = (gr s : ℂ) := by
  rw [g, D_real, gr, ofReal_inv]

/-- The step of the finite differences. -/
def hstep (M : ℕ) : ℝ := Real.log (1 + 1 / (M : ℝ))

lemma hstep_def (M : ℕ) : hstep M = Real.log (1 + 1 / (M : ℝ)) := rfl

/-- The real finite difference. -/
def SgR (n M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), (cw n i : ℝ) * gr (t + i * hstep M)

lemma Sg_eq (n : ℕ) (t h : ℝ) :
    Sg n t h = ((∑ i ∈ range (n + 1), (cw n i : ℝ) * gr (t + i * h) : ℝ) : ℂ) := by
  rw [Sg, ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ofReal_mul, ofReal_intCast, g_ofReal]

/-- The first product. -/
def Pf (n M L : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range (n + 1), (1 + x ^ aE n M L i)

/-- The second product. -/
def Qf (n M L : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range (n + 1), (1 + x ^ bE n M L i)

/-- The point at which the encoding is evaluated. -/
def κ (n M L : ℕ) (t : ℝ) : ℝ := Real.exp t / (L * (M : ℝ) ^ n)

/-- The evaluation point. -/
def xL (n M L : ℕ) (t : ℝ) : ℝ := Real.exp (-κ n M L t)

lemma term_tendsto (Y c : ℝ) (hY : 0 < Y) :
    Tendsto (fun κ : ℝ => -κ⁻¹ * (Real.log (1 + Y * Real.exp (-(κ * c))) - Real.log (1 + Y)))
      (𝓝[>] 0) (𝓝 (c * (Y / (1 + Y)))) := by
  have h1 : HasDerivAt (fun κ : ℝ => 1 + Y * Real.exp (-(κ * c))) (Y * (-c)) 0 := by
    have : HasDerivAt (fun κ : ℝ => -(κ * c)) (-c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).fun_neg
    have := (this.exp.const_mul Y).const_add 1
    simpa using this
  have h2 : HasDerivAt (fun κ : ℝ => Real.log (1 + Y * Real.exp (-(κ * c))))
      (Y * (-c) / (1 + Y)) 0 := by
    have := h1.log (by simp; positivity)
    simpa using this
  have h3 := h2.tendsto_slope_zero_right
  have h4 := h3.neg
  refine h4.congr' ?_ |>.trans_eq ?_
  · filter_upwards with κ
    simp [smul_eq_mul]
  · field_simp

lemma exp_neg_div (u : ℝ) : Real.exp (-u) / (1 + Real.exp (-u)) = (1 + Real.exp u)⁻¹ := by
  rw [Real.exp_neg]
  have : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp
  ring

lemma kappa_pos {L : ℕ} (hL : 0 < L) (n M : ℕ) (hM : 1 ≤ M) (t : ℝ) : 0 < κ n M L t := by
  unfold κ; positivity

lemma kappa_tendsto (n M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    Tendsto (fun L : ℕ => κ n M L t) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun L : ℕ => (Real.exp t / (M : ℝ) ^ n) * ((L : ℝ))⁻¹) atTop (𝓝 _) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at h
    refine h.congr fun L => ?_
    unfold κ; field_simp
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact kappa_pos hL n M hM t

lemma exp_hM_pow (M : ℕ) (hM : 1 ≤ M) (i : ℕ) :
    Real.exp (i * hstep M) = (1 + 1 / (M : ℝ)) ^ i := by
  have : (0 : ℝ) < 1 + 1 / (M : ℝ) := by positivity
  rw [hstep_def, Real.exp_nat_mul, Real.exp_log this]

lemma Dd_div (n M i : ℕ) (hi : i ≤ n) (hM : 1 ≤ M) :
    (Dd n M i : ℝ) / (M : ℝ) ^ n = (1 + 1 / (M : ℝ)) ^ i := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  unfold Dd
  push_cast
  have : (M : ℝ) ^ n = (M : ℝ) ^ (n - i) * (M : ℝ) ^ i := by rw [← pow_add]; congr 1; omega
  rw [this, one_add_div hM0, div_pow, mul_div_mul_left _ _ (by positivity)]

/-- The exponential of the negated scaled exponent. -/
lemma xL_pow_bE (n M L : ℕ) (hM : 1 ≤ M) (hL : 0 < L) (t : ℝ) {i : ℕ} (hi : i ≤ n) :
    xL n M L t ^ bE n M L i = Real.exp (-Real.exp (t + i * hstep M)) := by
  unfold xL
  rw [← Real.exp_nat_mul]
  congr 1
  rw [Real.exp_add, exp_hM_pow M hM, ← Dd_div n M i hi hM]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  unfold κ bE
  push_cast
  field_simp

lemma xL_pow_aE (n M L : ℕ) (hM : 1 ≤ M) (hL : 2 ^ (n + 1) < L) (t : ℝ) {i : ℕ} (hi : i ≤ n) :
    xL n M L t ^ aE n M L i =
      Real.exp (-Real.exp (t + i * hstep M)) * Real.exp (-(κ n M L t * (cw n i : ℝ))) := by
  have hL' : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hL
  have hc : (aE n M L i : ℝ) = (bE n M L i : ℝ) + (cw n i : ℝ) := by
    have : (aE n M L i : ℤ) = (bE n M L i : ℤ) + cw n i := by
      rw [aE_cast hL hM]; simp [bE]
    exact_mod_cast this
  have := xL_pow_bE n M L hM hL' t hi
  unfold xL at *
  rw [← Real.exp_nat_mul] at this ⊢
  rw [← this, ← Real.exp_add, hc]
  congr 1
  ring

lemma Pf_pos (n M L : ℕ) {x : ℝ} (hx : 0 < x) : 0 < Pf n M L x :=
  prod_pos fun i _ => by positivity

lemma Qf_pos (n M L : ℕ) {x : ℝ} (hx : 0 < x) : 0 < Qf n M L x :=
  prod_pos fun i _ => by positivity

theorem sign_limit (n M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    Tendsto (fun L : ℕ => -(κ n M L t)⁻¹ *
      (Real.log (Pf n M L (xL n M L t)) - Real.log (Qf n M L (xL n M L t))))
      atTop (𝓝 (SgR n M t)) := by
  set Φ : ℕ → ℝ → ℝ := fun i κ' => -κ'⁻¹ * (Real.log (1 + Real.exp (-Real.exp (t + i * hstep M)) *
      Real.exp (-(κ' * (cw n i : ℝ)))) - Real.log (1 + Real.exp (-Real.exp (t + i * hstep M))))
    with hΦ
  have hlim : Tendsto (fun L : ℕ => ∑ i ∈ range (n + 1), Φ i (κ n M L t)) atTop
      (𝓝 (SgR n M t)) := by
    have : ∀ i ∈ range (n + 1), Tendsto (fun L : ℕ => Φ i (κ n M L t)) atTop
        (𝓝 ((cw n i : ℝ) * gr (t + i * hstep M))) := by
      intro i _
      have h1 := term_tendsto (Real.exp (-Real.exp (t + i * hstep M))) (cw n i : ℝ) (Real.exp_pos _)
      have h2 : (cw n i : ℝ) * (Real.exp (-Real.exp (t + i * hstep M)) /
          (1 + Real.exp (-Real.exp (t + i * hstep M)))) = (cw n i : ℝ) * gr (t + i * hstep M) := by
        rw [exp_neg_div]; rfl
      rw [h2] at h1
      exact h1.comp (kappa_tendsto n M hM t)
    exact tendsto_finsetSum _ this
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 ^ (n + 1))] with L hL
  have hL' : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hL
  have hx : 0 < xL n M L t := Real.exp_pos _
  rw [Pf, Qf, Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity),
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [hΦ]
  dsimp only
  rw [xL_pow_aE n M L hM hL t hi', xL_pow_bE n M L hM hL' t hi']

/-- The difference of the two products. -/
def Ff (n M L : ℕ) (x : ℝ) : ℝ := Pf n M L x - Qf n M L x

lemma Ff_continuous (n M L : ℕ) : Continuous (Ff n M L) := by
  unfold Ff Pf Qf
  fun_prop

lemma sign_eventually (n M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    (0 < SgR n M t → ∀ᶠ L : ℕ in atTop, Ff n M L (xL n M L t) < 0) ∧
    (SgR n M t < 0 → ∀ᶠ L : ℕ in atTop, 0 < Ff n M L (xL n M L t)) := by
  have hlim := sign_limit n M hM t
  have hκ : ∀ᶠ L : ℕ in atTop, 0 < κ n M L t := by
    filter_upwards [eventually_gt_atTop 0] with L hL using kappa_pos hL n M hM t
  have hcmp : ∀ L : ℕ, 0 < xL n M L t → ∀ (a b : ℝ), 0 < a → 0 < b →
      (Real.log a < Real.log b ↔ a < b) := fun L _ a b ha hb => Real.log_lt_log_iff ha hb
  constructor
  · intro hpos
    filter_upwards [hlim.eventually (lt_mem_nhds hpos), hκ] with L hL hκ'
    have hx : 0 < xL n M L t := Real.exp_pos _
    have h1 : Real.log (Pf n M L (xL n M L t)) - Real.log (Qf n M L (xL n M L t)) < 0 := by
      by_contra hcon
      push Not at hcon
      have : -(κ n M L t)⁻¹ * (Real.log (Pf n M L (xL n M L t)) -
          Real.log (Qf n M L (xL n M L t))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by simpa using inv_nonneg.2 hκ'.le) hcon
      linarith
    have h2 : Real.log (Pf n M L (xL n M L t)) < Real.log (Qf n M L (xL n M L t)) := by linarith
    have := (hcmp L hx _ _ (Pf_pos n M L hx) (Qf_pos n M L hx)).1 h2
    unfold Ff; linarith
  · intro hneg
    filter_upwards [hlim.eventually (gt_mem_nhds hneg), hκ] with L hL hκ'
    have hx : 0 < xL n M L t := Real.exp_pos _
    have h1 : 0 < Real.log (Pf n M L (xL n M L t)) - Real.log (Qf n M L (xL n M L t)) := by
      by_contra hcon
      push Not at hcon
      have : 0 ≤ -(κ n M L t)⁻¹ * (Real.log (Pf n M L (xL n M L t)) -
          Real.log (Qf n M L (xL n M L t))) :=
        mul_nonneg_of_nonpos_of_nonpos (by simpa using inv_nonneg.2 hκ'.le) hcon
      linarith
    have h2 : Real.log (Qf n M L (xL n M L t)) < Real.log (Pf n M L (xL n M L t)) := by linarith
    have := (hcmp L hx _ _ (Qf_pos n M L hx) (Pf_pos n M L hx)).1 h2
    unfold Ff; linarith

lemma xL_strictAnti {n M L : ℕ} (hM : 1 ≤ M) (hL : 0 < L) : StrictAnti (xL n M L) := by
  intro s t hst
  unfold xL κ
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  have : (0 : ℝ) < L * (M : ℝ) ^ n := by positivity
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 hst) this

lemma xL_lt_one {n M L : ℕ} (hM : 1 ≤ M) (hL : 0 < L) (t : ℝ) : xL n M L t < 1 := by
  rw [xL]
  have := kappa_pos hL n M hM t
  exact Real.exp_lt_one_iff.2 (by linarith)

theorem roots_exist (n M : ℕ) (hM : 1 ≤ M) {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (huv : ∀ i ∈ s, u i < v i)
    (hsign : ∀ i ∈ s, SgR n M (u i) * SgR n M (v i) < 0)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    ∀ᶠ L : ℕ in atTop, ∃ r : ι → ℝ, Set.InjOn r s ∧
      ∀ i ∈ s, 0 < r i ∧ r i < 1 ∧ Ff n M L (r i) = 0 := by
  have hev : ∀ᶠ L : ℕ in atTop, ∀ i ∈ s, Ff n M L (xL n M L (u i)) * Ff n M L (xL n M L (v i)) < 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hs := hsign i hi
    rcases lt_or_gt_of_ne (by intro h; rw [h, zero_mul] at hs; exact lt_irrefl _ hs :
        SgR n M (u i) ≠ 0) with h1 | h1
    · have h2 : 0 < SgR n M (v i) := by
        by_contra hc; push Not at hc; nlinarith
      filter_upwards [(sign_eventually n M hM (u i)).2 h1, (sign_eventually n M hM (v i)).1 h2]
        with L a b
      nlinarith
    · have h2 : SgR n M (v i) < 0 := by
        by_contra hc; push Not at hc; nlinarith
      filter_upwards [(sign_eventually n M hM (u i)).1 h1, (sign_eventually n M hM (v i)).2 h2]
        with L a b
      nlinarith
  filter_upwards [hev, eventually_gt_atTop 0] with L hL hL0
  have hroot : ∀ i ∈ s, ∃ r, xL n M L (v i) < r ∧ r < xL n M L (u i) ∧ Ff n M L r = 0 := by
    intro i hi
    have hlt := xL_strictAnti (n := n) (M := M) hM hL0 (huv i hi)
    have hprod := hL i hi
    have hcont := (Ff_continuous n M L).continuousOn (s := Set.uIcc (xL n M L (v i)) (xL n M L (u i)))
    have hz : (0 : ℝ) ∈ Set.uIcc (Ff n M L (xL n M L (v i))) (Ff n M L (xL n M L (u i))) := by
      rcases lt_or_ge (Ff n M L (xL n M L (u i))) 0 with h | h
      · have : 0 < Ff n M L (xL n M L (v i)) := by
          by_contra hc; push Not at hc; nlinarith
        exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · have h' : 0 < Ff n M L (xL n M L (u i)) := by
          rcases h.lt_or_eq with h | h
          · exact h
          · rw [← h] at hprod; simp at hprod
        have : Ff n M L (xL n M L (v i)) < 0 := by
          by_contra hc; push Not at hc; nlinarith
        exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hcont hz
    rw [Set.uIcc_of_le hlt.le] at hr
    refine ⟨r, ?_, ?_, hr0⟩
    · rcases hr.1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hr0; rw [hr0] at hprod; simp at hprod
    · rcases hr.2.lt_or_eq with h | h
      · exact h
      · exfalso; rw [h] at hr0; rw [hr0] at hprod; simp at hprod
  choose! r hr1 hr2 hr3 using hroot
  refine ⟨r, ?_, fun i hi => ⟨?_, ?_, hr3 i hi⟩⟩
  · intro i hi j hj hij
    by_contra hne
    have hA := xL_strictAnti (n := n) (M := M) hM hL0
    rcases hdisj i hi j hj hne with h | h
    · have h2 := hA.antitone h
      have := hr1 i hi
      have := hr2 j hj
      have : r i = r j := hij
      linarith
    · have h2 := hA.antitone h
      have := hr1 j hj
      have := hr2 i hi
      have : r i = r j := hij
      linarith
  · exact lt_trans (Real.exp_pos _) (hr1 i hi)
  · exact lt_trans (hr2 i hi) (xL_lt_one hM hL0 _)

end

end KoiranRealTau
