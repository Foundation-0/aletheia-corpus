import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.RootsOfUnityInterpolation
set_option autoImplicit false

namespace SiegelZilberPink

private lemma norm_ex_root (L : ℕ) (l : Fin L) : ‖ex (((l : ℕ) : ℂ) / (L : ℂ))‖ = 1 := by
  unfold ex
  have h : ((l : ℕ) : ℂ) / (L : ℂ) = ((((l : ℕ) : ℝ) / L : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_le_of_vanish_on_grid (hA6a : A6a) (m L : ℕ) (hL : 0 < L) (ρ S : ℝ)
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (F : (Fin m → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 2))
    (hS : ∀ z ∈ Metric.ball (0 : Fin m → ℂ) 2, ‖F z‖ ≤ S)
    (h0 : ∀ l : Fin m → Fin L, F (fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ))) = 0) :
    ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ ρ) → ‖F z‖ ≤ (6 * L) ^ m * (4 * ρ ^ L * S) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have hT : 0 ≤ 4 * ρ ^ L * S := by positivity
  have key : ∀ k, k ≤ m → ∀ z : Fin m → ℂ, (∀ i : Fin m, (i : ℕ) < k → ‖z i‖ ≤ ρ) →
      (∀ i : Fin m, k ≤ (i : ℕ) → ∃ l : Fin L, z i = (ρ : ℂ) * ex (((l : ℕ) : ℂ) / (L : ℂ))) →
      ‖F z‖ ≤ (6 * L) ^ k * (4 * ρ ^ L * S) := by
    intro k
    induction k with
    | zero =>
      intro _ z _ hg
      choose l hl using fun i : Fin m => hg i (Nat.zero_le _)
      have hz : z = fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ)) := funext hl
      rw [hz, h0]
      simpa using hT
    | succ k ih =>
      intro hk z hd hg
      set j : Fin m := ⟨k, hk⟩ with hj
      have hball : ∀ t : ℂ, ‖t‖ < 2 → Function.update z j t ∈ Metric.ball (0 : Fin m → ℂ) 2 := by
        intro t ht
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
        intro i
        by_cases hij : i = j
        · subst hij
          simpa using ht
        · rw [Function.update_of_ne hij]
          have hne : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · linarith [hd i (by omega)]
          · obtain ⟨l, hl⟩ := hg i (by omega)
            rw [hl, norm_mul, norm_ex_root, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
            linarith
      have hupd : Differentiable ℂ (fun t : ℂ => Function.update z j t) := by
        rw [differentiable_pi]
        intro i
        by_cases h : i = j
        · subst h
          simp
        · simp [Function.update_of_ne h]
      have hdiff : DifferentiableOn ℂ (fun t => F (Function.update z j t)) (Metric.ball 0 2) :=
        hF.comp hupd.differentiableOn fun t ht => hball t (by simpa using ht)
      have hgrid : ∀ l : Fin L,
          ‖F (Function.update z j ((ρ : ℂ) * ex (((l : ℕ) : ℂ) / (L : ℂ))))‖ ≤
            (6 * L) ^ k * (4 * ρ ^ L * S) := by
        intro l
        refine ih (by omega) _ (fun i hi => ?_) (fun i hi => ?_)
        · have hij : i ≠ j := fun h => by rw [h] at hi; simp [hj] at hi
          rw [Function.update_of_ne hij]
          exact hd i (by omega)
        · by_cases hij : i = j
          · subst hij
            exact ⟨l, by simp⟩
          · rw [Function.update_of_ne hij]
            have hne : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
            exact hg i (by omega)
      have hmain := hA6a (fun t => F (Function.update z j t)) L ρ S ((6 * L) ^ k * (4 * ρ ^ L * S))
        hL hρ hρ2 hdiff (fun t ht => hS _ (hball t (by simpa using ht))) hgrid (z j)
        (hd j (by simp [hj]))
      simp only [Function.update_eq_self] at hmain
      have hLk : (1 : ℝ) ≤ (L : ℝ) * (6 * L) ^ k := by
        have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by linarith))
      calc ‖F z‖ ≤ 5 * L * ((6 * L) ^ k * (4 * ρ ^ L * S)) + 4 * ρ ^ L * S := hmain
        _ ≤ 5 * L * ((6 * L) ^ k * (4 * ρ ^ L * S)) + L * (6 * L) ^ k * (4 * ρ ^ L * S) := by
          nlinarith [mul_le_mul_of_nonneg_right hLk hT]
        _ = (6 * L) ^ (k + 1) * (4 * ρ ^ L * S) := by ring
  intro z hz
  exact key m le_rfl z (fun i _ => hz i) (fun i hi => absurd i.isLt (by omega))

private lemma grid_factor_le (m n : ℕ) :
    (6 * (((3 * m + 3) * (n + 1) : ℕ) : ℝ)) ^ m * 4 * ((1 / 2 : ℝ) ^ (m + 1)) ^ ((3 * m + 3) * (n + 1)) *
      2 ^ n ≤ 1 / 2 := by
  set L := (3 * m + 3) * (n + 1) with hL
  have hLx : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
  have hx : (0 : ℝ) < 2 ^ L := by positivity
  have hpow : (2 : ℝ) ^ n * 8 * 6 ^ m ≤ 2 ^ L := by
    have h1 : n + 3 + 3 * m ≤ L := by rw [hL]; nlinarith
    calc (2 : ℝ) ^ n * 8 * 6 ^ m ≤ 2 ^ n * 2 ^ 3 * (2 ^ 3) ^ m := by
          gcongr
          · norm_num
          · norm_num
      _ = 2 ^ (n + 3 + 3 * m) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) h1
  have e1 : ((1 / 2 : ℝ) ^ (m + 1)) ^ L = ((2 : ℝ) ^ L)⁻¹ ^ (m + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, one_div, inv_pow]
  rw [e1]
  calc (6 * (L : ℝ)) ^ m * 4 * ((2 ^ L)⁻¹) ^ (m + 1) * 2 ^ n
      ≤ (6 * 2 ^ L) ^ m * 4 * ((2 ^ L)⁻¹) ^ (m + 1) * 2 ^ n := by gcongr
    _ = 6 ^ m * 4 * 2 ^ n * ((2 : ℝ) ^ L)⁻¹ := by
      rw [mul_pow, inv_pow, pow_succ]
      field_simp
    _ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx]
      linarith

private theorem siegel_vanishing_estimate_of_one_variable (hA6a : A6a) : A6 := by
  intro m D K w hD hK hKD hw hwpos
  have hloc : ∀ a : Fin m → ℂ, ∃ R : ℝ, 0 < R ∧ (a ∈ D → Metric.ball a (2 * R) ⊆ D ∧
      ∀ y ∈ Metric.ball a (2 * R), ∀ x ∈ Metric.ball a (2 * R), w y ≤ 2 * w x) := by
    intro a
    by_cases ha : a ∈ D
    · obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.1 hD a ha
      have hca : ContinuousAt w a := hw.continuousAt (hD.mem_nhds ha)
      obtain ⟨δ₂, hδ₂, hcl⟩ := Metric.continuousAt_iff.1 hca (w a / 3) (by linarith [hwpos a ha])
      refine ⟨min δ₁ δ₂ / 2, by positivity, fun _ => ⟨?_, ?_⟩⟩
      · intro y hy
        apply hsub
        rw [Metric.mem_ball] at hy ⊢
        linarith [min_le_left δ₁ δ₂]
      · intro y hy x hx
        rw [Metric.mem_ball] at hy hx
        have hy' := hcl (show dist y a < δ₂ by linarith [min_le_right δ₁ δ₂])
        have hx' := hcl (show dist x a < δ₂ by linarith [min_le_right δ₁ δ₂])
        rw [Real.dist_eq, abs_lt] at hy' hx'
        linarith
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose R hRpos hR using hloc
  set ρ : ℝ := (1 / 2) ^ (m + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρdef, pow_succ]
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  obtain ⟨T, hTK, hcover⟩ := hK.elim_nhds_subcover (fun a => Metric.ball a (R a * ρ))
    (fun a _ => Metric.ball_mem_nhds a (mul_pos (hRpos a) hρ))
  refine ⟨T.card * (3 * m + 3) ^ m, fun n => ?_⟩
  set L := (3 * m + 3) * (n + 1) with hLdef
  have hL : 0 < L := by positivity
  set grid : (Fin m → ℂ) → (Fin m → Fin L) → (Fin m → ℂ) :=
    fun a l => a + (R a : ℂ) • fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ)) with hgrid
  have hgridmem : ∀ a l, grid a l ∈ Metric.ball a (2 * R a) := by
    intro a l
    rw [Metric.mem_ball, dist_eq_norm, hgrid]
    simp only [add_sub_cancel_left]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hRpos a)]
    have hv : ‖fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ))‖ ≤ ρ := by
      rw [pi_norm_le_iff_of_nonneg hρ.le]
      intro i
      rw [norm_mul, norm_ex_root, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_one]
    have := hRpos a
    nlinarith
  refine ⟨T.biUnion fun a => Finset.univ.image (grid a), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, haT, l, rfl⟩ : ∃ a ∈ T, ∃ l, grid a l = x := by simpa using hx
    exact (hR a (hKD (hTK a haT))).1 (hgridmem a l)
  · calc (T.biUnion fun a => Finset.univ.image (grid a)).card
        ≤ ∑ a ∈ T, (Finset.univ.image (grid a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ T, L ^ m := Finset.sum_le_sum fun a _ => Finset.card_image_le.trans (by simp)
      _ = T.card * (3 * m + 3) ^ m * (n + 1) ^ m := by simp [hLdef, mul_pow, mul_assoc]
  · intro f s hf hE hbd x hxK
    obtain ⟨a, haT, hxa⟩ : ∃ a ∈ T, x ∈ Metric.ball a (R a * ρ) := by simpa using hcover hxK
    have haD : a ∈ D := hKD (hTK a haT)
    obtain ⟨hsub, hratio⟩ := hR a haD
    have hRa := hRpos a
    have hx2 : x ∈ Metric.ball a (2 * R a) := by
      rw [Metric.mem_ball] at hxa ⊢
      nlinarith
    have hwx := hwpos x (hKD hxK)
    have hs : 0 ≤ s := by
      have h1 := hbd x (hKD hxK)
      have h2 := pow_pos hwx n
      by_contra hneg
      nlinarith [norm_nonneg (f x), not_le.1 hneg]
    have hmap : ∀ z ∈ Metric.ball (0 : Fin m → ℂ) 2, a + (R a : ℂ) • z ∈ Metric.ball a (2 * R a) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hRa]
      nlinarith
    set F : (Fin m → ℂ) → ℂ := fun z => f (a + (R a : ℂ) • z) with hFdef
    have hFd : DifferentiableOn ℂ F (Metric.ball 0 2) := by
      refine hf.comp ?_ fun z hz => hsub (hmap z hz)
      exact ((differentiable_const a).add (differentiable_id.const_smul (R a : ℂ))).differentiableOn
    have hFS : ∀ z ∈ Metric.ball (0 : Fin m → ℂ) 2, ‖F z‖ ≤ s * (2 * w x) ^ n := by
      intro z hz
      have hp := hmap z hz
      refine (hbd _ (hsub hp)).trans (mul_le_mul_of_nonneg_left ?_ hs)
      exact pow_le_pow_left₀ (hwpos _ (hsub hp)).le (hratio _ hp x hx2) n
    have hF0 : ∀ l : Fin m → Fin L, F (fun i => (ρ : ℂ) * ex (((l i : ℕ) : ℂ) / (L : ℂ))) = 0 := by
      intro l
      exact hE (grid a l) (Finset.mem_biUnion.2 ⟨a, haT, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)
    have hz : ∀ i, ‖((R a : ℂ)⁻¹ • (x - a)) i‖ ≤ ρ := by
      intro i
      rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRa]
      have h1 : ‖(x - a) i‖ ≤ ‖x - a‖ := norm_le_pi_norm (x - a) i
      have h2 : ‖x - a‖ < R a * ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hxa
      rw [inv_mul_le_iff₀ hRa]
      linarith
    have hFx : F ((R a : ℂ)⁻¹ • (x - a)) = f x := by
      simp only [hFdef, smul_smul]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hRa.ne'), one_smul, add_sub_cancel]
    have hbound := norm_le_of_vanish_on_grid hA6a m L hL ρ _ hρ hρ2 F hFd hFS hF0 _ hz
    rw [hFx] at hbound
    have hfac := grid_factor_le m n
    rw [← hLdef] at hfac
    calc ‖f x‖ ≤ (6 * L) ^ m * (4 * ρ ^ L * (s * (2 * w x) ^ n)) := hbound
      _ = ((6 * L) ^ m * 4 * ρ ^ L * 2 ^ n) * (s * w x ^ n) := by rw [mul_pow]; ring
      _ ≤ 1 / 2 * (s * w x ^ n) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = s / 2 * w x ^ n := by ring

theorem siegel_vanishing_estimate : A6 := siegel_vanishing_estimate_of_one_variable small_on_disc_of_small_at_rootsOfUnity

end SiegelZilberPink
