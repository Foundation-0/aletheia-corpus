import AbcConjecture.NumberFields.Effective.ScaleStructure.IntervalPrimes
import AbcConjecture.Foundations.Heights.JetTiling.Sum

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.ScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

theorem curveTile : CurveTile := by
  intro n σ _ _ α γ hne a ha k p _ _ W η Λ 𝒥 l hK hη hη' hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hmass, parts⟩ := JetTiling.exists_spread_parts hne ha
  have dep : ∀ (l : Λ) m, lev (fun j => JetTiling.spread η Λ a (α, l, j)) (m + 1) ≤
      lev (fun j => JetTiling.spread η Λ a (γ, l, j)) m := fun l m => by
    rw [JetTiling.lev_spread, JetTiling.lev_spread]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tile 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (JetTiling.line E α γ (reduceModPrime (N v))) (JetTiling.spread η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := JetTiling.exists_lift_one (N v)
    simpa only [one_mul, JetTiling.tile_eq] using JetTiling.comb_line hE hne 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := JetTiling.exists_lift hs
  simp only [label]
  rw [JetTiling.tile_eq, JetTiling.tile_eq, JetTiling.comb_line hE hne 𝒥 hβ hχ dep, JetTiling.nrm_comb_sq 𝒥 hE, hmass,
    JetTiling.hS_eq_curve hN fun t => 𝒥.comb (JetTiling.line E α γ t) (JetTiling.spread η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := JetTiling.sum_bound 𝒥 hE hne hK hη hη' hl (b := JetTiling.spread η Λ b)
    (fun l m => by simp only [JetTiling.gap, JetTiling.lev_spread, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (JetTiling.norm_curve_le_sum_norm (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    JetTiling.nrm_spread_le 𝒥 (JetTiling.unif_line hE hne t) hη hη' hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (JetTiling.wd_nonneg hη hη')
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := JetTiling.error_le (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (JetTiling.card_mul_nonneg hη hη' hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

theorem curveError_nonneg_and_le (n k t J lam L kap card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hJ : 20 ≤ J)
    (ht7 : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLl : L ≤ lam)
    (hkap : |kap - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hk0 : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * kap) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * kap) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have J0 : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have η0 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have η1 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLl 2
  rw [abs_le] at hkap
  have hηL : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right η1 (sq_nonneg L)
  have kap0 : 0 ≤ kap := by nlinarith [sq_nonneg L]
  have kap1 : kap ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have X0 : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hC1 : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hC1 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQdef
  have Q0 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX X0 (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have J7 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hJ 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have e3 : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right ht7 (sq_nonneg J)
      nlinarith
    have e4 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have A0 : 0 ≤ n * lam ^ 2 := by positivity
  have term2 : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQdef]; ring
  have QP : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have T2 : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left QP A0
  have T1 : t⁻¹ ^ 2 * (n * kap) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kap1 hn) η0
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have QP0 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg A0 (div_nonneg Q0 P0.le)
  rw [term2]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * kap) := mul_nonneg η0 (mul_nonneg hn kap0)
    linarith
  · linarith

theorem levCbOf : WindowCurveBoundOf := by
  intro hCT A d n W
  have hB := W.hBig
  have hT := W.tiled
  have hJ : (0 : ℝ) ≤ W.J := by linarith [hB.J_ge]
  have hη := eta_mem hT.large
  obtain ⟨𝒥, h𝒥, -⟩ := hT.jets
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ JetTheory.hi (eta W.J) x ≤ ((lamOf W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast le_lamOf)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hne ha hk
    obtain ⟨hc, h1, h2⟩ := bounds_of_mem_windowPrimes hJ hP
    obtain ⟨hCN, hζ⟩ := h𝒥 P h1 h2
    have hkP : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := hCT hne a ha k (P : ℕ) (A.res P) (eta W.J) W.Λ (𝒥 P h1 h2) ((lamOf W.b W.J : ℕ) : ℝ) hCN hη.1 hη.2
      hl hkP
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.J_ge; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((lamOf W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have hdiv : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((lamOf W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((lamOf W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.curveBoundError k (∑ q, (a q : ℝ)) = eta W.J * (n * kap W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((lamOf W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hdiv) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.t_ge.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht20 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have ht7 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.b_ge; omega)) hB.pow_b
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := windows_sum_sq (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := curveError_nonneg_and_le n k (Real.log W.J) W.J ((lamOf W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (kap W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) ht20 hB.J_ge ht7 hL.le le_lamOf hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end AbcNumberFields.E.ScaleData
