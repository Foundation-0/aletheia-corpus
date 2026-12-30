module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Frobenius
public import AbcConjecture.Foundations.HarderNarasimhan.RankTwoBounds.Frobenius
public import AbcConjecture.Foundations.HarderNarasimhan.RankTwoBounds.NodeSymmetry

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoBounds

def lev (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem wt_const (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => lev p ω e := rfl

theorem even_lev (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (lev p ω e) := even_two_mul _

theorem lev_le (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (lev p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [lev]
  push_cast at h ⊢
  linarith

theorem lt_lev_add (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < lev p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [lev]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem pow_pos_real (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_div_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_lev (ω : ℝ≥0) : Tendsto (fun e => (lev p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hlow : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_div_pow (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos_real e)]
    linarith [lt_lev_add p ω e]
  · rw [div_le_iff₀ (pow_pos_real e)]
    linarith [lev_le p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_best_seq : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsBest (fun _ => lev p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_best (fun _ => lev p ω e) (fun _ => even_lev p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem deltaStar_le_of_gap {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (lineGap (fun _ => lev p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (deltaStar N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_best_seq N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (tendsto_div_pow (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (star_spec N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (pow_pos_real e), add_mul, div_mul_cancel₀ _ (pow_pos_real e).ne']
  exact h e _ _ (hfg e).1

theorem star_of_id (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (deltaStar N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ phi N ω = id := by
  have hval : lineVal (1 : (ZMod p)[X]) X = id := by simpa using lineVal_frob (p := p) 0
  rw [← hval]
  refine star_of_line N (fun _ => ω) isCoprime_one_left h ?_
  have hl := tendsto_lev (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := pow_pos_real (p := p) e
  rw [wt_const, map_one, expand_X, lineGap_frob]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem continuous_deltaStar : Continuous fun ω : ℝ≥0 => (deltaStar N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using deltaStarWeighted_lip N (fun _ => x) fun _ => y

theorem deltaStar_eq_of_Icc {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (deltaStar N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have hcl : IsClosed {x : ℝ≥0 | (deltaStar N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (continuous_deltaStar N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact hcl.closure_subset_iff.2 (fun x hx => (star_of_id N x (h x hx)).1) hω

theorem deltaStar_of_two (h2 : N.card = 2) : (deltaStar N ω : ℝ) = 0 := by
  refine le_antisymm (deltaStar_le_of_gap N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := lineGap_nonpos_of_two (lev p ω e) h2 h
  simpa using this

theorem deltaStar_of_le_one (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (deltaStar N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [deltaStar_of_two N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have hk0 : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one hk0]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' hk0]
  rw [deltaStar_eq_of_Icc N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' hk0] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem deltaStar_of_one_le (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (deltaStar N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hv : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [deltaStar_eq_of_Icc N ω huv (fun x hx => ?_) ⟨h₁, hv⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem four_mul_sub_le (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * lev p ω e) : 4 * (p : ℝ) ^ j - 3 * lev p ω e ≤ 6 := by
  have hq := pow_pos_real (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * lev p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [lev_le p ω e])
  linarith [lt_lev_add p ω e]

theorem deltaStar_le_off_windows (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (deltaStar N ω : ℝ) ≤ 3 * ω / 5 := by
  refine deltaStar_le_of_gap N ω (c := 6) fun e f g hfg => ?_
  have hle := lev_le p ω e
  rcases five_mul_lineGap_le (lev p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (lineGap (fun _ => lev p ω e) N f g : ℝ) ≤ 3 * lev p ω e := by exact_mod_cast hb
    linarith
  · have hb := (lineGap_mul_X_pow_le (lev p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (lineGap (fun _ => lev p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * lev p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [four_mul_sub_le ω h hj]

theorem exists_line_of_pos (h : 0 < deltaStar N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < lineGap (fun _ => a) N f g ∧ lineVal f g = phi N ω := by
  obtain ⟨f, g, hfg⟩ := exists_best_seq N ω
  obtain ⟨hlim, hval⟩ := star_spec N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < deltaStar N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (hval h)).exists
  refine ⟨lev p ω e, f e, g e, even_lev p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (pow_pos_real e)).1 he₁

end AbcFoundations.JetTheory.RankTwoBounds
