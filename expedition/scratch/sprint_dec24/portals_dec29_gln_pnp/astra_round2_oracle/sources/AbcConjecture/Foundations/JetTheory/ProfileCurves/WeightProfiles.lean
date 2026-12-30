module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.ProfileCurves
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure LipschitzVanishingAtZero (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  lip : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem coe_hom (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem coe_weight (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem hom_smul_indicator (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace LipschitzVanishingAtZero
variable (h : LipschitzVanishingAtZero k f)
include h
theorem continuous : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.lip ω ω').continuous
theorem hom_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem hom_lip (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [coe_hom hμ.le, coe_hom hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.lip _ _) hμ.le).trans_eq ?_
  rw [coe_weight hμ.le, coe_weight hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem isBoundedBorelProfile_hom (hγ : IsBoundedBorelProfile p γ) : IsBoundedBorelProfile p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have lip := h.hom_lip (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.hom_zero (γ := 0) rfl] at lip
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at lip
  exact (NNReal.coe_le_coe.1 lip).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem hom_add (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem hom_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end LipschitzVanishingAtZero

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def base (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - deltaStar N ω) / 2
open Classical in
def gap (ω : ℝ≥0) : ℝ≥0 := if phi N ω s = t then deltaStar N ω else 0

theorem deltaStar_le (ω : ℝ≥0) : deltaStar N ω ≤ N.card * ω := by simpa using deltaStarWeighted_le N fun _ => ω
theorem deltaStar_zero : deltaStar N 0 = 0 := by simpa using deltaStar_le N 0
theorem deltaStar_lip (ω ω' : ℝ≥0) : |(deltaStar N ω : ℝ) - deltaStar N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using deltaStarWeighted_lip N (fun _ => ω) fun _ => ω'
theorem coe_base (ω : ℝ≥0) : (base N ω : ℝ) = (N.card * ω - deltaStar N ω) / 2 := by
  simp [base, NNReal.coe_sub (deltaStar_le N ω)]
theorem lipschitzVanishingAtZero_base : LipschitzVanishingAtZero N.card (base N) where
  zero := by simp [base]
  lip ω ω' := by
    have h₁ := abs_le.1 (deltaStar_lip N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [coe_base, coe_base, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem deltaStar_le_of_ne {ω ω' : ℝ≥0} (h : phi N ω s ≠ phi N ω' s) : (deltaStar N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have lip := (abs_le.1 (deltaStar_lip N ω ω')).2
  rcases deltaStarWeighted_add_le N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [deltaStar, e]; positivity
    · rwa [show deltaStar N ω' = 0 from e, NNReal.coe_zero, sub_zero] at lip
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem lipschitzVanishingAtZero_gap : LipschitzVanishingAtZero N.card (gap N s t) where
  zero := by simp [gap, deltaStar_zero]
  lip ω ω' := by
    unfold gap
    split_ifs with h h' h'
    · exact deltaStar_lip N ω ω'
    · simpa using deltaStar_le_of_ne N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using deltaStar_le_of_ne N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem phi_of_hom_gap (h : hom (gap N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ phi N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((lipschitzVanishingAtZero_gap N s t).hom_zero e), by_contra fun e => h (by simp [hom, gap, e])⟩
theorem gap_of_phi {ω : ℝ≥0} (h : 0 < deltaStar N ω → phi N ω s = t) :
    gap N s t ω = deltaStar N ω ∧ ∀ u, u ≠ t → gap N s u ω = 0 := by
  rcases eq_zero_or_pos (deltaStar N ω) with e | e
  · simp [gap, e]
  · exact ⟨by simp [gap, h e], fun u hu => by simp [gap, h e, hu.symm]⟩

theorem hom_of_small_weight (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (base N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (gap N s u) γ μ = 0) ∧
      hom (base N) γ μ + hom (gap N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(lipschitzVanishingAtZero_base N).hom_zero h, (lipschitzVanishingAtZero_gap N s _).hom_zero h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := deltaStar_small_weight N (γ μ / μ.toNNReal) (by rw [coe_weight pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, coe_weight pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := gap_of_phi N s s fun e => congrFun (r.2 e) s
  have b : hom (base N) γ μ = μ.toNNReal := by
    have : base N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [coe_base, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, coe_hom pos.le, g.1, r.1, coe_weight pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem natCast_ne {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem card_nodesZeroTwoThree : (NodesZeroTwoThree p).card = 3 := by
  rw [NodesZeroTwoThree, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast natCast_ne hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast natCast_ne hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast natCast_ne hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem six_ne_two : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  natCast_ne hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem gap_six (ω : ℝ≥0) :
    gap (NodesZeroTwoThree p) (6 : ZMod p) (6 : ZMod p) ω + gap (NodesZeroTwoThree p) (6 : ZMod p) (2 : ZMod p) ω = deltaStar (NodesZeroTwoThree p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → gap (NodesZeroTwoThree p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (deltaStar (NodesZeroTwoThree p) ω) with e | e
  · simp [gap, e]
  rcases phi_six ω hp e with h | h
  · have g := gap_of_phi _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (six_ne_two hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := gap_of_phi _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (six_ne_two hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem window {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (deltaStar (NodesZeroTwoThree p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ phi (NodesZeroTwoThree p) ω s = s := by
  have card := card_nodesZeroTwoThree hp
  rcases le_total ω 1 with h | h
  · have r := deltaStar_small_weight (NodesZeroTwoThree p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := deltaStar_small_weight' (NodesZeroTwoThree p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem off_window {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (deltaStar (NodesZeroTwoThree p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast deltaStar_off_windows (NodesZeroTwoThree p) ω (card_nodesZeroTwoThree hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end AbcFoundations.JetTheory.ProfileCurves
