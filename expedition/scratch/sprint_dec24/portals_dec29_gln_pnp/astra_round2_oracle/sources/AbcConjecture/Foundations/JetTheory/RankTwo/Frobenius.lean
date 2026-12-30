module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Splitting
import AbcConjecture.Foundations.HarderNarasimhan.RankTwoGap.Limit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory

section Real
variable {p : ℕ} [Fact p.Prime]
theorem exists_star (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsBest (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (lineGap (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, lineVal (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := RankTwoGap.exists_tendsto_topGap ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, IsBest (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (lineGap (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [RankTwoGap.topGap_eq (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := RankTwoGap.exists_eventually_lineVal ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def deltaStarWeighted (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (exists_star N ω).choose
def weightStarMap (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_star N ω).choose_spec.choose
abbrev deltaStar (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := deltaStarWeighted N fun _ => ω
abbrev phi (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := weightStarMap N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem star_spec (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsBest (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (lineGap (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (deltaStarWeighted N ω)) ∧
      (0 < deltaStarWeighted N ω → ∀ᶠ e in atTop, lineVal (f e) (g e) = weightStarMap N ω) :=
  (exists_star N ω).choose_spec.choose_spec f g h
private theorem tendsto_topGap : Tendsto (fun e => (RankTwoGap.topGap (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (deltaStarWeighted N ω)) := by
  obtain ⟨F, G, h⟩ := RankTwoGap.exists_best_seq ω N
  exact (star_spec N ω F G h).1.congr fun e => by rw [RankTwoGap.topGap_eq (h e)]
theorem star_of_line {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (lineGap (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (deltaStarWeighted N ω : ℝ) = δ ∧ weightStarMap N ω = lineVal f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < lineGap (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (RankTwoGap.pow_pos' e)).1 he
  have hδ' : (deltaStarWeighted N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_topGap N ω) hl ?_
    filter_upwards [hp] with e he
    rw [RankTwoGap.topGap_eq (RankTwoGap.isBest_of_pos (RankTwoGap.wt_even ω e) (hc e) he)]
  refine ⟨hδ', ?_⟩
  obtain ⟨F, G, hFG⟩ := RankTwoGap.exists_best_seq ω N
  have h0 : 0 < deltaStarWeighted N ω := NNReal.coe_pos.1 (hδ' ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((star_spec N ω F G hFG).2 h0).and hp).exists
  rw [← h1, RankTwoGap.lineVal_eq_of_pos (RankTwoGap.wt_even ω e) (hFG e) (hc e) h2, RankTwoGap.lineVal_expand_pow]
theorem deltaStarWeighted_lip : |(deltaStarWeighted N ω : ℝ) - deltaStarWeighted N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_topGap N ω).sub (tendsto_topGap N ω')).abs (RankTwoGap.tendsto_dist_wt₂ ω ω')
    fun e => RankTwoGap.topGap_scaled_lip (RankTwoGap.wt_even ω' e) (RankTwoGap.wt_even ω e) e 0
theorem deltaStarWeighted_add_le (h : weightStarMap N ω ≠ weightStarMap N ω') :
    min (deltaStarWeighted N ω) (deltaStarWeighted N ω') = 0 ∨ (deltaStarWeighted N ω : ℝ) + deltaStarWeighted N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := RankTwoGap.exists_best_seq ω N
  obtain ⟨F', G', hFG'⟩ := RankTwoGap.exists_best_seq ω' N
  obtain ⟨t, hφ⟩ := star_spec N ω F G hFG
  obtain ⟨t', hφ'⟩ := star_spec N ω' F' G' hFG'
  refine le_of_tendsto_of_tendsto (t.add t') (RankTwoGap.tendsto_dist_wt₂ ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he he'
  have hle := (RankTwoGap.lineVal_eq_or_le (RankTwoGap.wt_even ω' e) (hFG' e) (hFG e).1).resolve_left
    fun hv => h (he.symm.trans (hv.symm.trans he'))
  have hle' : (lineGap (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(lineGap (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (RankTwoGap.pow_pos' e).le
  have hlip := RankTwoGap.lineGap_scaled_lip (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem deltaStarWeighted_le : deltaStarWeighted N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := RankTwoGap.exists_best_seq ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (star_spec N ω F G hFG).1 fun e => ?_
  have h : (lineGap (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast RankTwoGap.lineGap_le (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (RankTwoGap.pow_pos' e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => RankTwoGap.wt_le ω e v
theorem deltaStarWeighted_mul : deltaStarWeighted N (fun v => p * ω v) = p * deltaStarWeighted N ω ∧
    (0 < deltaStarWeighted N ω → weightStarMap N (fun v => p * ω v) = weightStarMap N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := RankTwoGap.exists_best_seq ω N
  obtain ⟨t, hφ⟩ := star_spec N ω F G hFG
  obtain ⟨t', hφ'⟩ := star_spec N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => RankTwoGap.wt_mul ω e ▸ hFG (e + 1)
  have hδ : deltaStarWeighted N (fun v => p * ω v) = p * deltaStarWeighted N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [RankTwoGap.wt_mul, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end AbcFoundations.JetTheory
