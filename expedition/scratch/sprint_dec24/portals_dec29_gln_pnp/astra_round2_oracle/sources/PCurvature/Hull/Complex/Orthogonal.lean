import PCurvature.Hull.Complex.Numbers
import PCurvature.Hull.Use.Small
namespace PCurvatureTheory.Hull
open Filter Topology GaussianVarieties Ground RankTwoForms.Planes NumberField Real Arch
variable {E Λ : Type} [Fintype Λ] [Field E] [NumberField E] {𝒰 : Ultrafilter ℕ} {s t : ℝ}

theorem Arch.logHeight_le {x : E} (p : 0 ≤ s) (h : IsIntegral ℤ x ∧ house x ≤ exp s) : Height.logHeight₁ x ≤ Module.finrank ℚ E * s := by
  rw [logHeight₁_eq, finsum_eq_zero_of_forall_eq_zero, add_zero, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  · gcongr with w
    grw [← w.norm_embedding_eq, posLog_le_posLog (by linarith [norm_nonneg (w.embedding x)]) ((norm_embedding_le_house ..).trans h.2)]; simp [posLog, p]
  · intro v
    rw [posLog_eq_zero_iff, ← v.norm_embedding_eq, abs_norm]; exact FinitePlace.norm_le_one E v.maximalIdeal (⟨x, h.1⟩ : 𝓞 E)

theorem Arch.uniform (top : (𝒰 : Filter ℕ) ≤ atTop) (P : ℕ → (Λ → E) → Prop) (h : ∀ a : Λ → ℕ → E, (∀ l, Small 𝒰 (a l)) → ∀ᶠ N : ℕ in 𝒰, P N (a · N)) :
    ∃ δ > 0, ∀ᶠ N : ℕ in 𝒰, ∀ a, Low (exp (δ * N)) a → P N a := by
  classical
  have this (N) : ∃ a, ∀ k : ℕ, (∃ b, Low (exp k) b ∧ ¬P N b) → Low (exp k) a ∧ ¬P N a := by
    by_cases ex : ∃ k : ℕ, ∃ b, Low (exp k) b ∧ ¬P N b
    · exact (Nat.find_spec ex).imp fun a h k m => ⟨fun l => (h.1 l).imp_right (·.trans (by grw [Nat.find_min' ex m])), h.2⟩
    · exact ⟨0, fun k m => (ex ⟨k, m⟩).elim⟩
  choose a least using this
  by_contra! no
  have bad {δ} (p : 0 < δ) := (no δ p).mono fun N h =>
    least N ⌈δ * N⌉₊ (h.imp fun _ => And.imp_left fun h l => (h l).imp_right (·.trans (by grw [← Nat.le_ceil])))
  refine ((h (fun l N => a N l) fun l => ?_).and (bad one_pos)).exists.elim fun _ h => h.2.2 h.1
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le (by positivity), fun ε pos => ?_⟩
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (Module.finrank ℚ E)
  filter_upwards [bad p, top ((((tendsto_nat_ceil_mul_div_atTop p.le).comp tendsto_natCast_atTop_atTop).const_mul _).eventually_lt_const lt)] with N h k
  grw [logHeight_le (by positivity) (h.1 l), mul_div_assoc]; exact k

theorem Orthogonal.unrelated [Ground] {n : τ → ℕ} (lim : Tendsto n τ.𝒰 𝒰) (ratio : (Width.N τ).Ratio n 1) {φ : E →+* ℂ} {c : Λ → ℕ → ℂ}
    (h : Orthogonal 𝒰 φ c) {Λ' : Type} [Fintype Λ'] (j : Λ' ↪ Λ) (size : ∀ l, Tendsto (fun N : ℕ => log ‖c (j l) N‖ / N) 𝒰 (𝓝 (-t)))
    {x : Λ' → τ → E} (lt : t < s) (near : ∀ l, ∀ᶠ i in τ.𝒰, ‖φ (x l i) - c (j l) (n i)‖ ≤ exp (-s * τ.N i)) : Unrelated (.mk φ) t x := by
  have N (i) : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  have big : Tendsto n τ.𝒰 atTop := tendsto_natCast_atTop_iff.1 ((ratio.pos_mul_atTop one_pos (Width.N τ).tendsto_cast).congr fun i => div_mul_cancel₀ _ (N i).ne')
  have top : (𝒰 : Filter ℕ) ≤ atTop := (𝒰.unique lim).ge.trans big
  replace size (l) : Tendsto (fun i => log ‖c (j l) (n i)‖ / τ.N i) τ.𝒰 (𝓝 (-t)) := mul_one (-t) ▸ (((size l).comp lim).mul ratio).congr'
    ((big.eventually_ne_atTop 0).mono fun _ h => div_mul_div_cancel₀ (mod_cast h))
  replace near (l) := (Deep.exp le_rfl).of_le (near l)
  refine ⟨fun l => (Deep.add (fun r k => ((size l).eventually_le_const (neg_lt_neg k)).mono fun i h => le_exp_of_log_le ((div_le_iff₀ (N i)).1 h))
    ((near l).mono lt.le)).le fun _ => norm_le_insert' (φ _) _, fun r gt => ?_⟩
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 gt) (sub_pos.2 lt)) 4
  obtain ⟨_, _⟩ := lt_min_iff.1 small
  obtain ⟨δ, p, k⟩ := uniform top (fun N a => ∀ l, a l ≠ 0 → exp (-ε * N) * ‖c l N‖ ≤ exp (ε * N) * ‖∑ k, φ (a k) * c k N‖) fun a s => by
    filter_upwards [h.le_sum a s ε pos, eventually_all.2 fun l => (s l).le_norm top φ pos] with N h k l n
    grw [k l n, ← h l, norm_mul]
  refine ⟨min (δ / 2) (ε / 2), by positivity, ?_⟩
  have tiny := ((Deep.exp (t := -r) (s := t + 3.5 * ε) (by linarith)).add (.sum .univ fun l => (Deep.exp (neg_neg (ε / 2)).ge).mul (near l))) (t + 3 * ε) (by linarith)
  filter_upwards [lim.eventually k, lim.eventually h.moderate.choose_spec, tiny, ratio.eventually_const_le one_half_lt_one,
    eventually_all.2 fun l => ((size l).sub (ratio.const_mul (2 * ε))).eventually_const_le (u := -(t + 3 * ε)) (by linarith)] with i k mod tiny half large a ne low
  obtain ⟨l, ne⟩ := Function.ne_iff.1 ne
  replace half := (le_div_iff₀ (N i)).1 half
  replace k := k (Function.extend j a 0) (fun l => by
    obtain ⟨l, rfl⟩ | no := em (∃ k, j k = l)
    · rw [j.injective.extend_apply]; exact (low l).imp_right (·.trans (by grw [min_le_left, ← half]; apply le_of_eq; ring_nf))
    · simp [Function.extend_apply' _ _ _ no, isIntegral_zero, house, exp_nonneg]) (j l) (by rwa [j.injective.extend_apply])
  rw [← Fintype.sum_of_injective j j.injective (fun l => φ (a l) * c (j l) (n i)) _ (fun _ no => by simp [Function.extend_apply' _ _ _ no]) (by simp [j.injective.extend_apply]),
    ← div_le_iff₀' (exp_pos _), ← exp_log ((exp_pos _).trans_le (mod (j l)).1), ← exp_add, ← exp_sub] at k
  replace large := large l; rw [← mul_div_assoc, Width.N_val, ← sub_div, le_div_iff₀ (N i)] at large
  refine le_of_add_le_add_right (tiny.trans ((exp_le_exp.2 (by linarith)).trans (k.trans ((norm_le_insert (φ (∑ l, a l * x l i)) _).trans (add_le_add le_rfl ?_)))))
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact norm_sum_le_of_le _ fun l _ => by grw [map_mul, ← mul_sub, norm_mul, norm_embedding_le_house, (low l).2, min_le_right]
end PCurvatureTheory.Hull
