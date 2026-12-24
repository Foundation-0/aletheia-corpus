import Conjectures.Asides.Xkcd2529Sample

/-! # The crossing inequality -/

namespace MarbleWalk.Drawing
open Finset
open scoped Classical
noncomputable section

variable {S U : Finset Pt} {E : Finset Edge} {L : Finset Graph}

theorem keep_valid (h : ∀ e ∈ E, Valid S e) (hu : U ⊆ S) :
    ∀ e ∈ keep E U, Valid U e := by
  intro e he
  obtain ⟨he,hv⟩ := mem_filter.mp he
  have ha := h _ he
  exact ⟨hv (by simp [endpoints]),hv (by simp [endpoints]),ha.lt,ha.start,ha.finish,
    fun p hp => ha.clear p (hu hp)⟩

theorem sampled (h : ∀ e ∈ E, Valid S e)
    (hl : ∀ e ∈ E, e.g ∈ L) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * (E.card * p^2) ≤ 6 * (S.card * p) + (L.card:ℝ)^2 * p^4 := by
  have hc : ((crossings E).card:ℝ) ≤ (L.card:ℝ)^2 := by exact_mod_cast crossing_bound h hl
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity)))
  rw [← surviving_count p E endpoints 2 (fun e he => ends_ok (h e he)),← singleton_count,
    ← surviving_count p (crossings E) four 4 (four_ok h),
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  have g : 2*((keep E U).card:ℝ) ≤ 6*(U.card:ℝ) + (crossings (keep E U)).card := by
    exact_mod_cast delete_bound (keep_valid h (mem_powerset.mp hu))
  rw [cross_keep] at g
  have hn : 0 ≤ wt p S U := by unfold wt;have := sub_nonneg.mpr hp';positivity
  unfold keep at g
  linarith only [mul_le_mul_of_nonneg_left g hn]

theorem numeric {k n r a : ℝ} (hk : 0 < k) (ha : 0 < a) (hr : 0 < r) (he : a*r ≤ n)
    (h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 2*(n*p^2) ≤ 6*(k*p)+r^2*p^4) :
    r ≤ 4*k/a + 32*k^2/a^3 := by
  have hn : 0 < n := (mul_pos ha hr).trans_le he
  by_cases hsmall : n ≤ 4*k
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ ha,mul_comm]
    exact he.trans hsmall
  have h' := h (4*k/n) (by positivity) ((div_le_one hn).mpr (not_le.mp hsmall).le)
  have key : n^3 ≤ 32*k^2*r^2 := by
    field_simp at h'
    linarith
  have upper := (pow_le_pow_left₀ (by positivity) he 3).trans key
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  linarith

theorem edge_bound (h : ∀ e ∈ E, Valid S e) (hl : ∀ e ∈ E, e.g ∈ L)
    {a : ℕ} (ha : 0 < a) (hS : 0 < S.card) (he : a*L.card ≤ E.card) :
    (L.card:ℝ) ≤ 4*S.card/a + 32*(S.card:ℝ)^2/(a:ℝ)^3 := by
  by_cases hr : 0 < L.card
  · exact numeric (by positivity) (by positivity) (by positivity)
      (n := E.card) (by exact_mod_cast he) (fun _ hp hp' => sampled h hl hp hp')
  rw [Nat.eq_zero_of_not_pos hr,Nat.cast_zero]
  positivity

end
end MarbleWalk.Drawing
