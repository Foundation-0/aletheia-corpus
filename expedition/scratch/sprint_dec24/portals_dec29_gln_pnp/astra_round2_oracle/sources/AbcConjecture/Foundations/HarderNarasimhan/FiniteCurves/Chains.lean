module

public import AbcConjecture.Foundations.HarderNarasimhan.FiniteCurves.Degree

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace FiniteCurves

structure Good (x : Cv Λ M) (f : ℕ) (𝔟 : Subbundle₂ M) (ε : ℝ) : Prop where
  fin : 𝔟.FinDeg
  near : d1 x (Cv.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.dg / Λ.Q f ≤ x.dg.toReal + ε

theorem Good.mono {x : Cv Λ M} {f : ℕ} {𝔟 : Subbundle₂ M} {ε ε' : ℝ} (h : Good x f 𝔟 ε) (le : ε ≤ ε') : Good x f 𝔟 ε' :=
  ⟨h.fin, h.near.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem Good.pull {x : Cv Λ M} {f : ℕ} {𝔟 : Subbundle₂ M} {ε : ℝ} (h : Good x f 𝔟 ε) : Good x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.pull_rank_degree Λ).2.1.2 h.fin
  near := by rw [Cv.gen_pull f h.fin]; exact h.near
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [Lev.Q, pow_succ']
    rw [(𝔟.pull_rank_degree Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem eventually_good {x : Cv Λ M} (hx : x.dg ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, Good x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, near, dg⟩ := Cv.exists_near x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, near.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (Cv.d1_le_iff x (Cv.gen Λ f₀ 𝔟 near.1) ε).2 near.2

omit [Infinite K] in
theorem gen_const (f : ℕ) (S : M.Sub Unit) (h) : (Cv.gen Λ f (Subbundle₂.const S) h).1 = fun _ => S :=
  funext fun _ => Subbundle₂.const_fib S _

theorem good_const (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : Good (Cv.cst Λ S) f (Subbundle₂.const S) ε where
  fin := (Subbundle₂.const_finDeg S).1
  near := by rwa [show Cv.gen Λ f (Subbundle₂.const S) _ = Cv.cst Λ S from Subtype.ext (gen_const f S _), d1_self]
  dg := by rw [(Subbundle₂.const_finDeg S).2, Cv.degree_const₃]; simpa using hε

theorem exists_degree_sub_le {x : Cv Λ M} (hx : x.dg ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.FinDeg),
    d1 x (Cv.gen Λ f 𝔡 h) ≤ η → x.dg.toReal - ε ≤ 𝔡.dg / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : Subbundle₂ M), 0 ≤ 𝔡.dg / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.subbundle_degree_nonneg (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.dg.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.dg.toReal - ε) < x.dg := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h near => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (Cv.d1_le_iff x (Cv.gen Λ f 𝔡 h) η).1 near⟩)

theorem exists_extend {x y : Cv Λ M} (le : y ≤ x) (hx : x.dg ≠ ∞) (hy : y.dg ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, Good x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, Good y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := exists_degree_sub_le hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (eventually_good hy hδ).mono fun f ⟨𝔟, h𝔟⟩ 𝔠 h𝔠 => ?_⟩
  have both := d1_sup_sup_add_d1_inf_inf_le y (Cv.gen Λ f 𝔟 h𝔟.fin) x (Cv.gen Λ f 𝔠 h𝔠.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← Cv.gen_inf, ← Cv.gen_join] at both
  have near₁ := h𝔟.near
  have near₂ := h𝔠.near
  refine ⟨𝔟.inf 𝔠, fun _ => inf_le_right, h𝔟.fin.inf h𝔠.fin, ?_, ?_⟩
  · linarith [d1_nonneg x (Cv.gen Λ f (𝔟.join 𝔠) (h𝔟.fin.join h𝔠.fin))]
  · have join := env f _ (h𝔟.fin.join h𝔠.fin)
      (by linarith [d1_nonneg y (Cv.gen Λ f (𝔟.inf 𝔠) (h𝔟.fin.inf h𝔠.fin))])
    have sub := div_le_div_of_nonneg_right (Subbundle₂.drop h𝔟.fin h𝔠.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [h𝔟.dg, h𝔠.dg]

theorem eventually_chain (s : Finset (Cv Λ M)) (chain : IsChain (· ≤ ·) (s : Set (Cv Λ M))) (hs : ∀ x ∈ s, x.dg ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : Cv Λ M → Subbundle₂ M, MonotoneOn F s ∧ ∀ x ∈ s, Good x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : Cv Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => Subbundle₂.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.dg ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have chain' : IsChain (· ≤ ·) (s : Set (Cv Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (eq_of_le_of_val_le h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : Cv Λ M, x.dg ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : Cv Λ M → Subbundle₂ M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, Good x f (F x) δ) → ∃ 𝔠, Good x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨Cv.cst Λ ⊤, by simp [Cv.degree_const₃], le_top.trans Cv.cst_top.ge,
          fun f δ F hδ _ _ => ⟨_, good_const f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := exists_extend le hx (hs y (by simp)) hε
    filter_upwards [ext, ih chain' hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, h𝔠, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, le𝔠, h𝔟⟩ := ext 𝔠 h𝔠
    have old : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [old b hb', Function.update_self]; exact le𝔠.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [old a ha', old b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [old a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem le_const_top (𝔟 : Subbundle₂ M) : 𝔟 ≤ Subbundle₂.const ⊤ := fun e => le_top.trans (Subbundle₂.const_top e).ge
omit [Infinite K] in
theorem const_bot_le (𝔟 : Subbundle₂ M) : Subbundle₂.const ⊥ ≤ 𝔟 := fun e => (Subbundle₂.const_bot e).le.trans bot_le

theorem eventually_chain' (s : Finset (Cv Λ M)) (chain : IsChain (· ≤ ·) (s : Set (Cv Λ M)))
    (hs : ∀ x ∈ s, x.dg ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : Cv Λ M → Subbundle₂ M, MonotoneOn F s ∧
      (∀ x ∈ s, Good x f (F x) ε) ∧ F ⊤ = Subbundle₂.const ⊤ ∧ F ⊥ = Subbundle₂.const ⊥ := by
  classical
  filter_upwards [eventually_chain s chain hs hε] with f ⟨F, mono, good⟩
  let G : Cv Λ M → Subbundle₂ M := fun x => if x = ⊤ ∨ x = ⊥ then Subbundle₂.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = Subbundle₂.const ⊤ := by simp [G, Cv.top_ev]
  have bot : G ⊥ = Subbundle₂.const ⊥ := by simp [G, Cv.bot_ev]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact le_const_top _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact const_bot_le _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← Cv.cst_top]; exact good_const f ⊤ hε.le
      · rw [bot, ← Cv.cst_bot]; exact good_const f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end FiniteCurves
end HarderNarasimhan
end AbcFoundations
