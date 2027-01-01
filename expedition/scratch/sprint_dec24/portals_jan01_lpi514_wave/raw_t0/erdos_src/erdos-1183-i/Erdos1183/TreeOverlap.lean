import Erdos1183.TreeQuarter

/-! Bounded overlap of rank intervals by active trace matching.
Several rank intervals may be available at one time. One qualifying witness
pair may be chosen independently for every time counted. -/

namespace Erdos1183.Tree.Nest
open Finset Block Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {z A m t u i n k L c : ℕ}
    {X Y : ℕ → Finset α} {C : ℕ → ℕ} {F : Finset ℕ}

/-- Endpoint witnesses near time t, with agreement on all long items. -/
structure Link (wt : α → ℕ) (m A z t : ℕ) (X Y : Finset α) : Prop where
  low : IsIdeal X
  high : IsIdeal Y
  subset : X ⊆ Y
  small : Y.card ≤ t+A
  large : t ≤ X.card + A
  lo : weight wt X ≤ z
  hi : z ≤ weight wt Y
  agree : ∀ x, m ≤ span x → x ∈ Y → x ∈ X

omit [DecidableEq α] in
theorem Link.violation {X Y X' Y' : Finset α}
    (h : Link wt m A z t X Y) (h' : Link wt m A z u X' Y')
    (hwt : ∀ x, 0 < wt x) (hg : t+2*A < u) :
    ∃ x ∈ Y, x ∉ X' := by
  by_contra hn
  have hs : Y ⊆ X' := fun x hx => by_contra fun he => hn ⟨x,hx,he⟩
  have h1 := h.small
  have h2 := h'.large
  have h3 : Y.card < X'.card := by omega
  obtain ⟨x,hx⟩ := sdiff_nonempty_of_card_lt_card h3
  have h4 := weight_strict wt hwt hs ⟨x,mem_sdiff.mp hx⟩
  exact h4.not_ge (h'.lo.trans h.hi)

variable {Ω : Type*} {s : Finset Ω} {p : Ω → ℕ → Finset α} {w : Ω}

theorem Link.clash {X Y X' Y' : Finset α}
    (h : Link wt m A z t X Y) (h' : Link wt m A z u X' Y')
    (hwt : ∀ x, 0 < wt x) (hg : t+8*c < u)
    (hh : GoodCell α c t) (hc : 0 < c) (hA : A ≤ 2*c)
    (he : t/(16*c) = u/(16*c)) (hm : m ≤ 2*c)
    (h₁ : p w t ∩ exposure α c t = X ∩ exposure α c t)
    (h₂ : p w u ∩ exposure α c u = X' ∩ exposure α c u)
    (hinc : Monotone (p w)) : False := by
  obtain ⟨x,hx,hx'⟩ := h.violation h' hwt (by omega)
  have hf := mem_possible.mp ((mem_box.mp (ideal_in_box h.high rfl)).2.2 hx)
  have hl : ¬ last x < X'.card := fun he =>
    hx' ((mem_box.mp (ideal_in_box h'.low rfl)).2.1 (mem_required.mpr he))
  have hs := h.small
  have hl' := h'.large
  have hspan : 2*c ≤ span x := by unfold span; omega
  have h3 := hh.margin hc hspan (by omega) (by omega)
  have h4 : x ∈ exposure α c t := mem_exposure.mpr (by omega)
  have h5 : x ∈ X := h.agree _ (hm.trans hspan) hx
  have h6 := mem_inter.mp (show x ∈ p w t ∩ exposure α c t by
    rw [h₁]; exact mem_inter.mpr ⟨h5,h4⟩)
  have h7 : x ∈ p w u := hinc (by omega : t ≤ u) h6.1
  rw [hh.same hc he] at h4
  have h8 : x ∈ X' ∩ exposure α c u := by rw [← h₂]; exact mem_inter.mpr ⟨h7,h4⟩
  exact hx' (mem_inter.mp h8).1

theorem excludes_matched (hL : ∀ t ∈ F, Link wt m A z t (X t) (Y t))
    (hwt : ∀ x, 0 < wt x) (hinc : Monotone (p w))
    (hc : ∀ i < n, 0 < C i) (hA : ∀ i < n, A ≤ 2*C i)
    (hm : ∀ i < n, m ≤ 2*C i) : Excludes α (matchedSet F C n X (p w)) C n := by
  intro i hi j hj t ht u hu hq hq'
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  have h1 := first_quarter hq
  have h2 := last_quarter hq'
  have hg : GoodCell α (C i) t := by unfold GoodCell; rw [h1]; exact hj
  have he := h1.trans h2.symm
  exact (hL _ ht).clash (hL _ hu) hwt (far_quarters (hc _ hi) hq hq') hg
    (hc _ hi) (hA _ hi) he (hm _ hi) (ht' _ hi hg) (hu' _ hi (hg.transfer he)) hinc


/-- Quantitative overlap bound on times with at least k usable levels. -/
theorem overlap_good {M : ℕ} (hL : ∀ t ∈ F, Link wt m A z t (X t) (Y t))
    (ht : ∀ t ∈ F, t ≤ Fintype.card α)
    (hwt : ∀ x, 0 < wt x) (hc : Nested C n) (hA : ∀ i < n, A ≤ 2*C i)
    (hm : ∀ i < n, m ≤ 2*C i) (hp : 4*C 0*4 ∣ L) (hs : F ⊆ range L)
    (hg : ∀ t ∈ F, k ≤ goodCount α C n t)
    (hM : ∀ t ∈ F, (traces (busy α m t)).card ≤ M) :
    (F.card : ℝ) * (4/3)^k ≤ (M : ℝ) * L := by
  obtain ⟨Ω,s,p,hp'⟩ := clock_paths α (Fintype.card α)
  have h1 := count_matched hp' hc.positive hm ht (fun t h => (hL t h).low) hM
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
  rw [mul_assoc,expect_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (expect_const hp'.nonempty _).le
  apply expect_le_expect
  intro w hw
  have h2 := excludes_matched hL hwt (hp'.increasing w hw) hc.positive hA hm
  exact h2.bound hc hp ((filter_subset _ _).trans hs) (fun t h => hg t (mem_filter.mp h).1)


theorem transcript_factor {M y : ℕ} (hn : 4 ≤ n) (hp : 0 < M)
    (hy : 32 ≤ y) (hM : M^y ≤ 2^n) :
    (M : ℝ) * gainBase^n ≤ (4/3)^(n/4) := by
  have h1 : (M : ℝ)^32 ≤ 2^n := by exact_mod_cast (Nat.pow_le_pow_right hp hy).trans hM
  have h2 : (2:ℝ) * gainBase^32 ≤ (4/3)^4 := by norm_num [gainBase]
  have h3 : 4*n ≤ n/4*32 := by omega
  have hg := gainBase_gt
  apply le_of_not_gt
  intro h
  have h4 := pow_lt_pow_left₀ h (by positivity) (by decide : (32:ℕ) ≠ 0)
  refine h4.not_ge ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm n 32,pow_mul gainBase]
  calc
    _ ≤ 2^n * (gainBase^32)^n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ ((4/3 : ℝ)^4)^n := pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h3

namespace Rows

variable (r : Rows) {b : ℕ}

theorem quarter_period (hk : b < r.N) :
    4*r.cells b 0*4 ∣ r.D 0 := by
  have hd := r.divides (Nat.zero_le b) hk.le
  rw [r.step b hk] at hd
  unfold cells
  rw [Nat.add_zero]
  exact dvd_trans (show 4*r.D (b+1)*4 ∣ r.D (b+1)*512 from ⟨32,by ring⟩) hd

theorem overlap (hk : b+n ≤ r.N) (hn : 4 ≤ n) (hr : Fintype.card α+1 ≤ r.D 0)
    (hA : ∀ i < n, A ≤ 2*r.cells b i) (hm : ∀ i < n, m ≤ 2*r.cells b i)
    (hL : ∀ t ∈ F, Link wt m A z t (X t) (Y t)) (hwt : ∀ x, 0 < wt x)
    (ht : ∀ t ∈ F, t ≤ Fintype.card α)
    (hl : ∀ t ∈ F, (traces (busy α m t)).card ^ (8*16384) ≤ 2^n) :
    (F.card : ℝ) * gainBase^n ≤ 4*(r.D 0 : ℝ) := by
  let P t := goodCount α (r.cells b) n t < n/4
  let W := F.filter P
  let Z := F.filter fun t => ¬P t
  have hs : F ⊆ range (Fintype.card α+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_iff.mpr (ht _ h))
  have hW : (W.card : ℝ) * gainBase^n ≤ 3*(r.D 0 : ℝ) :=
    r.clean_exception hk hn hr hm ((filter_subset _ _).trans hs)
      (fun _ h => (mem_filter.mp h).2) (fun _ h => hl _ (mem_filter.mp h).1)
  have hZ : (Z.card : ℝ) * gainBase^n ≤ (r.D 0 : ℝ) := by
    by_cases hne : Z.Nonempty
    · obtain ⟨t,ht',hmax⟩ := Z.exists_max_image (fun t => (traces (busy α m t)).card) hne
      have hmem := (mem_filter.mp ht').1
      have hp := card_pos.mpr (trace_nonempty (busy α m t))
      have h1 := transcript_factor hn hp (by decide : 32 ≤ 8*16384) (hl t hmem)
      have hzf : Z ⊆ F := filter_subset _ _
      have h2 := overlap_good (F := Z) (fun t h => hL t (hzf h))
        (fun t h => ht t (hzf h)) hwt (r.nested hk) hA hm
        (r.quarter_period (by omega)) ((hzf.trans hs).trans (range_mono hr))
        (k := n/4) (fun t h => le_of_not_gt (mem_filter.mp h).2) hmax
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ) < _)
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
    · simp [not_nonempty_iff_eq_empty.mp hne]
  rw [show F.card = W.card + Z.card from (card_filter_add_card_filter_not P).symm,
      Nat.cast_add,add_mul]
  linarith only [hW,hZ]

end Rows
end Erdos1183.Tree.Nest

