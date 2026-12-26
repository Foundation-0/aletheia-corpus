import Conjectures.SzymanskiAlmostAll.Cube

/-!
# The three estimates for the two-phase routes

The routes of a permutation of the `n`-cube satisfy the hypotheses of the abstract
packing theorem, and almost all of the weight of each request is retained.
-/

namespace SzymanskiRouting

open Finset
open scoped symmDiff

variable {n : ℕ}

/-- The route system of `π`. -/
noncomputable def cubeSetup (π : Equiv.Perm (Finset (Fin n))) :
    Setup (routes π) (Res n) where
  s E := res E.1
  w0 E := weight E.1
  x := n

theorem sum_cube (π : Equiv.Perm (Finset (Fin n))) (a : Res n) (f : Raw n → ℝ) :
    (∑ E : routes π, if a ∈ res E.1 then weight E.1 * f E.1 else 0)
      = ∑ t ∈ routes π, weight t * (if a ∈ res t then f t else 0) := by
  rw [sum_coe_sort (routes π) fun t => if a ∈ res t then weight t * f t else 0]
  exact sum_congr rfl fun t _ => by rw [mul_ite, mul_zero]

theorem weight_sum_token (π : Equiv.Perm (Finset (Fin n))) (y : Finset (Fin n))
    (G : Raw n → ℝ) :
    ∑ t ∈ routes π, weight t * (if (.inr y : Res n) ∈ res t then G t else 0)
      = ((2 : ℝ) ^ n)⁻¹ * ∑ z, if Ok n (y ∆ z).card ∧ Ok n (z ∆ π y).card then
          E2 π y z (fun l1 l2 => G (y, l1, l2)) else 0 := by
  rw [sum_weight_mul]
  congr 1
  rw [sum_eq_single y]
  · simp only [inr_mem_res, ite_true]
  · intro x _ hx
    refine sum_eq_zero fun z _ => ?_
    split
    swap
    · rfl
    have h : ∀ l1 l2 : List (Fin n), ((.inr y : Res n) ∈ res (x, l1, l2)) = False := by
      intro l1 l2
      simp [inr_mem_res, Ne.symm hx]
    simp only [h, ite_false]
    unfold E2
    have h0 : ∀ (A : Finset (Fin n)) (m : ℕ), av A m (fun _ => (0 : ℝ)) = 0 := by
      intro A m
      have := av_mul A m 0 (fun _ => 0)
      simpa using this
    simp only [h0]
  · simp

theorem weight_sum_token_le (π : Equiv.Perm (Finset (Fin n))) (y : Finset (Fin n))
    (G : Raw n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, Ok n (y ∆ z).card → Ok n (z ∆ π y).card →
      E2 π y z (fun l1 l2 => G (y, l1, l2)) ≤ c) :
    ∑ t ∈ routes π, weight t * (if (.inr y : Res n) ∈ res t then G t else 0) ≤ c := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [weight_sum_token, inv_mul_le_iff₀ h2n]
  have : (2 : ℝ) ^ n * c = ∑ _z : Finset (Fin n), c := by
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [this]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i hok
    exact h z hok.1 hok.2
  · exact hc

theorem E2_le {π : Equiv.Perm (Finset (Fin n))} {x z : Finset (Fin n)}
    {G : List (Fin n) → List (Fin n) → ℝ} {f g : List (Fin n) → ℝ}
    (h : ∀ l1 l2, Seq (x ∆ z) (x ∆ z).card l1 → Seq (z ∆ π x) (z ∆ π x).card l2 →
      G l1 l2 ≤ f l1 + g l2) :
    E2 π x z G ≤ av (x ∆ z) (x ∆ z).card f + av (z ∆ π x) (z ∆ π x).card g := by
  refine (av_mono (g := fun l1 => f l1 + av (z ∆ π x) (z ∆ π x).card g) fun l1 h1 => ?_).trans
    (le_of_eq ?_)
  · refine (av_mono fun l2 h2 => h l1 l2 h1 h2).trans (le_of_eq ?_)
    rw [av_add, av_const le_rfl]
  · rw [av_add, av_const le_rfl]

theorem weight_sum_arc_le (π : Equiv.Perm (Finset (Fin n))) (a : Finset (Fin n) × Fin n)
    (G : Raw n → ℝ) (hG : ∀ t, 0 ≤ G t) :
    ∑ t ∈ routes π, weight t * (if (.inl a : Res n) ∈ res t then G t else 0)
      ≤ (∑ t ∈ routes π, weight t * (if a ∈ arcs t.1 t.2.1 then G t else 0))
        + ∑ t ∈ routes π.symm, weight t *
          (if arev a ∈ arcs t.1 t.2.1 then G (rrev π.symm t) else 0) := by
  rw [← sum_leg2, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg t)
  have h0 := hG t
  by_cases h1 : a ∈ arcs t.1 t.2.1 <;> by_cases h2 : a ∈ arcs (endpt t.1 t.2.1) t.2.2 <;>
    simp [inl_mem_res, h1, h2]; linarith

theorem load_le (π : Equiv.Perm (Finset (Fin n))) (a : Res n) :
    ∑ t ∈ routes π, weight t * (if a ∈ res t then 1 else 0) ≤ 1 := by
  cases a with
  | inl a =>
    refine (weight_sum_arc_le π a (fun _ => 1) fun _ => zero_le_one).trans ?_
    obtain ⟨v, i⟩ := a
    have h1 := load_leg1 π v i
    have h2 := load_leg1 π.symm (flip1 v i) i
    have : arev (v, i) = (flip1 v i, i) := rfl
    rw [this]
    linarith
  | inr y =>
    refine weight_sum_token_le π y _ zero_le_one fun z _ _ => ?_
    exact av_le_const le_rfl fun _ _ => av_le_const le_rfl fun _ _ => le_rfl

theorem sum_powerset_balance (s : Finset (Fin n)) :
    ∑ D ∈ s.powerset, (2 * (D.card : ℝ) - s.card) = 0 ∧
      ∑ D ∈ s.powerset, (2 * (D.card : ℝ) - s.card) ^ 2 = (s.card : ℝ) * (2 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h : ∀ f : Finset (Fin n) → ℝ, ∑ D ∈ (insert a s).powerset, f D
        = ∑ D ∈ s.powerset, (f D + f (insert a D)) := by
      intro f
      rw [sum_powerset_insert ha, sum_add_distrib]
    have hc : ∀ D ∈ s.powerset, (insert a D).card = D.card + 1 := fun D hD =>
      card_insert_of_notMem fun hm => ha (mem_powerset.1 hD hm)
    constructor
    · rw [h, ← mul_zero (2 : ℝ), ← ih.1, mul_sum]
      refine sum_congr rfl fun D hD => ?_
      rw [hc D hD, card_insert_of_notMem ha]
      push_cast; ring
    · have e : ∑ D ∈ (insert a s).powerset, (2 * (D.card : ℝ) - (insert a s).card) ^ 2
          = ∑ D ∈ s.powerset, (2 * (2 * (D.card : ℝ) - s.card) ^ 2 + 2) := by
        rw [h]
        refine sum_congr rfl fun D hD => ?_
        rw [hc D hD, card_insert_of_notMem ha]
        push_cast; ring
      rw [e, sum_add_distrib, ← mul_sum, ih.2, sum_const, card_powerset,
        card_insert_of_notMem ha, nsmul_eq_mul]
      push_cast; ring

/-- Few vertices are at a distance outside `[n / 3, 2 n / 3]` from a given one. -/
theorem card_not_ok (hn : 0 < n) :
    ((univ.filter fun D : Finset (Fin n) => ¬ Ok n D.card).card : ℝ) ≤ 9 * 2 ^ n / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (sum_powerset_balance (univ : Finset (Fin n))).2
  rw [powerset_univ, card_univ, Fintype.card_fin] at h1
  have h2 : ((univ.filter fun D : Finset (Fin n) => ¬ Ok n D.card).card : ℝ)
      * ((n : ℝ) ^ 2 / 9) ≤ n * 2 ^ n := by
    rw [← h1, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun D hD => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
    have h3 := (mem_filter.1 hD).2
    have h4 : 3 * D.card < n ∨ 2 * n < 3 * D.card := by
      unfold Ok at h3; omega
    rcases h4 with h4 | h4
    · have : 3 * (D.card : ℝ) ≤ n := by exact_mod_cast h4.le
      nlinarith
    · have : 2 * (n : ℝ) ≤ 3 * D.card := by exact_mod_cast h4.le
      nlinarith
  rw [le_div_iff₀ hnR]
  have h5 : ((univ.filter fun D : Finset (Fin n) => ¬ Ok n D.card).card : ℝ) * n * n
      ≤ 9 * 2 ^ n * n := by nlinarith
  exact le_of_mul_le_mul_right h5 hnR

/-- Almost all the weight of each request is retained. -/
theorem token_mass (hn : 0 < n) (π : Equiv.Perm (Finset (Fin n))) (y : Finset (Fin n)) :
    1 - 18 / (n : ℝ) ≤ ∑ t ∈ routes π, weight t * (if (.inr y : Res n) ∈ res t then 1 else 0) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [weight_sum_token]
  have h1 : ∀ z : Finset (Fin n), (1 : ℝ)
      - (if ¬ Ok n (y ∆ z).card then 1 else 0) - (if ¬ Ok n (z ∆ π y).card then 1 else 0)
      ≤ if Ok n (y ∆ z).card ∧ Ok n (z ∆ π y).card then
          E2 π y z (fun _ _ => 1) else 0 := by
    intro z
    have : E2 π y z (fun _ _ => 1) = 1 := by
      unfold E2
      simp only [av_const le_rfl]
    rw [this]
    by_cases h1 : Ok n (y ∆ z).card <;> by_cases h2 : Ok n (z ∆ π y).card <;> simp [h1, h2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h1 z)
    (inv_nonneg.2 h2n.le))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, mul_one,
    symmDiff_sum y (fun D => if ¬ Ok n D.card then (1 : ℝ) else 0)]
  have h3 : (∑ z : Finset (Fin n), if ¬ Ok n (z ∆ π y).card then (1 : ℝ) else 0)
      = ∑ D : Finset (Fin n), if ¬ Ok n D.card then (1 : ℝ) else 0 := by
    simp only [symmDiff_comm _ (π y)]
    exact symmDiff_sum (π y) (fun D => if ¬ Ok n D.card then (1 : ℝ) else 0)
  rw [h3, sum_boole, inv_mul_eq_div, le_div_iff₀ h2n]
  have h4 := card_not_ok hn
  push_cast
  have : (1 - 18 / (n : ℝ)) * 2 ^ n = 2 ^ n - 9 * 2 ^ n / n - 9 * 2 ^ n / n := by ring
  linarith

/-! ### Estimate (2) -/

theorem card_seqs {A : Finset (Fin n)} {m : ℕ} (hm : m ≤ A.card) :
    (seqs A m).card = A.card.descFactorial m := by
  have h := av_eq_sum hm (fun _ => (1 : ℝ))
  rw [av_const hm, sum_const, nsmul_eq_mul, mul_one] at h
  have h0 : (0 : ℝ) < A.card.descFactorial m := by
    have : 0 < A.card.descFactorial m := Nat.descFactorial_pos.2 hm
    exact_mod_cast this
  rw [eq_div_iff h0.ne', one_mul] at h
  exact_mod_cast h.symm

theorem av_toFinset_le {A D0 : Finset (Fin n)} {s : ℕ} (hs : s ≤ A.card) :
    av A s (fun l => if l.toFinset = D0 then 1 else 0) ≤ 1 / (A.card.choose s : ℝ) := by
  have h0 : (0 : ℝ) < A.card.descFactorial s := by
    have : 0 < A.card.descFactorial s := Nat.descFactorial_pos.2 hs
    exact_mod_cast this
  have hC : (0 : ℝ) < A.card.choose s := by
    have : 0 < A.card.choose s := Nat.choose_pos hs
    exact_mod_cast this
  rw [av_eq_sum hs, div_le_div_iff₀ h0 hC, one_mul, sum_boole]
  have h1 : ((seqs A s).filter fun l => l.toFinset = D0).card ≤ s.factorial := by
    by_cases hD : D0.card = s
    swap
    · have : (seqs A s).filter (fun l => l.toFinset = D0) = ∅ := by
        refine filter_eq_empty_iff.2 fun l hl h => hD ?_
        have := mem_seqs.1 hl
        rw [← h, List.toFinset_card_of_nodup this.2.1, this.1]
      simp [this]
    have h2 : (seqs A s).filter (fun l => l.toFinset = D0) ⊆ seqs D0 s := by
      intro l hl
      obtain ⟨h3, h4⟩ := mem_filter.1 hl
      have := mem_seqs.1 h3
      exact mem_seqs.2 ⟨this.1, this.2.1, fun j hj => h4 ▸ List.mem_toFinset.2 hj⟩
    refine (card_le_card h2).trans (le_of_eq ?_)
    rw [card_seqs hD.ge, hD, Nat.descFactorial_self]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)

/-- The arcs of a walk lying in `A`, counted without the anchor. -/
theorem card_inter_le_hit (A : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) (V : Finset (Finset (Fin n) × Fin n)) (hV : V ⊆ (arcs v l).toFinset ∩ A) :
    (V.card : ℝ) ≤ hit A v l := by
  rw [hit_eq_countP]
  have h1 : V ⊆ ((arcs v l).filter fun a => a ∈ A).toFinset := by
    intro a ha
    have := mem_inter.1 (hV ha)
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_toFinset.1 this.1, by simpa using this.2⟩
  exact_mod_cast (card_le_card h1).trans
    ((List.toFinset_card_le _).trans (by rw [List.countP_eq_length_filter]))

/-- The number of resources of `F` other than `a` used by the route `t`. -/
noncomputable def shared (F : Raw n) (a : Res n) (t : Raw n) : ℝ :=
  (((res F).erase a ∩ res t).card : ℝ)

theorem shared_le_arcs (F : Raw n) (a : Res n) (t : Raw n) (V : Finset (Finset (Fin n) × Fin n))
    (hV : ∀ b, b ∈ routeArcs t → b ∈ routeArcs F → (.inl b : Res n) ≠ a → b ∈ V) :
    shared F a t ≤ (if t.1 = F.1 ∧ (.inr t.1 : Res n) ≠ a then 1 else 0) + (V.card : ℝ) := by
  have h1 : (res F).erase a ∩ res t ⊆ V.image .inl ∪
      (if t.1 = F.1 ∧ (.inr t.1 : Res n) ≠ a then {.inr t.1} else ∅) := by
    intro r hr
    obtain ⟨h2, h3⟩ := mem_inter.1 hr
    obtain ⟨h4, h5⟩ := mem_erase.1 h2
    cases r with
    | inl b =>
      refine mem_union_left _ (mem_image_of_mem _ (hV b ?_ ?_ h4))
      · rw [inl_mem_res] at h3
        simpa [routeArcs] using h3
      · rw [inl_mem_res] at h5
        simpa [routeArcs] using h5
    | inr y =>
      rw [inr_mem_res] at h3 h5
      refine mem_union_right _ ?_
      subst h3
      rw [ite_eq_left ⟨h5, h4⟩]
      exact mem_singleton_self _
  have h6 := (card_le_card h1).trans (card_union_le _ _)
  unfold shared
  have h7 : (V.image (Sum.inl : _ → Res n)).card ≤ V.card := card_image_le
  split at h6
  · rename_i h
    rw [ite_eq_left h]
    rw [card_singleton] at h6
    have : (((res F).erase a ∩ res t).card) ≤ 1 + V.card := by omega
    exact_mod_cast this
  · rename_i h
    rw [ite_eq_right h, zero_add]
    rw [card_empty] at h6
    exact_mod_cast le_trans h6 (by omega)

theorem ok_big (hn : 300 ≤ n) {m : ℕ} (h : Ok n m) : 100 ≤ m ∧ (64 : ℝ) / m ≤ 192 / n := by
  have h1 := h.1
  have hm : 100 ≤ m := by omega
  refine ⟨hm, ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ hmR hnR]
  have : (n : ℝ) ≤ 3 * m := by exact_mod_cast h1
  linarith

theorem shared_token_le (hn : 300 ≤ n) (π : Equiv.Perm (Finset (Fin n))) {F : Raw n}
    (hF : F ∈ routes π) (y : Finset (Fin n)) :
    ∑ t ∈ routes π, weight t * (if (.inr y : Res n) ∈ res t then shared F (.inr y) t else 0)
      ≤ 384 / n := by
  refine weight_sum_token_le π y _ (by positivity) fun z h1 h2 => ?_
  obtain ⟨hA, hA'⟩ := thin_routeArcs hF
  refine (E2_le (f := hit (routeArcs F) y) (g := hit (routeArcs F) z)
    fun l1 l2 hl1 hl2 => ?_).trans ?_
  · have hz : endpt y l1 = z := seq_endpt hl1
    set V := ((arcs y l1).toFinset ∩ routeArcs F) ∪ ((arcs z l2).toFinset ∩ routeArcs F) with hV
    have h3 := shared_le_arcs F (.inr y) (y, l1, l2) V (fun b hb hbF _ => by
      simp only [routeArcs, hz, mem_union] at hb
      rcases hb with hb | hb
      · exact mem_union_left _ (mem_inter.2 ⟨hb, hbF⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨hb, hbF⟩))
    have h4 : ¬ (y = F.1 ∧ (.inr y : Res n) ≠ .inr y) := fun h => h.2 rfl
    rw [ite_eq_right h4, zero_add] at h3
    refine h3.trans ?_
    have h5 := card_inter_le_hit (routeArcs F) y l1 _ (Subset.refl _)
    have h6 := card_inter_le_hit (routeArcs F) z l2 _ (Subset.refl _)
    have h7 : (V.card : ℝ) ≤ ((arcs y l1).toFinset ∩ routeArcs F).card
        + ((arcs z l2).toFinset ∩ routeArcs F).card := by exact_mod_cast card_union_le _ _
    linarith
  · have h3 := ok_big hn h1
    have h4 := ok_big hn h2
    have h5 := (av_hit_leg h3.1 hA hA' y).trans h3.2
    have h6 := (av_hit_leg h4.1 hA hA' z).trans h4.2
    have : (384 : ℝ) / n = 192 / n + 192 / n := by ring
    linarith

theorem sum_inv_choose_le {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    ∑ s ∈ range m, 1 / (N.choose s : ℝ) ≤ 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ s ∈ range m, 1 / (N.choose s : ℝ) ≤ (if s = 0 then 1 else 0) + 1 / N := by
    intro s hs
    have hs' := mem_range.1 hs
    by_cases h0 : s = 0
    · subst h0
      simp
    rw [ite_eq_right h0, zero_add]
    have h2 : N ≤ N.choose s := by
      have : ∀ k, 1 ≤ k → k ≤ N / 2 → N ≤ N.choose k := by
        intro k hk hk2
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
      rcases le_or_gt s (N / 2) with h | h
      · exact this s (by omega) h
      · rw [← Nat.choose_symm (show s ≤ N by omega)]
        exact this (N - s) (by omega) (by omega)
    exact one_div_le_one_div_of_le hNR (by exact_mod_cast h2)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_const, card_range, nsmul_eq_mul]
  have h3 : (m : ℝ) * (1 / N) ≤ 1 := by
    rw [mul_one_div, div_le_one hNR]
    exact_mod_cast hm
  split <;> linarith

theorem shared_leg1_le (hn : 300 ≤ n) (π : Equiv.Perm (Finset (Fin n))) {F : Raw n}
    (hF : F ∈ routes π) (v : Finset (Fin n)) (i : Fin n) :
    ∑ t ∈ routes π, weight t *
        (if (v, i) ∈ arcs t.1 t.2.1 then shared F (.inl (v, i)) t else 0) ≤ 322 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hA, hA'⟩ := thin_routeArcs hF
  set A := routeArcs F with hAdef
  refine anchor_le (by omega) π v i _ (fun t => Nat.cast_nonneg _)
    (fun _ s => 1 / ((n - 1).choose s : ℝ) + 320 / n) (by norm_num) (fun m hm => ?_)
    (fun m hm s hs => ?_)
  · have hmn : m ≤ n := by have := hm.2; omega
    have h1 := sum_inv_choose_le (N := n - 1) (m := m) (by omega) (by have := hm.2; omega)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have h2 : (m : ℝ) * (320 / n) ≤ 320 := by
      rw [mul_div_assoc', div_le_iff₀ hnR]
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    linarith
  have hcard : (univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hmlen : m - 1 ≤ (univ.erase i : Finset (Fin n)).card := by
    rw [hcard]; have := hm.2; omega
  have hsm : s ≤ m - 1 := by omega
  set tok : List (Fin n) → ℝ := fun t =>
    if (t.take s).toFinset = v ∆ F.1 then 1 else 0 with htok
  set bef : List (Fin n) → ℝ := fun t => hit (A.image arev) v (t.take s).reverse with hbef
  set aft : List (Fin n) → ℝ := fun t => hit A (flip1 v i) (t.drop s) with haft
  have hpt : ∀ t, Seq (univ.erase i) (m - 1) t →
      (let x := v ∆ (t.take s).toFinset
      let l1 := ins t s i
      let z := endpt x l1
      if Ok n (z ∆ π x).card then
        av (z ∆ π x) (z ∆ π x).card (fun l2 => shared F (.inl (v, i)) (x, l1, l2)) else 0)
      ≤ tok t + bef t + aft t + 192 / n := by
    intro t ht
    simp only []
    set x := v ∆ (t.take s).toFinset with hx
    set z := endpt x (ins t s i) with hz
    have hnn : 0 ≤ tok t + bef t + aft t := by
      have h1 : 0 ≤ tok t := by rw [htok]; simp only; split <;> norm_num
      have h2 := hit_nonneg (A.image arev) v (t.take s).reverse
      have h3 := hit_nonneg A (flip1 v i) (t.drop s)
      rw [hbef, haft]
      simp only
      linarith
    split
    swap
    · have : (0 : ℝ) ≤ 192 / n := by positivity
      linarith
    rename_i hok
    have htn : (t.take s).Nodup := ht.2.1.sublist (List.take_sublist _ _)
    have hxv : endpt x (t.take s) = v := by
      rw [endpt_eq_symmDiff _ htn, hx, symmDiff_symmDiff_cancel_right]
    have h1 : ∀ l2 : List (Fin n), shared F (.inl (v, i)) (x, ins t s i, l2)
        ≤ (tok t + bef t + aft t) + hit A z l2 := by
      intro l2
      set V := (((arcs x (t.take s)).toFinset ∩ A) ∪ ((arcs (flip1 v i) (t.drop s)).toFinset ∩ A))
        ∪ ((arcs z l2).toFinset ∩ A) with hV
      have h2 := shared_le_arcs F (.inl (v, i)) (x, ins t s i, l2) V (fun b hb hbF hne => by
        simp only [routeArcs, ← hz, mem_union, List.mem_toFinset] at hb
        rcases hb with hb | hb
        · refine mem_union_left _ ?_
          rw [ins, arcs_append, hxv, List.mem_append, arcs, List.mem_cons] at hb
          rcases hb with hb | hb | hb
          · exact mem_union_left _ (mem_inter.2 ⟨List.mem_toFinset.2 hb, hbF⟩)
          · exact absurd (by rw [hb]) hne
          · exact mem_union_right _ (mem_inter.2 ⟨List.mem_toFinset.2 hb, hbF⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨List.mem_toFinset.2 hb, hbF⟩))
      have h3 := card_inter_le_hit A x (t.take s) _ (Subset.refl _)
      have h4 := card_inter_le_hit A (flip1 v i) (t.drop s) _ (Subset.refl _)
      have h5 := card_inter_le_hit A z l2 _ (Subset.refl _)
      have h6 : (V.card : ℝ) ≤ ((arcs x (t.take s)).toFinset ∩ A).card
          + ((arcs (flip1 v i) (t.drop s)).toFinset ∩ A).card
          + ((arcs z l2).toFinset ∩ A).card := by
        exact_mod_cast (card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)
      have h7 : hit A x (t.take s) = bef t := by
        rw [hbef]
        simp only
        rw [← hxv, hit_reverse (A.image arev), image_image]
        have : (arev (n := n)) ∘ arev = id := funext arev_arev
        rw [this, image_id]
      have h8 : (if x = F.1 ∧ (.inr x : Res n) ≠ .inl (v, i) then (1 : ℝ) else 0) = tok t := by
        have : (x = F.1 ∧ (.inr x : Res n) ≠ .inl (v, i)) = ((t.take s).toFinset = v ∆ F.1) := by
          refine propext ⟨fun h => ?_, fun h => ⟨?_, Sum.inr_ne_inl⟩⟩
          · rw [← h.1, hx, symmDiff_symmDiff_cancel_left]
          · rw [hx, h, symmDiff_symmDiff_cancel_left]
        simp only [this, htok]
      simp only at h2
      rw [h8] at h2
      have h9 : aft t = hit A (flip1 v i) (t.drop s) := rfl
      linarith
    refine (av_mono fun l2 _ => h1 l2).trans ?_
    rw [av_add, av_const le_rfl]
    have h2 := ok_big hn hok
    have := (av_hit_leg h2.1 hA hA' z).trans h2.2
    linarith
  refine (av_mono hpt).trans ?_
  rw [av_add, av_add, av_add, av_const hmlen]
  have h1 : av (univ.erase i) (m - 1) tok ≤ 1 / ((n - 1).choose s : ℝ) := by
    have e : av (univ.erase i) (m - 1) tok = av (univ.erase i) s
        (fun l => if l.toFinset = v ∆ F.1 then 1 else 0) := by
      have := av_take (A := univ.erase i) (a := s) (b := m - 1 - s) (by omega)
        (fun l => if l.toFinset = v ∆ F.1 then (1 : ℝ) else 0)
      rwa [show s + (m - 1 - s) = m - 1 by omega] at this
    rw [e, ← hcard]
    exact av_toFinset_le (by omega)
  have hbig : 100 ≤ (univ.erase i : Finset (Fin n)).card := by omega
  have h2n : 7 * (m - 1) ≤ 6 * (univ.erase i : Finset (Fin n)).card := by
    rw [hcard]; have := hm.2; omega
  have h32 : (32 : ℝ) / (univ.erase i : Finset (Fin n)).card ≤ 64 / n := by
    rw [hcard, div_le_div_iff₀ (by exact_mod_cast (show 0 < n - 1 by omega)) hnR]
    have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
    linarith
  have h2 : av (univ.erase i) (m - 1) bef ≤ 64 / n := by
    have e : av (univ.erase i) (m - 1) bef
        = av (univ.erase i) s (hit (A.image arev) v) := by
      have := av_take (A := univ.erase i) (a := s) (b := m - 1 - s) (by omega)
        (fun l => hit (A.image arev) v l.reverse)
      rw [show s + (m - 1 - s) = m - 1 by omega] at this
      rw [av_reverse (by omega) (hit (A.image arev) v)] at this
      exact this
    rw [e]
    exact (av_hit_le hbig (by omega) hA' v).trans h32
  have h3 : av (univ.erase i) (m - 1) aft ≤ 64 / n := by
    have e : av (univ.erase i) (m - 1) aft
        = av (univ.erase i) (m - 1 - s) (hit A (flip1 v i)) := by
      have := av_drop (A := univ.erase i) (m := m - 1) (k := s) hmlen hsm
        (fun l => hit A (flip1 v i) l.reverse)
      simp only [List.reverse_reverse] at this
      rw [av_reverse (by omega) (hit A (flip1 v i))] at this
      exact this
    rw [e]
    exact (av_hit_le hbig (by omega) hA (flip1 v i)).trans h32
  have : (320 : ℝ) / n = 64 / n + 64 / n + 192 / n := by ring
  linarith

theorem shared_rrev (π : Equiv.Perm (Finset (Fin n))) {F t : Raw n} (hF : F ∈ routes π)
    (ht : t ∈ routes π.symm) (a : Finset (Fin n) × Fin n) :
    shared F (.inl a) (rrev π.symm t) = shared (rrev π F) (.inl (arev a)) t := by
  have h1 : res F = (res (rrev π F)).image (sig π.symm) := by
    rw [← res_rrev (rrev_mem hF), rrev_rrev]
  have h2 : (.inl a : Res n) = sig π.symm (.inl (arev a)) := by
    simp [sig]
  unfold shared
  rw [h1, res_rrev ht, h2, ← image_erase (sig_injective _),
    ← image_inter _ _ (sig_injective _), card_image_of_injective _ (sig_injective _)]

theorem sum_shared_le (hn : 300 ≤ n) (π : Equiv.Perm (Finset (Fin n))) {F : Raw n}
    (hF : F ∈ routes π) (a : Res n) :
    ∑ t ∈ routes π, weight t * (if a ∈ res t then shared F a t else 0) ≤ 700 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  cases a with
  | inr y =>
    refine (shared_token_le hn π hF y).trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) hnR.le
  | inl a =>
    refine (weight_sum_arc_le π a (shared F (.inl a)) fun t => Nat.cast_nonneg _).trans ?_
    obtain ⟨v, i⟩ := a
    have h1 := shared_leg1_le hn π hF v i
    have h2 := shared_leg1_le hn π.symm (rrev_mem hF) (flip1 v i) i
    have h3 : arev (v, i) = (flip1 v i, i) := rfl
    have h4 : (∑ t ∈ routes π.symm, weight t * (if arev (v, i) ∈ arcs t.1 t.2.1 then
          shared F (.inl (v, i)) (rrev π.symm t) else 0))
        = ∑ t ∈ routes π.symm, weight t * (if (flip1 v i, i) ∈ arcs t.1 t.2.1 then
          shared (rrev π F) (.inl (flip1 v i, i)) t else 0) := by
      refine sum_congr rfl fun t ht => ?_
      rw [shared_rrev π hF ht, h3]
    have : (700 : ℝ) / n = 322 / n + 322 / n + 56 / n := by ring
    have : (0 : ℝ) ≤ 56 / n := by positivity
    linarith

/-! ### Estimate (3) -/

/-- The arithmetic conditions on `n` for the exponential moments. -/
structure Big (n : ℕ) : Prop where
  ge : 1000 ≤ n
  huge : 200 * 5040 * 16 ^ 8 ≤ (n : ℝ)

theorem pstep_seven_le (hn : Big n) {F : Finset (Finset (Fin n) × Fin n)}
    (hF : (F.card : ℝ) ≤ 200 * (n : ℝ) ^ 5) (a : ℕ) (ha : n / 8 ≤ a) :
    (F.card : ℝ) * pstep a 7 ≤ 200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3 := by
  have h1000 := hn.ge
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (n : ℝ) / 16 ≤ ((a - 7 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (a - 7) * 16 by omega)
  have h2 : (n : ℝ) / 16 ≤ ((a + 1 - 7 : ℕ) : ℝ) :=
    h1.trans (by exact_mod_cast (show a - 7 ≤ a + 1 - 7 by omega))
  have h3 : ((n : ℝ) / 16) ^ 7 / 5040 ≤ (a.choose 7 : ℝ) := by
    have h4 := Nat.pow_le_choose (α := ℝ) 7 a
    have h5 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [h5] at h4
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 7)
      (by norm_num)).trans h4
  have h6 : (n : ℝ) ^ 8 / (5040 * 16 ^ 8) ≤ (a.choose 7 : ℝ) * ((a - 7 : ℕ) : ℝ) := by
    refine le_trans (le_of_eq (by ring)) (mul_le_mul h3 h1 (by positivity) (Nat.cast_nonneg _))
  have h7 : pstep a 7 ≤ 5040 * 16 ^ 8 / (n : ℝ) ^ 8 := by
    unfold pstep
    have h8 : (0 : ℝ) < (n : ℝ) ^ 8 / (5040 * 16 ^ 8) := by positivity
    refine (one_div_le_one_div_of_le h8 h6).trans (le_of_eq ?_)
    rw [one_div_div]
  refine (mul_le_mul hF h7 (pstep_nonneg _ _) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The growth factor `q = n ^ (4 / 25)`. -/
noncomputable def qn (n : ℕ) : ℝ := (n : ℝ) ^ (4 / 25 : ℝ)

theorem one_le_qn (hn : Big n) : 1 ≤ qn n :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by have := hn.ge; omega)) (by norm_num)

theorem qn_small (hn : Big n) {m : ℕ} (hm : m ≤ n) :
    (qn n - 1) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3) * m ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hn.ge; omega)
  have hnR : (0 : ℝ) < n := by linarith
  have h2 : qn n ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le h1 (show (4 / 25 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h3 := one_le_qn hn
  have h4 : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h5 : (qn n - 1) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3) * m
      ≤ n * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3) * n :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h4
      (Nat.cast_nonneg _) (by positivity)
  have h6 : (n : ℝ) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3) * n = 200 * 5040 * 16 ^ 8 / n := by
    field_simp
  have h7 : (200 * 5040 * 16 ^ 8 : ℝ) / n ≤ 1 := (div_le_one hnR).2 hn.huge
  linarith

theorem av_legZ (hn : Big n) {D : Finset (Fin n)} (hD : Ok n D.card)
    {F : Finset (Finset (Fin n) × Fin n)} (hF : (F.card : ℝ) ≤ 200 * (n : ℝ) ^ 5)
    (v : Finset (Fin n)) :
    av D D.card (fun l => ∑ j, qn n ^ legZ F v D l j) ≤ 16 * (qn n * Real.exp 1) := by
  rw [av_sum]
  have h1 := hn.ge
  have h2 := hD.1
  have h3 : D.card ≤ n := by
    have := card_le_univ D
    rwa [Fintype.card_fin] at this
  refine (sum_le_sum (g := fun _ => qn n * Real.exp 1) fun j _ => ?_).trans (le_of_eq ?_)
  · exact av_pow_legZ_le (K0 := n / 8) (p := 200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3)
      (one_le_qn hn) (by positivity) (pstep_seven_le hn hF) (by omega) (qn_small hn h3) v j
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num

/-- The part of `U` consisting of arcs. -/
noncomputable def arcPart (U : Finset (Res n)) : Finset (Finset (Fin n) × Fin n) :=
  univ.filter fun b => (.inl b : Res n) ∈ U

theorem card_arcPart_le (U : Finset (Res n)) : (arcPart U).card ≤ U.card :=
  card_le_card_of_injOn .inl (fun _ hb => (mem_filter.1 hb).2) Sum.inl_injective.injOn

theorem card_res_inter_le (t : Raw n) (U : Finset (Res n))
    (V : Finset (Finset (Fin n) × Fin n))
    (hV : ∀ b, b ∈ routeArcs t → (.inl b : Res n) ∈ U → b ∈ V) :
    (res t ∩ U).card ≤ V.card + 1 := by
  have h1 : res t ∩ U ⊆ V.image .inl ∪ {.inr t.1} := by
    intro r hr
    obtain ⟨h2, h3⟩ := mem_inter.1 hr
    cases r with
    | inl b =>
      refine mem_union_left _ (mem_image_of_mem _ (hV b ?_ h3))
      rw [inl_mem_res] at h2
      simpa [routeArcs] using h2
    | inr y =>
      rw [inr_mem_res] at h2
      rw [h2]
      exact mem_union_right _ (mem_singleton_self _)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  exact add_le_add card_image_le (by simp)

/-- The exponential weight of a route. -/
noncomputable def expw (U : Finset (Res n)) (t : Raw n) : ℝ :=
  (n : ℝ) ^ (((res t ∩ U).card : ℝ) / 200)

theorem target_eq (hn : Big n) :
    (n : ℝ) ^ (1 / 100 : ℝ) * (qn n * Real.exp 1)
      = Real.exp 1 * (n : ℝ) ^ (17 / 100 : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.ge; omega)
  rw [qn, ← mul_assoc, ← Real.rpow_add hnR, mul_comm]
  norm_num

theorem expw_token_le (hn : Big n) (π : Equiv.Perm (Finset (Fin n))) (y : Finset (Fin n))
    {U : Finset (Res n)} (hU : (U.card : ℝ) ≤ 200 * (n : ℝ) ^ 5) :
    ∑ t ∈ routes π, weight t * (if (.inr y : Res n) ∈ res t then expw U t else 0)
      ≤ Real.exp 1 * (n : ℝ) ^ (17 / 100 : ℝ) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hn.ge; omega)
  refine weight_sum_token_le π y _ (by positivity) fun z h1 h2 => ?_
  set A := arcPart U with hA
  have hAc : (A.card : ℝ) ≤ 200 * (n : ℝ) ^ 5 :=
    le_trans (by exact_mod_cast card_arcPart_le U) hU
  set c := (n : ℝ) ^ (1 / 100 : ℝ) / 32 with hc
  have hc0 : 0 ≤ c := by positivity
  set f : List (Fin n) → ℝ := fun l1 => c * ∑ j, qn n ^ legZ A y (y ∆ z) l1 j with hf
  set g : List (Fin n) → ℝ := fun l2 => c * ∑ j, qn n ^ legZ A z (z ∆ π y) l2 j with hg
  refine (E2_le (f := f) (g := g) fun l1 l2 hl1 hl2 => ?_).trans ?_
  · have hz : endpt y l1 = z := seq_endpt hl1
    have h3 := card_res_inter_le (y, l1, l2) U
      (((arcs y l1).toFinset ∩ A) ∪ ((arcs z l2).toFinset ∩ A)) (fun b hb hbU => by
        have hbA : b ∈ A := mem_filter.2 ⟨mem_univ _, hbU⟩
        simp only [routeArcs, hz, mem_union] at hb
        rcases hb with hb | hb
        · exact mem_union_left _ (mem_inter.2 ⟨hb, hbA⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨hb, hbA⟩))
    have h4 := card_inter_le_hit A y l1 _ (Subset.refl _)
    have h5 := card_inter_le_hit A z l2 _ (Subset.refl _)
    have h6 : (((res (y, l1, l2) ∩ U).card : ℕ) : ℝ)
        ≤ ((arcs y l1).toFinset ∩ A).card + ((arcs z l2).toFinset ∩ A).card + 1 := by
      exact_mod_cast h3.trans (add_le_add (card_union_le _ _) le_rfl)
    have h7 := rpow_le_amgm hx (c := ((res (y, l1, l2) ∩ U).card : ℝ))
      (Sum.elim (legZ A y (y ∆ z) l1) (legZ A z (z ∆ π y) l2)) (by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_legZ A y hl1, sum_legZ A z hl2]
        linarith)
    rw [Fintype.sum_sum_type] at h7
    simp only [Sum.elim_inl, Sum.elim_inr] at h7
    refine h7.trans (le_of_eq ?_)
    rw [hf, hg, hc, qn]
    ring
  · rw [hf, hg, av_mul, av_mul]
    have h3 := mul_le_mul_of_nonneg_left (av_legZ hn h1 hAc y) hc0
    have h4 := mul_le_mul_of_nonneg_left (av_legZ hn h2 hAc z) hc0
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    rw [← target_eq hn, hc]
    ring

theorem expw_leg1_le (hn : Big n) (π : Equiv.Perm (Finset (Fin n))) (v : Finset (Fin n))
    (i : Fin n) {U : Finset (Res n)} (hU : (U.card : ℝ) ≤ 200 * (n : ℝ) ^ 5) :
    ∑ t ∈ routes π, weight t * (if (v, i) ∈ arcs t.1 t.2.1 then expw U t else 0)
      ≤ Real.exp 1 * (n : ℝ) ^ (17 / 100 : ℝ) := by
  have h1000 := hn.ge
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (0 : ℝ) < n := by linarith
  set M := Real.exp 1 * (n : ℝ) ^ (17 / 100 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  set A := arcPart U with hA
  have hAc : (A.card : ℝ) ≤ 200 * (n : ℝ) ^ 5 :=
    le_trans (by exact_mod_cast card_arcPart_le U) hU
  have hArc : ((A.image arev).card : ℝ) ≤ 200 * (n : ℝ) ^ 5 := by
    rwa [card_image_of_injective _ arev_injective]
  have hgoal : (n : ℝ) * M / n = M := by field_simp
  rw [← hgoal]
  refine anchor_le (by omega) π v i _ (fun t => Real.rpow_nonneg hnR.le _) (fun _ _ => M)
    (mul_nonneg hnR.le hM0) (fun m hm => ?_) (fun m hm s hs => ?_)
  · rw [sum_const, card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM0
    exact_mod_cast (show m ≤ n by have := hm.2; omega)
  have hm2 := hm.2
  have hcard : (univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hmlen : m - 1 ≤ (univ.erase i : Finset (Fin n)).card := by
    rw [hcard]; omega
  have hsm : s ≤ m - 1 := by omega
  set c := (n : ℝ) ^ (1 / 100 : ℝ) / 32 with hc
  have hc0 : 0 ≤ c := by positivity
  set bef : List (Fin n) → ℝ := fun t =>
    ∑ r : Fin 8, qn n ^ hmod (A.image arev) r v (t.take s).reverse with hbef
  set aft : List (Fin n) → ℝ := fun t =>
    ∑ r : Fin 8, qn n ^ hmod A r (flip1 v i) (t.drop s) with haft
  have hq0 : 0 ≤ qn n := le_trans zero_le_one (one_le_qn hn)
  have hpt : ∀ t, Seq (univ.erase i) (m - 1) t →
      (let x := v ∆ (t.take s).toFinset
      let l1 := ins t s i
      let z := endpt x l1
      if Ok n (z ∆ π x).card then
        av (z ∆ π x) (z ∆ π x).card (fun l2 => expw U (x, l1, l2)) else 0)
      ≤ c * (bef t + aft t) + c * (16 * (qn n * Real.exp 1)) := by
    intro t ht
    simp only []
    set x := v ∆ (t.take s).toFinset with hx'
    set z := endpt x (ins t s i) with hz
    have hbn : 0 ≤ bef t := sum_nonneg fun r _ => pow_nonneg hq0 _
    have han : 0 ≤ aft t := sum_nonneg fun r _ => pow_nonneg hq0 _
    split
    swap
    · have h1 : 0 ≤ qn n * Real.exp 1 := mul_nonneg hq0 (Real.exp_pos _).le
      have := mul_nonneg hc0 (add_nonneg hbn han)
      have := mul_nonneg hc0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) h1)
      linarith
    rename_i hok
    have htn : (t.take s).Nodup := ht.2.1.sublist (List.take_sublist _ _)
    have hxv : endpt x (t.take s) = v := by
      rw [endpt_eq_symmDiff _ htn, hx', symmDiff_symmDiff_cancel_right]
    have h1 : ∀ l2, Seq (z ∆ π x) (z ∆ π x).card l2 → expw U (x, ins t s i, l2)
        ≤ c * (bef t + aft t) + c * ∑ j, qn n ^ legZ A z (z ∆ π x) l2 j := by
      intro l2 hl2
      set V := (((arcs x (t.take s)).toFinset ∩ A) ∪ ((arcs (flip1 v i) (t.drop s)).toFinset ∩ A))
        ∪ ((arcs z l2).toFinset ∩ A) with hV
      have h3 := card_res_inter_le (x, ins t s i, l2) U (insert (v, i) V) (fun b hb hbU => by
        have hbA : b ∈ A := mem_filter.2 ⟨mem_univ _, hbU⟩
        simp only [routeArcs, ← hz, mem_union, List.mem_toFinset] at hb
        rcases hb with hb | hb
        · rw [ins, arcs_append, hxv, List.mem_append, arcs, List.mem_cons] at hb
          rcases hb with hb | hb | hb
          · exact mem_insert_of_mem (mem_union_left _
              (mem_union_left _ (mem_inter.2 ⟨List.mem_toFinset.2 hb, hbA⟩)))
          · rw [hb]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_left _
              (mem_union_right _ (mem_inter.2 ⟨List.mem_toFinset.2 hb, hbA⟩)))
        · exact mem_insert_of_mem (mem_union_right _
            (mem_inter.2 ⟨List.mem_toFinset.2 hb, hbA⟩)))
      have h4 := card_inter_le_hit A x (t.take s) _ (Subset.refl _)
      have h5 := card_inter_le_hit A (flip1 v i) (t.drop s) _ (Subset.refl _)
      have h6 := card_inter_le_hit A z l2 _ (Subset.refl _)
      have h7 : (((res (x, ins t s i, l2) ∩ U).card : ℕ) : ℝ)
          ≤ ((arcs x (t.take s)).toFinset ∩ A).card
            + ((arcs (flip1 v i) (t.drop s)).toFinset ∩ A).card
            + ((arcs z l2).toFinset ∩ A).card + 2 := by
        have : (res (x, ins t s i, l2) ∩ U).card
            ≤ ((arcs x (t.take s)).toFinset ∩ A).card
              + ((arcs (flip1 v i) (t.drop s)).toFinset ∩ A).card
              + ((arcs z l2).toFinset ∩ A).card + 2 := by
          refine h3.trans ?_
          have e1 := card_insert_le (v, i) V
          have e2 : V.card ≤ ((arcs x (t.take s)).toFinset ∩ A).card
              + ((arcs (flip1 v i) (t.drop s)).toFinset ∩ A).card
              + ((arcs z l2).toFinset ∩ A).card :=
            (card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)
          omega
        exact_mod_cast this
      have h8 : hit A x (t.take s) = hit (A.image arev) v (t.take s).reverse := by
        rw [← hxv, hit_reverse (A.image arev), image_image]
        have : (arev (n := n)) ∘ arev = id := funext arev_arev
        rw [this, image_id]
      set Z1 : Fin 8 × Bool → ℕ := fun j => if j.2 then
        hmod (A.image arev) j.1 v (t.take s).reverse else hmod A j.1 (flip1 v i) (t.drop s)
        with hZ1
      have h9 : ∑ j, (Z1 j : ℝ) = hit (A.image arev) v (t.take s).reverse
          + hit A (flip1 v i) (t.drop s) := by
        rw [Fintype.sum_prod_type, ← sum_hmod_eq, ← sum_hmod_eq, ← sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        simp [hZ1]
      have h10 := rpow_le_amgm hx (c := ((res (x, ins t s i, l2) ∩ U).card : ℝ))
        (Sum.elim Z1 (legZ A z (z ∆ π x) l2)) (by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [h9, sum_legZ A z hl2]
          linarith)
      rw [Fintype.sum_sum_type] at h10
      simp only [Sum.elim_inl, Sum.elim_inr] at h10
      have h11 : ∑ j, qn n ^ Z1 j = bef t + aft t := by
        rw [Fintype.sum_prod_type, hbef, haft]
        simp only
        rw [← sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        simp [hZ1]
      refine h10.trans (le_of_eq ?_)
      change _ * ((∑ j, qn n ^ Z1 j + ∑ j, qn n ^ legZ A z (z ∆ π x) l2 j) / 32) = _
      rw [h11, hc]
      ring
    refine (av_mono h1).trans ?_
    rw [av_add, av_const le_rfl, av_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (av_legZ hn hok hAc z) hc0)
  refine (av_mono hpt).trans ?_
  rw [av_add, av_const hmlen, av_mul, av_add]
  have hp : ∀ (B : Finset (Finset (Fin n) × Fin n)), (B.card : ℝ) ≤ 200 * (n : ℝ) ^ 5 →
      ∀ (r : Fin 8) (k : ℕ) (w : Finset (Fin n)), k ≤ m - 1 →
      av (univ.erase i) k (fun l => qn n ^ hmod B r w l) ≤ qn n * Real.exp 1 := by
    intro B hB r k w hk
    have hbase : 1 ≤ 1 + (qn n - 1) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3) := by
      have h1 := one_le_qn hn
      have : 0 ≤ (qn n - 1) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    refine (av_pow_hmod_le (K0 := n / 8) (one_le_qn hn) (by positivity)
      (pstep_seven_le hn hB) r.isLt k (univ.erase i) w (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hq0
    have h1 : 1 + (qn n - 1) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3)
        ≤ Real.exp ((qn n - 1) * (200 * 5040 * 16 ^ 8 / (n : ℝ) ^ 3)) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm]
    exact qn_small hn (by omega)
  have h1 : av (univ.erase i) (m - 1) bef ≤ 8 * (qn n * Real.exp 1) := by
    rw [hbef, av_sum]
    refine (sum_le_sum (g := fun _ => qn n * Real.exp 1) fun r _ => ?_).trans (le_of_eq (by simp))
    have e : av (univ.erase i) (m - 1)
          (fun t => qn n ^ hmod (A.image arev) r v (t.take s).reverse)
        = av (univ.erase i) s (fun l => qn n ^ hmod (A.image arev) r v l) := by
      have := av_take (A := univ.erase i) (a := s) (b := m - 1 - s) (by omega)
        (fun l => qn n ^ hmod (A.image arev) r v l.reverse)
      rw [show s + (m - 1 - s) = m - 1 by omega] at this
      rw [av_reverse (by omega) (fun l => qn n ^ hmod (A.image arev) r v l)] at this
      exact this
    rw [e]
    exact hp _ hArc r s v hsm
  have h2 : av (univ.erase i) (m - 1) aft ≤ 8 * (qn n * Real.exp 1) := by
    rw [haft, av_sum]
    refine (sum_le_sum (g := fun _ => qn n * Real.exp 1) fun r _ => ?_).trans (le_of_eq (by simp))
    have e : av (univ.erase i) (m - 1) (fun t => qn n ^ hmod A r (flip1 v i) (t.drop s))
        = av (univ.erase i) (m - 1 - s) (fun l => qn n ^ hmod A r (flip1 v i) l) := by
      have := av_drop (A := univ.erase i) (m := m - 1) (k := s) hmlen hsm
        (fun l => qn n ^ hmod A r (flip1 v i) l.reverse)
      simp only [List.reverse_reverse] at this
      rw [av_reverse (by omega) (fun l => qn n ^ hmod A r (flip1 v i) l)] at this
      exact this
    rw [e]
    exact hp _ hAc r _ _ (by omega)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0
  refine (add_le_add h3 le_rfl).trans (le_of_eq ?_)
  rw [hM, ← target_eq hn, hc]
  ring

theorem expw_rrev (π : Equiv.Perm (Finset (Fin n))) {t : Raw n} (ht : t ∈ routes π)
    (U : Finset (Res n)) :
    expw U (rrev π t) = expw (univ.filter fun r => sig π r ∈ U) t := by
  have h : (res (rrev π t) ∩ U).card = (res t ∩ univ.filter fun r => sig π r ∈ U).card := by
    rw [res_rrev ht]
    have : (res t).image (sig π) ∩ U
        = (res t ∩ univ.filter fun r => sig π r ∈ U).image (sig π) := by
      ext r
      simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, h⟩
        exact ⟨b, ⟨hb, h⟩, rfl⟩
      · rintro ⟨b, ⟨hb, h⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, h⟩
    rw [this, card_image_of_injective _ (sig_injective _)]
  unfold expw
  rw [h]

theorem sum_expw_le (hn : Big n) (π : Equiv.Perm (Finset (Fin n))) (a : Res n)
    {U : Finset (Res n)} (hU : (U.card : ℝ) ≤ 200 * (n : ℝ) ^ 5) :
    ∑ t ∈ routes π, weight t * (if a ∈ res t then expw U t else 0)
      ≤ 2 * Real.exp 1 * (n : ℝ) ^ (17 / 100 : ℝ) := by
  have hM : 0 ≤ Real.exp 1 * (n : ℝ) ^ (17 / 100 : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  cases a with
  | inr y =>
    refine (expw_token_le hn π y hU).trans ?_
    linarith
  | inl a =>
    refine (weight_sum_arc_le π a (expw U) fun t =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
    obtain ⟨v, i⟩ := a
    have h1 := expw_leg1_le hn π v i hU
    set U' := univ.filter fun r => sig π.symm r ∈ U with hU'
    have hU'c : (U'.card : ℝ) ≤ 200 * (n : ℝ) ^ 5 := by
      refine le_trans ?_ hU
      exact_mod_cast card_le_card_of_injOn (sig π.symm)
        (fun r hr => (mem_filter.1 hr).2) (sig_injective _).injOn
    have h2 := expw_leg1_le hn π.symm (flip1 v i) i hU'c
    have h3 : arev (v, i) = (flip1 v i, i) := rfl
    have h4 : (∑ t ∈ routes π.symm, weight t * (if arev (v, i) ∈ arcs t.1 t.2.1 then
          expw U (rrev π.symm t) else 0))
        = ∑ t ∈ routes π.symm, weight t * (if (flip1 v i, i) ∈ arcs t.1 t.2.1 then
          expw U' t else 0) := by
      refine sum_congr rfl fun t ht => ?_
      rw [expw_rrev π.symm ht, h3]
    linarith

/-! ### The hypotheses of the packing theorem -/

theorem cube_hyp (hn : Big n) (π : Equiv.Perm (Finset (Fin n))) :
    (cubeSetup π).Hyp 700 (2 * Real.exp 1) := by
  have h1000 := hn.ge
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbase : (cubeSetup π).Base := by
    refine ⟨hx, fun E => ⟨.inr E.1.1, inr_mem_res.2 rfl⟩, fun E => weight_nonneg _, fun a => ?_⟩
    have := load_le π a
    have h := sum_cube π a (fun _ => 1)
    simp only [mul_one] at h
    exact h.le.trans this
  refine { hbase with size := fun E => ?_, h_le := fun F a => ?_, moment := fun a U hU => ?_ }
  · change ((res E.1).card : ℝ) ≤ 2 * (n : ℝ)
    obtain ⟨_, _, h3, h4, _⟩ := mem_routes.1 E.2
    have h1 := card_res_le (t := E.1)
    have h5 := h3.2
    have h6 := h4.2
    exact_mod_cast (show (res E.1).card ≤ 2 * n by omega)
  · have h1 : ∑ b ∈ (cubeSetup π).s F, (cubeSetup π).d a b
        = ∑ E : routes π, if a ∈ res E.1 then weight E.1 * shared F.1 a E.1 else 0 := by
      have h2 : ∑ b ∈ res F.1, (cubeSetup π).d a b
          = ∑ b ∈ (res F.1).erase a, ∑ E : routes π,
              if a ∈ res E.1 ∧ b ∈ res E.1 then weight E.1 else 0 := by
        rw [← sum_erase (res F.1) (f := fun b => (cubeSetup π).d a b) (a := a)
          (ite_eq_left rfl)]
        refine sum_congr rfl fun b hb => ?_
        exact ite_eq_right (Ne.symm (mem_erase.1 hb).1)
      change ∑ b ∈ res F.1, (cubeSetup π).d a b = _
      rw [h2, sum_comm]
      refine sum_congr rfl fun E _ => ?_
      split
      · rename_i ha
        simp only [ha, true_and]
        rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm, shared]
      · rename_i ha
        simp [ha]
    rw [h1, sum_cube π a (shared F.1 a)]
    exact sum_shared_le (by omega) π F.2 a
  · change (∑ E : routes π, if a ∈ res E.1 then weight E.1 * expw U E.1 else 0) ≤ _
    rw [sum_cube π a (expw U)]
    exact sum_expw_le hn π a hU

end SzymanskiRouting
