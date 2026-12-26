import Conjectures.SzymanskiAlmostAll.Abstract
import Conjectures.SzymanskiAlmostAll.Legs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The two-phase routes of a hypercube permutation

A labelled route of the request `x` chooses an intermediate vertex and an order
for the coordinates on each of the two shortest legs, keeping the outcomes whose
two lengths lie in `[n / 3, 2 n / 3]` (section 1 of the written proof).
-/

namespace SzymanskiRouting

open Finset
open scoped symmDiff

variable {n : ℕ}

/-- A route: the source and the two lists of flipped coordinates. -/
abbrev Raw (n : ℕ) : Type := Finset (Fin n) × List (Fin n) × List (Fin n)

/-- The retained leg lengths. -/
def Ok (n m : ℕ) : Prop := n ≤ 3 * m ∧ 3 * m ≤ 2 * n

instance (n m : ℕ) : Decidable (Ok n m) := inferInstanceAs (Decidable (_ ∧ _))

/-- The labelled routes of the permutation `π`. -/
def routes (π : Equiv.Perm (Finset (Fin n))) : Finset (Raw n) :=
  univ.biUnion fun x => univ.biUnion fun z =>
    if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
      {x} ×ˢ (seqs (x ∆ z) (x ∆ z).card ×ˢ seqs (z ∆ π x) (z ∆ π x).card)
    else ∅

/-- The sampling probability of a route. -/
noncomputable def weight (t : Raw n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ / ((t.2.1.length.factorial : ℝ) * t.2.2.length.factorial)

theorem weight_nonneg (t : Raw n) : 0 ≤ weight t := by
  unfold weight; positivity

theorem seq_toFinset {D : Finset (Fin n)} {l : List (Fin n)} (h : Seq D D.card l) :
    l.toFinset = D := by
  refine eq_of_subset_of_card_le (fun j hj => h.2.2 j (List.mem_toFinset.1 hj)) ?_
  rw [List.toFinset_card_of_nodup h.2.1, h.1]

theorem seq_endpt {x z : Finset (Fin n)} {l : List (Fin n)} (h : Seq (x ∆ z) (x ∆ z).card l) :
    endpt x l = z := by
  rw [endpt_eq_symmDiff _ h.2.1, seq_toFinset h, symmDiff_symmDiff_cancel_left]

theorem mem_routes {π : Equiv.Perm (Finset (Fin n))} {t : Raw n} :
    t ∈ routes π ↔ t.2.1.Nodup ∧ t.2.2.Nodup ∧ Ok n t.2.1.length ∧ Ok n t.2.2.length ∧
      endpt (endpt t.1 t.2.1) t.2.2 = π t.1 := by
  obtain ⟨x, l1, l2⟩ := t
  simp only [routes, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨y, z, h⟩
    split at h
    swap
    · simp at h
    rename_i hok
    simp only [mem_product, mem_singleton, mem_seqs] at h
    obtain ⟨rfl, h1, h2⟩ := h
    refine ⟨h1.2.1, h2.2.1, h1.1 ▸ hok.1, h2.1 ▸ hok.2, ?_⟩
    rw [seq_endpt h1, seq_endpt h2]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨x, endpt x l1, ?_⟩
    have e1 : x ∆ endpt x l1 = l1.toFinset := by
      rw [endpt_eq_symmDiff _ h1, symmDiff_symmDiff_cancel_left]
    have e2 : endpt x l1 ∆ π x = l2.toFinset := by
      rw [← h5, endpt_eq_symmDiff (endpt x l1) h2, symmDiff_symmDiff_cancel_left]
    have c1 := List.toFinset_card_of_nodup h1
    have c2 := List.toFinset_card_of_nodup h2
    rw [e1, e2, c1, c2, ite_eq_left ⟨h3, h4⟩]
    simp only [mem_product, mem_singleton, mem_seqs, true_and]
    exact ⟨⟨rfl, h1, fun j hj => List.mem_toFinset.2 hj⟩,
      ⟨rfl, h2, fun j hj => List.mem_toFinset.2 hj⟩⟩

theorem sum_routes (π : Equiv.Perm (Finset (Fin n))) (G : Raw n → ℝ) :
    ∑ t ∈ routes π, G t = ∑ x, ∑ z, if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
      ∑ l1 ∈ seqs (x ∆ z) (x ∆ z).card, ∑ l2 ∈ seqs (z ∆ π x) (z ∆ π x).card, G (x, l1, l2)
      else 0 := by
  have hmem : ∀ x z (t : Raw n), t ∈ (if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
      {x} ×ˢ (seqs (x ∆ z) (x ∆ z).card ×ˢ seqs (z ∆ π x) (z ∆ π x).card)
      else (∅ : Finset (Raw n))) → t.1 = x ∧ endpt x t.2.1 = z := by
    intro x z t h
    split at h
    swap
    · simp at h
    simp only [mem_product, mem_singleton, mem_seqs] at h
    exact ⟨h.1, seq_endpt h.2.1⟩
  rw [routes, sum_biUnion]
  swap
  · intro x _ y _ hxy
    refine disjoint_left.2 fun t hx hy => hxy ?_
    obtain ⟨z, _, hz⟩ := mem_biUnion.1 hx
    obtain ⟨z', _, hz'⟩ := mem_biUnion.1 hy
    rw [← (hmem x z t hz).1, (hmem y z' t hz').1]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_biUnion]
  swap
  · intro z _ z' _ hz
    refine disjoint_left.2 fun t h h' => hz ?_
    rw [← (hmem x z t h).2, (hmem x z' t h').2]
  refine sum_congr rfl fun z _ => ?_
  split
  · rw [sum_product, sum_singleton, sum_product]
  · rw [sum_empty]

/-- The expectation over the two orders, for a fixed source and intermediate vertex. -/
noncomputable def E2 (π : Equiv.Perm (Finset (Fin n))) (x z : Finset (Fin n))
    (G : List (Fin n) → List (Fin n) → ℝ) : ℝ :=
  av (x ∆ z) (x ∆ z).card fun l1 => av (z ∆ π x) (z ∆ π x).card fun l2 => G l1 l2

theorem sum_weight_mul (π : Equiv.Perm (Finset (Fin n))) (G : Raw n → ℝ) :
    ∑ t ∈ routes π, weight t * G t = ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z,
      if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
        E2 π x z (fun l1 l2 => G (x, l1, l2)) else 0 := by
  rw [sum_routes, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  split
  swap
  · rw [mul_zero]
  have hw : ∀ l1 ∈ seqs (x ∆ z) (x ∆ z).card, ∀ l2 ∈ seqs (z ∆ π x) (z ∆ π x).card,
      weight (x, l1, l2) * G (x, l1, l2) = ((2 : ℝ) ^ n)⁻¹ *
        (G (x, l1, l2) / ((z ∆ π x).card.factorial : ℝ) / ((x ∆ z).card.factorial : ℝ)) := by
    intro l1 h1 l2 h2
    unfold weight
    rw [(mem_seqs.1 h1).1, (mem_seqs.1 h2).1]
    ring
  rw [sum_congr rfl fun l1 h1 => sum_congr rfl fun l2 h2 => hw l1 h1 l2 h2]
  simp only [← mul_sum]
  congr 1
  rw [E2, av_eq_sum le_rfl, Nat.descFactorial_self, sum_div]
  refine sum_congr rfl fun l1 _ => ?_
  rw [av_eq_sum le_rfl, Nat.descFactorial_self]
  simp only [sum_div]

/-! ### Reversal -/

/-- Reversing a route gives a route of the inverse permutation. -/
def rrev (π : Equiv.Perm (Finset (Fin n))) (t : Raw n) : Raw n :=
  (π t.1, t.2.2.reverse, t.2.1.reverse)

theorem rrev_mem {π : Equiv.Perm (Finset (Fin n))} {t : Raw n} (ht : t ∈ routes π) :
    rrev π t ∈ routes π.symm := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_routes.1 ht
  refine mem_routes.2 ⟨List.nodup_reverse.2 h2, List.nodup_reverse.2 h1,
    by simpa [rrev] using h4, by simpa [rrev] using h3, ?_⟩
  simp only [rrev]
  rw [← h5, endpt_reverse, endpt_reverse, h5, Equiv.symm_apply_apply]

theorem rrev_rrev (π : Equiv.Perm (Finset (Fin n))) (t : Raw n) :
    rrev π.symm (rrev π t) = t := by
  simp [rrev]

theorem sum_routes_rrev (π : Equiv.Perm (Finset (Fin n))) (f : Raw n → ℝ) :
    ∑ t ∈ routes π, f t = ∑ t ∈ routes π.symm, f (rrev π.symm t) := by
  have h2 : ∀ t : Raw n, rrev π (rrev π.symm t) = t := by
    intro t
    have := rrev_rrev π.symm t
    rwa [Equiv.symm_symm] at this
  refine sum_nbij' (rrev π) (rrev π.symm) (fun t ht => rrev_mem ht) (fun t ht => ?_)
    (fun t _ => rrev_rrev π t) (fun t _ => h2 t) (fun t _ => by rw [rrev_rrev])
  have := rrev_mem ht
  rwa [Equiv.symm_symm] at this

theorem weight_rrev (π : Equiv.Perm (Finset (Fin n))) (t : Raw n) :
    weight (rrev π t) = weight t := by
  simp [weight, rrev, mul_comm]

/-! ### Resources -/

/-- Directed arcs and one token for each request. -/
abbrev Res (n : ℕ) : Type := (Finset (Fin n) × Fin n) ⊕ Finset (Fin n)

/-- The arcs of a route. -/
def routeArcs (t : Raw n) : Finset (Finset (Fin n) × Fin n) :=
  (arcs t.1 t.2.1).toFinset ∪ (arcs (endpt t.1 t.2.1) t.2.2).toFinset

/-- The resources of a route. -/
def res (t : Raw n) : Finset (Res n) := (routeArcs t).image .inl ∪ {.inr t.1}

/-- The action of reversal on resources. -/
def sig (π : Equiv.Perm (Finset (Fin n))) : Res n → Res n :=
  Sum.map arev π

theorem sig_injective (π : Equiv.Perm (Finset (Fin n))) : Function.Injective (sig π) :=
  Sum.map_injective.2 ⟨arev_injective, π.injective⟩

theorem inl_mem_res {t : Raw n} {a : Finset (Fin n) × Fin n} :
    (.inl a : Res n) ∈ res t ↔ a ∈ arcs t.1 t.2.1 ∨ a ∈ arcs (endpt t.1 t.2.1) t.2.2 := by
  simp [res, routeArcs]

theorem inr_mem_res {t : Raw n} {y : Finset (Fin n)} : (.inr y : Res n) ∈ res t ↔ y = t.1 := by
  simp [res]

theorem res_rrev {π : Equiv.Perm (Finset (Fin n))} {t : Raw n} (ht : t ∈ routes π) :
    res (rrev π t) = (res t).image (sig π) := by
  obtain ⟨_, _, _, _, h5⟩ := mem_routes.1 ht
  have hz : endpt (π t.1) t.2.2.reverse = endpt t.1 t.2.1 := by
    rw [← h5, endpt_reverse]
  have h1 : (arcs (π t.1) t.2.2.reverse).toFinset
      = (arcs (endpt t.1 t.2.1) t.2.2).toFinset.image arev := by
    ext a
    rw [← h5, List.mem_toFinset, mem_arcs_reverse, mem_image]
    constructor
    · intro h
      exact ⟨_, List.mem_toFinset.2 h, arev_arev a⟩
    · rintro ⟨b, hb, rfl⟩
      rw [arev_arev]
      exact List.mem_toFinset.1 hb
  have h2 : (arcs (endpt t.1 t.2.1) t.2.1.reverse).toFinset
      = (arcs t.1 t.2.1).toFinset.image arev := by
    ext a
    rw [List.mem_toFinset, mem_arcs_reverse, mem_image]
    constructor
    · intro h
      exact ⟨_, List.mem_toFinset.2 h, arev_arev a⟩
    · rintro ⟨b, hb, rfl⟩
      rw [arev_arev]
      exact List.mem_toFinset.1 hb
  simp only [res, routeArcs, rrev, hz, h1, h2, image_union, image_image, image_singleton]
  rw [union_comm (image _ (arcs (endpt t.1 t.2.1) t.2.2).toFinset)]
  rfl

theorem card_res_le {t : Raw n} : (res t).card ≤ t.2.1.length + t.2.2.length + 1 := by
  refine (card_union_le _ _).trans (add_le_add (card_image_le.trans ?_) (by simp))
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · exact (List.toFinset_card_le _).trans (by simp)
  · exact (List.toFinset_card_le _).trans (by simp)

theorem thin_routeArcs {π : Equiv.Perm (Finset (Fin n))} {t : Raw n} (ht : t ∈ routes π) :
    Thin (routeArcs t) ∧ Thin ((routeArcs t).image arev) := by
  obtain ⟨h1, h2, _⟩ := mem_routes.1 ht
  exact ⟨thin_of_walks h1 h2, thin_arev_walks h1 h2⟩

/-! ### The uniform load -/

theorem arcs_translate (x : Finset (Fin n)) (l : List (Fin n)) (a : Finset (Fin n) × Fin n)
    (h : a ∈ arcs x l) : (a.1 ∆ x, a.2) ∈ arcs ∅ l := by
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 h
  have hkl : k < l.length := by simpa using hk
  rw [arcs_getElem _ _ _ hkl] at hka
  refine List.mem_iff_getElem.2 ⟨k, by simpa using hkl, ?_⟩
  rw [arcs_getElem _ _ _ hkl, ← hka]
  have key : ∀ (x y : Finset (Fin n)) (l : List (Fin n)), endpt x l ∆ y = endpt (x ∆ y) l := by
    intro x y l
    induction l generalizing x with
    | nil => rfl
    | cons j l ih =>
      simp only [endpt]
      rw [ih]
      congr 1
      simp only [flip1]
      exact symmDiff_right_comm _ _ _
  simp only
  rw [key, symmDiff_self, bot_eq_empty]

theorem dir_of_mem_arcs {v : Finset (Fin n)} {l : List (Fin n)} {a : Finset (Fin n) × Fin n}
    (h : a ∈ arcs v l) : a.2 ∈ l := by
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 h
  have hkl : k < l.length := by simpa using hk
  rw [arcs_getElem _ _ _ hkl] at hka
  rw [← hka]
  exact List.getElem_mem hkl

/-- A walk with distinct directions has one tail in each direction. -/
theorem arcs_tail_unique {v u u' : Finset (Fin n)} {l : List (Fin n)} {i : Fin n} (hl : l.Nodup)
    (h : (u, i) ∈ arcs v l) (h' : (u', i) ∈ arcs v l) : u = u' := by
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 h
  obtain ⟨k', hk', hka'⟩ := List.mem_iff_getElem.1 h'
  have hkl : k < l.length := by simpa using hk
  have hkl' : k' < l.length := by simpa using hk'
  rw [arcs_getElem _ _ _ hkl, Prod.mk.injEq] at hka
  rw [arcs_getElem _ _ _ hkl', Prod.mk.injEq] at hka'
  have : k = k' := (List.Nodup.getElem_inj_iff hl).1 (hka.2.trans hka'.2.symm)
  subst this
  exact hka.1.symm.trans hka'.1

theorem sum_translate (v : Finset (Fin n)) (i : Fin n) {l : List (Fin n)} (hl : l.Nodup) :
    (∑ x : Finset (Fin n), if (v, i) ∈ arcs x l then (1 : ℝ) else 0)
      ≤ if i ∈ l then 1 else 0 := by
  rw [sum_boole]
  split
  · have : (univ.filter fun x => (v, i) ∈ arcs x l).card ≤ 1 := by
      refine card_le_one.2 fun x hx y hy => ?_
      have h1 := arcs_translate _ _ _ (mem_filter.1 hx).2
      have h2 := arcs_translate _ _ _ (mem_filter.1 hy).2
      have := arcs_tail_unique hl h1 h2
      exact symmDiff_right_injective v this
    exact_mod_cast this
  · rename_i hi
    have : (univ.filter fun x => (v, i) ∈ arcs x l) = ∅ :=
      filter_eq_empty_iff.2 fun x _ h => hi (dir_of_mem_arcs h)
    simp [this]

theorem card_filter_mem (i : Fin n) :
    2 * (univ.filter fun D : Finset (Fin n) => i ∈ D).card = 2 ^ n := by
  have h1 : (univ.filter fun D : Finset (Fin n) => i ∈ D).card
      = (univ.filter fun D : Finset (Fin n) => ¬ i ∈ D).card := by
    refine card_nbij' (fun D => flip1 D i) (fun D => flip1 D i) ?_ ?_
      (fun D _ => flip1_flip1 D i) (fun D _ => flip1_flip1 D i)
    · intro D hD
      have := (mem_filter.1 hD).2
      simp [flip1, mem_symmDiff, this]
    · intro D hD
      have := (mem_filter.1 hD).2
      simp [flip1, mem_symmDiff, this]
  have h2 := card_filter_add_card_filter_not (s := univ) fun D : Finset (Fin n) => i ∈ D
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at h2
  omega

theorem symmDiff_sum (x : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ z, f (x ∆ z) = ∑ D, f D :=
  sum_nbij' (x ∆ ·) (x ∆ ·) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The first legs load one arc by at most one half. -/
theorem load_leg1 (π : Equiv.Perm (Finset (Fin n))) (v : Finset (Fin n)) (i : Fin n) :
    ∑ t ∈ routes π, weight t * (if (v, i) ∈ arcs t.1 t.2.1 then 1 else 0) ≤ 1 / 2 := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [sum_weight_mul]
  have h1 : ∀ x z : Finset (Fin n), (if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
      E2 π x z (fun l1 _ => if (v, i) ∈ arcs x l1 then 1 else 0) else 0)
      ≤ (fun D => av D D.card fun l => if (v, i) ∈ arcs x l then 1 else 0) (x ∆ z) := by
    intro x z
    have h0 : 0 ≤ av (x ∆ z) (x ∆ z).card fun l => if (v, i) ∈ arcs x l then (1 : ℝ) else 0 :=
      av_nonneg fun l => by split <;> norm_num
    split
    · refine av_mono fun l1 _ => ?_
      exact av_le_const le_rfl fun _ _ => le_rfl
    · exact h0
  have h2 : (∑ x : Finset (Fin n), ∑ z, if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
      E2 π x z (fun l1 _ => if (v, i) ∈ arcs x l1 then 1 else 0) else 0)
      ≤ ∑ D : Finset (Fin n), if i ∈ D then (1 : ℝ) else 0 := by
    refine (sum_le_sum fun x _ => sum_le_sum fun z _ => h1 x z).trans ?_
    rw [sum_congr rfl fun x _ => symmDiff_sum x
      (fun D => av D D.card fun l => if (v, i) ∈ arcs x l then 1 else 0), sum_comm]
    refine sum_le_sum fun D _ => ?_
    rw [← av_sum]
    refine av_le_const le_rfl fun l hl => ?_
    refine (sum_translate v i hl.2.1).trans (le_of_eq ?_)
    have : (i ∈ l) = (i ∈ D) := by
      rw [← seq_toFinset hl, List.mem_toFinset]
    simp only [this]
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 h2n.le)).trans ?_
  rw [sum_boole, inv_mul_le_iff₀ h2n]
  have := card_filter_mem i
  have : (2 : ℝ) * ((univ.filter fun D : Finset (Fin n) => i ∈ D).card : ℝ) = 2 ^ n := by
    exact_mod_cast this
  linarith

/-- Summing over the routes through an arc of the second leg is the same as summing
over the reversed routes through the reversed arc of the first leg. -/
theorem sum_leg2 (π : Equiv.Perm (Finset (Fin n))) (a : Finset (Fin n) × Fin n)
    (G : Raw n → ℝ) :
    ∑ t ∈ routes π, weight t * (if a ∈ arcs (endpt t.1 t.2.1) t.2.2 then G t else 0)
      = ∑ t ∈ routes π.symm, weight t *
        (if arev a ∈ arcs t.1 t.2.1 then G (rrev π.symm t) else 0) := by
  rw [sum_routes_rrev]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨x, l1, l2⟩ := t
  obtain ⟨_, _, _, _, h5⟩ := mem_routes.1 ht
  rw [weight_rrev]
  have : (a ∈ arcs (endpt (rrev π.symm (x, l1, l2)).1 (rrev π.symm (x, l1, l2)).2.1)
      (rrev π.symm (x, l1, l2)).2.2) = (arev a ∈ arcs x l1) := by
    refine propext ?_
    change a ∈ arcs (endpt (π.symm x) l2.reverse) l1.reverse ↔ _
    have hz : endpt (π.symm x) l2.reverse = endpt x l1 := by
      rw [← h5, endpt_reverse]
    rw [hz, mem_arcs_reverse]
  simp only [this]

/-! ### Legs with fixed endpoints -/

/-- The number of arcs of `F` on a leg. -/
theorem av_hit_leg {D : Finset (Fin n)} (hD : 100 ≤ D.card)
    {F : Finset (Finset (Fin n) × Fin n)} (hF : Thin F) (hF' : Thin (F.image arev))
    (v : Finset (Fin n)) : av D D.card (hit F v) ≤ 64 / D.card := by
  set m := D.card with hm
  set h := (m + 1) / 2 with hh
  have h1 : av D m (hit F v) = av D m (fun l => hit F v (l.take h))
      + av D m (fun l => hit (F.image arev) (v ∆ D) (l.reverse.take (m - h))) := by
    rw [← av_add]
    exact av_congr fun l hl => hit_halves F v hl h
  have h2 : av D m (fun l => hit F v (l.take h)) = av D h (hit F v) := by
    have := av_take (A := D) (a := h) (b := m - h) (by omega) (hit F v)
    rwa [show h + (m - h) = m by omega] at this
  have h3 : av D m (fun l => hit (F.image arev) (v ∆ D) (l.reverse.take (m - h)))
      = av D (m - h) (hit (F.image arev) (v ∆ D)) := by
    rw [av_reverse (le_of_eq hm) (fun l => hit (F.image arev) (v ∆ D) (l.take (m - h)))]
    have := av_take (A := D) (a := m - h) (b := h) (by omega) (hit (F.image arev) (v ∆ D))
    rwa [show m - h + h = m by omega] at this
  rw [h1, h2, h3]
  have h4 := av_hit_le (A := D) (m := h) hD (by omega) hF v
  have h5 := av_hit_le (A := D) (m := m - h) hD (by omega) hF' (v ∆ D)
  rw [← hm] at h4 h5
  have : (64 : ℝ) / m = 32 / m + 32 / m := by ring
  linarith

/-- The sixteen counts of the two halves of a leg, modulo eight. -/
noncomputable def legZ (F : Finset (Finset (Fin n) × Fin n)) (v D : Finset (Fin n))
    (l : List (Fin n)) (j : Fin 8 × Bool) : ℕ :=
  if j.2 then hmod F j.1 v (l.take ((D.card + 1) / 2))
  else hmod (F.image arev) j.1 (v ∆ D) (l.reverse.take (D.card - (D.card + 1) / 2))

theorem sum_hmod_eq (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) : ∑ r : Fin 8, (hmod F r v l : ℝ) = hit F v l := by
  rw [hit_eq_sum_hmod, ← Fin.sum_univ_eq_sum_range (fun r => (hmod F r v l : ℝ))]

theorem sum_legZ (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    {D : Finset (Fin n)} {l : List (Fin n)} (hl : Seq D D.card l) :
    ∑ j, (legZ F v D l j : ℝ) = hit F v l := by
  rw [Fintype.sum_prod_type, hit_halves F v hl ((D.card + 1) / 2), ← sum_hmod_eq,
    ← sum_hmod_eq, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp [legZ]

/-- Exponential moments of the sixteen counts. -/
theorem av_pow_legZ_le {D : Finset (Fin n)} {F : Finset (Finset (Fin n) × Fin n)}
    {q p : ℝ} {K0 : ℕ} (hq : 1 ≤ q) (hp0 : 0 ≤ p)
    (hp : ∀ a, K0 ≤ a → (F.card : ℝ) * pstep a 7 ≤ p) (hK0 : K0 ≤ D.card / 2)
    (hD : (q - 1) * p * D.card ≤ 1) (v : Finset (Fin n)) (j : Fin 8 × Bool) :
    av D D.card (fun l => q ^ legZ F v D l j) ≤ q * Real.exp 1 := by
  set m := D.card with hm
  set h := (m + 1) / 2 with hh
  have hbase : 1 ≤ 1 + (q - 1) * p := by
    have := mul_nonneg (sub_nonneg.2 hq) hp0
    linarith
  have hexp : ∀ k, k ≤ m → q * (1 + (q - 1) * p) ^ (k / 8) ≤ q * Real.exp 1 := by
    intro k hk
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h1 : 1 + (q - 1) * p ≤ Real.exp ((q - 1) * p) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ hD
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.2 hq) hp0)
    exact_mod_cast (show k / 8 ≤ m by omega)
  obtain ⟨r, b⟩ := j
  cases b
  · have h1 : av D m (fun l => q ^ legZ F v D l (r, false))
        = av D (m - h) (fun l => q ^ hmod (F.image arev) r (v ∆ D) l) := by
      have e : (fun l => q ^ legZ F v D l (r, false))
          = fun l => q ^ hmod (F.image arev) r (v ∆ D) (l.reverse.take (m - h)) := by
        funext l
        simp [legZ, ← hm, ← hh]
      rw [e, av_reverse (le_of_eq hm)
        (fun l => q ^ hmod (F.image arev) r (v ∆ D) (l.take (m - h)))]
      have := av_take (A := D) (a := m - h) (b := h) (by omega)
        (fun l => q ^ hmod (F.image arev) r (v ∆ D) l)
      rwa [show m - h + h = m by omega] at this
    rw [h1]
    refine (av_pow_hmod_le (K0 := K0) hq hp0 (fun a ha => ?_) r.isLt (m - h) D (v ∆ D)
      (by omega)).trans (hexp _ (by omega))
    rw [card_image_of_injective _ arev_injective]
    exact hp a ha
  · have h1 : av D m (fun l => q ^ legZ F v D l (r, true))
        = av D h (fun l => q ^ hmod F r v l) := by
      have e : (fun l => q ^ legZ F v D l (r, true))
          = fun l => q ^ hmod F r v (l.take h) := by
        funext l
        simp [legZ, ← hm, ← hh]
      rw [e]
      have := av_take (A := D) (a := h) (b := m - h) (by omega) (fun l => q ^ hmod F r v l)
      rwa [show h + (m - h) = m by omega] at this
    rw [h1]
    exact (av_pow_hmod_le hq hp0 hp r.isLt h D v (by omega)).trans (hexp _ (by omega))

/-- The arithmetic-geometric mean inequality for thirty-two counts. -/
theorem rpow_le_amgm {x : ℝ} (hx : 1 ≤ x) {c : ℝ} (Z : (Fin 8 × Bool) ⊕ (Fin 8 × Bool) → ℕ)
    (hc : c ≤ 2 + ∑ j, (Z j : ℝ)) :
    x ^ (c / 200) ≤ x ^ (1 / 100 : ℝ) * ((∑ j, (x ^ (4 / 25 : ℝ)) ^ Z j) / 32) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  set y : (Fin 8 × Bool) ⊕ (Fin 8 × Bool) → ℝ := fun j => (Z j : ℝ) * (Real.log x / 200) with hy
  have h1 : x ^ (c / 200) ≤ x ^ (1 / 100 : ℝ) * Real.exp (∑ j, y j) := by
    have e : x ^ (1 / 100 : ℝ) * Real.exp (∑ j, y j) = x ^ ((2 + ∑ j, (Z j : ℝ)) / 200) := by
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add, hy]
      simp only [← sum_mul]
      ring_nf
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : Real.exp (∑ j, y j) ≤ (∑ j, (x ^ (4 / 25 : ℝ)) ^ Z j) / 32 := by
    have h3 := convexOn_exp.map_sum_le (t := univ)
      (w := fun _ : (Fin 8 × Bool) ⊕ (Fin 8 × Bool) => (1 / 32 : ℝ))
      (p := fun j => 32 * y j) (fun _ _ => by norm_num)
      (by simp [card_univ]) (fun _ _ => Set.mem_univ _)
    have e1 : ∑ j, (1 / 32 : ℝ) • (32 * y j) = ∑ j, y j := by
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul]; ring
    have e2 : ∑ j, (1 / 32 : ℝ) • Real.exp (32 * y j)
        = (∑ j, (x ^ (4 / 25 : ℝ)) ^ Z j) / 32 := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, Real.rpow_def_of_pos hx0, ← Real.exp_nat_mul, hy]
      simp only
      rw [show (32 : ℝ) * ((Z j : ℝ) * (Real.log x / 200))
        = (Z j : ℝ) * (Real.log x * (4 / 25)) by ring]
      ring
    rw [e1, e2] at h3
    exact h3
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _))

/-! ### Anchoring an arc on the first leg -/

/-- The nodup lists, grouped by their length. -/
theorem sum_over_intermediate (x : Finset (Fin n)) (f : Finset (Fin n) → List (Fin n) → ℝ) :
    ∑ z, ∑ l ∈ seqs (x ∆ z) (x ∆ z).card, f z l
      = ∑ m ∈ range (n + 1), ∑ l ∈ seqs univ m, f (endpt x l) l := by
  have h1 : ∀ z, ∑ l ∈ seqs (x ∆ z) (x ∆ z).card, f z l
      = ∑ l ∈ seqs (x ∆ z) (x ∆ z).card, f (endpt x l) l := by
    intro z
    refine sum_congr rfl fun l hl => ?_
    rw [seq_endpt (mem_seqs.1 hl)]
  rw [sum_congr rfl fun z _ => h1 z, symmDiff_sum x
    (fun D => ∑ l ∈ seqs D D.card, f (endpt x l) l), ← sum_biUnion, ← sum_biUnion]
  · congr 1
    ext l
    simp only [mem_biUnion, mem_univ, true_and, mem_range, mem_seqs]
    constructor
    · rintro ⟨D, hD⟩
      refine ⟨l.length, ?_, rfl, hD.2.1, fun _ _ => mem_univ _⟩
      have := List.Nodup.length_le_card hD.2.1
      rw [Fintype.card_fin] at this
      omega
    · rintro ⟨m, _, h⟩
      exact ⟨l.toFinset, (List.toFinset_card_of_nodup h.2.1).symm, h.2.1,
        fun _ hj => List.mem_toFinset.2 hj⟩
  · intro a _ b _ hab
    refine disjoint_left.2 fun l ha hb => hab ?_
    rw [← (mem_seqs.1 ha).1, (mem_seqs.1 hb).1]
  · intro a _ b _ hab
    refine disjoint_left.2 fun l ha hb => hab ?_
    rw [← seq_toFinset (mem_seqs.1 ha), seq_toFinset (mem_seqs.1 hb)]

/-- The list through the arc with `t` around it. -/
def ins (t : List (Fin n)) (s : ℕ) (i : Fin n) : List (Fin n) := t.take s ++ i :: t.drop s

theorem mem_arcs_iff_getElem (x v : Finset (Fin n)) (i : Fin n) (l : List (Fin n)) :
    (v, i) ∈ arcs x l ↔ ∃ (k : ℕ) (_ : k < l.length), endpt x (l.take k) = v ∧ l[k] = i := by
  constructor
  · intro h
    obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 h
    have hkl : k < l.length := by simpa using hk
    rw [arcs_getElem _ _ _ hkl, Prod.mk.injEq] at hka
    exact ⟨k, hkl, hka⟩
  · rintro ⟨k, hk, h⟩
    refine List.mem_iff_getElem.2 ⟨k, by simpa using hk, ?_⟩
    rw [arcs_getElem _ _ _ hk, Prod.mk.injEq]
    exact h

theorem sum_anchor (v : Finset (Fin n)) (i : Fin n) (m : ℕ) (hm : 0 < m)
    (f : Finset (Fin n) → List (Fin n) → ℝ) :
    ∑ x, ∑ l ∈ seqs univ m, (if (v, i) ∈ arcs x l then f x l else 0)
      = ∑ s ∈ range m, ∑ t ∈ seqs (univ.erase i) (m - 1),
          f (v ∆ (t.take s).toFinset) (ins t s i) := by
  have key : ∀ s ∈ range m, ∀ t ∈ seqs (univ.erase i) (m - 1),
      (ins t s i ∈ seqs univ m) ∧ (v, i) ∈ arcs (v ∆ (t.take s).toFinset) (ins t s i)
        ∧ (ins t s i).idxOf i = s ∧ (ins t s i).erase i = t := by
    intro s hs t ht
    have hs' := mem_range.1 hs
    obtain ⟨h1, h2, h3⟩ := mem_seqs.1 ht
    have hi : i ∉ t := fun h => (mem_erase.1 (h3 i h)).1 rfl
    have hit : i ∉ t.take s := fun h => hi (List.mem_of_mem_take h)
    have hsl : (t.take s).length = s := by
      rw [List.length_take]; omega
    have hnd : (ins t s i).Nodup := by
      refine (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ?_)
      rw [List.take_append_drop]
      exact ⟨hi, h2⟩
    have hlen : (ins t s i).length = m := by
      simp only [ins, List.length_append, List.length_cons, List.length_take,
        List.length_drop]
      omega
    refine ⟨mem_seqs.2 ⟨hlen, hnd, fun _ _ => mem_univ _⟩, ?_, ?_, ?_⟩
    · refine (mem_arcs_iff_getElem _ _ _ _).2 ⟨s, by omega, ?_, ?_⟩
      · have e : (ins t s i).take s = t.take s := List.take_left' hsl
        rw [e, endpt_eq_symmDiff _ (h2.sublist (List.take_sublist _ _)),
          symmDiff_symmDiff_cancel_right]
      · simp only [ins]
        rw [List.getElem_append_right hsl.le]
        simp [hsl]
    · rw [ins, List.idxOf_append_of_notMem hit, hsl, List.idxOf_cons_self, add_zero]
    · rw [ins, List.erase_append_right _ hit, List.erase_cons_head, List.take_append_drop]
  have back : ∀ x, ∀ l ∈ seqs (univ : Finset (Fin n)) m, (v, i) ∈ arcs x l →
      l.idxOf i < m ∧ l.erase i ∈ seqs (univ.erase i) (m - 1) ∧ ins (l.erase i) (l.idxOf i) i = l
        ∧ v ∆ ((l.erase i).take (l.idxOf i)).toFinset = x := by
    intro x l hl h
    obtain ⟨h1, h2, _⟩ := mem_seqs.1 hl
    obtain ⟨k, hk, hkv, hki⟩ := (mem_arcs_iff_getElem _ _ _ _).1 h
    have hil : i ∈ l := hki ▸ List.getElem_mem hk
    have hidx : l.idxOf i = k := by
      rw [← hki]; exact h2.idxOf_getElem k hk
    have he : l.erase i = l.take k ++ l.drop (k + 1) := by
      rw [List.erase_eq_eraseIdx_of_idxOf hidx, List.eraseIdx_eq_take_drop_succ]
    have htl : (l.take k).length = k := by
      rw [List.length_take]; omega
    have ht1 : (l.erase i).take k = l.take k := by
      rw [he]; exact List.take_left' htl
    have ht2 : (l.erase i).drop k = l.drop (k + 1) := by
      rw [he]; exact List.drop_left' htl
    refine ⟨by omega, mem_seqs.2 ⟨?_, h2.erase i, fun j hj => ?_⟩, ?_, ?_⟩
    · rw [List.length_erase_of_mem hil, h1]
    · exact mem_erase.2 ⟨((h2.mem_erase_iff).1 hj).1, mem_univ _⟩
    · rw [hidx, ins, ht1, ht2, ← hki, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    · rw [hidx, ht1, ← hkv, endpt_eq_symmDiff _ (h2.sublist (List.take_sublist _ _)),
        symmDiff_symmDiff_cancel_right]
  rw [← sum_product' univ (seqs univ m)
      (fun x l => if (v, i) ∈ arcs x l then f x l else 0), ← sum_filter,
    ← sum_product' (range m) (seqs (univ.erase i) (m - 1))
      (fun s t => f (v ∆ (t.take s).toFinset) (ins t s i))]
  symm
  refine sum_nbij' (fun q => (v ∆ (q.2.take q.1).toFinset, ins q.2 q.1 i))
    (fun r => (r.2.idxOf i, r.2.erase i)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s, t⟩ hq
    obtain ⟨hs, ht⟩ := mem_product.1 hq
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, (key s hs t ht).1⟩, (key s hs t ht).2.1⟩
  · rintro ⟨x, l⟩ hr
    obtain ⟨hr, h⟩ := mem_filter.1 hr
    have := back x l (mem_product.1 hr).2 h
    exact mem_product.2 ⟨mem_range.2 this.1, this.2.1⟩
  · rintro ⟨s, t⟩ hq
    obtain ⟨hs, ht⟩ := mem_product.1 hq
    simp only [(key s hs t ht).2.2.1, (key s hs t ht).2.2.2]
  · rintro ⟨x, l⟩ hr
    obtain ⟨hr, h⟩ := mem_filter.1 hr
    have := back x l (mem_product.1 hr).2 h
    simp only [this.2.2.1, this.2.2.2]

/-- The sum over the routes whose first leg contains a given arc. -/
theorem anchor_le (hn : 0 < n) (π : Equiv.Perm (Finset (Fin n))) (v : Finset (Fin n))
    (i : Fin n) (G : Raw n → ℝ) (hG : ∀ t, 0 ≤ G t) (c : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ m, Ok n m → ∑ s ∈ range m, c m s ≤ B)
    (h : ∀ m, Ok n m → ∀ s < m, av (univ.erase i) (m - 1) (fun t =>
      let x := v ∆ (t.take s).toFinset
      let l1 := ins t s i
      let z := endpt x l1
      if Ok n (z ∆ π x).card then
        av (z ∆ π x) (z ∆ π x).card (fun l2 => G (x, l1, l2)) else 0) ≤ c m s) :
    ∑ t ∈ routes π, weight t * (if (v, i) ∈ arcs t.1 t.2.1 then G t else 0) ≤ B / n := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set H : Finset (Fin n) → List (Fin n) → ℝ := fun x l =>
    if Ok n l.length then (if Ok n (endpt x l ∆ π x).card then
      av (endpt x l ∆ π x) (endpt x l ∆ π x).card (fun l2 => G (x, l, l2)) else 0) else 0 with hH
  have h1 : ∑ t ∈ routes π, weight t * (if (v, i) ∈ arcs t.1 t.2.1 then G t else 0)
      = ((2 : ℝ) ^ n)⁻¹ * ∑ m ∈ range (n + 1), (∑ x, ∑ l ∈ seqs univ m,
          (if (v, i) ∈ arcs x l then H x l else 0)) / (m.factorial : ℝ) := by
    rw [sum_weight_mul]
    congr 1
    have h2 : ∀ x : Finset (Fin n), (∑ z, if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
          E2 π x z (fun l1 l2 => if (v, i) ∈ arcs x l1 then G (x, l1, l2) else 0) else 0)
        = ∑ m ∈ range (n + 1), ∑ l ∈ seqs univ m,
            (if (v, i) ∈ arcs x l then H x l else 0) / (m.factorial : ℝ) := by
      intro x
      have h3 : ∀ z : Finset (Fin n), (if Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card then
            E2 π x z (fun l1 l2 => if (v, i) ∈ arcs x l1 then G (x, l1, l2) else 0) else 0)
          = ∑ l ∈ seqs (x ∆ z) (x ∆ z).card, (if Ok n l.length ∧ Ok n (z ∆ π x).card then
              (if (v, i) ∈ arcs x l then
                av (z ∆ π x) (z ∆ π x).card (fun l2 => G (x, l, l2)) else 0)
              else 0) / (l.length.factorial : ℝ) := by
        intro z
        have h4 : ∀ l ∈ seqs (x ∆ z) (x ∆ z).card, l.length = (x ∆ z).card :=
          fun l hl => (mem_seqs.1 hl).1
        rw [sum_congr rfl fun l hl => by rw [h4 l hl]]
        by_cases hok : Ok n (x ∆ z).card ∧ Ok n (z ∆ π x).card
        swap
        · simp only [ite_eq_right hok, zero_div, sum_const_zero]
        simp only [ite_eq_left hok]
        rw [E2, av_eq_sum le_rfl, Nat.descFactorial_self, ← sum_div]
        refine congrArg (· / _) (sum_congr rfl fun l _ => ?_)
        split
        · rfl
        · exact av_const le_rfl _
      rw [sum_congr rfl fun z _ => h3 z, sum_over_intermediate x (fun z l =>
        (if Ok n l.length ∧ Ok n (z ∆ π x).card then
          (if (v, i) ∈ arcs x l then av (z ∆ π x) (z ∆ π x).card (fun l2 => G (x, l, l2)) else 0)
          else 0) / (l.length.factorial : ℝ))]
      refine sum_congr rfl fun m _ => sum_congr rfl fun l hl => ?_
      rw [(mem_seqs.1 hl).1, hH]
      simp only [(mem_seqs.1 hl).1]
      congr 1
      by_cases ha : (v, i) ∈ arcs x l
      · simp only [ite_eq_left ha, ite_and]
      · simp only [ite_eq_right ha, ite_self]
    rw [sum_congr rfl fun x _ => h2 x, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun x _ => (sum_div _ _ _).symm
  have h5 : ∀ m ∈ range (n + 1), (∑ x, ∑ l ∈ seqs univ m,
      (if (v, i) ∈ arcs x l then H x l else 0)) / (m.factorial : ℝ)
      ≤ (n.choose m : ℝ) * (B / n) := by
    intro m hm
    have hmn : m ≤ n := by have := mem_range.1 hm; omega
    have hrhs : 0 ≤ (n.choose m : ℝ) * (B / n) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg hB hnR.le)
    by_cases hok : Ok n m
    swap
    · have : (∑ x, ∑ l ∈ seqs univ m, (if (v, i) ∈ arcs x l then H x l else 0)) = 0 := by
        refine sum_eq_zero fun x _ => sum_eq_zero fun l hl => ?_
        rw [hH]
        simp only [(mem_seqs.1 hl).1, ite_eq_right hok, ite_self]
      rw [this, zero_div]
      exact hrhs
    have hm0 : 0 < m := by
      have := hok.1; omega
    have hcard : (univ.erase i : Finset (Fin n)).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [sum_anchor v i m hm0]
    have h6 : ∀ s ∈ range m, (∑ t ∈ seqs (univ.erase i) (m - 1),
        H (v ∆ (t.take s).toFinset) (ins t s i))
        ≤ ((n - 1).descFactorial (m - 1) : ℝ) * c m s := by
      intro s hs
      have hpos : (0 : ℝ) < ((n - 1).descFactorial (m - 1) : ℝ) := by
        have : 0 < (n - 1).descFactorial (m - 1) := Nat.descFactorial_pos.2 (by omega)
        exact_mod_cast this
      have h7 := h m hok s (mem_range.1 hs)
      rw [av_eq_sum (by rw [hcard]; omega), hcard, div_le_iff₀ hpos, mul_comm] at h7
      refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) h7
      have hlen : (ins t s i).length = m := by
        have := (mem_seqs.1 ht).1
        simp only [ins, List.length_append, List.length_cons, List.length_take, List.length_drop]
        omega
      rw [hH]
      simp only [hlen, ite_eq_left hok]
    have h8 : ((n - 1).descFactorial (m - 1) : ℝ) / (m.factorial : ℝ) = (n.choose m : ℝ) / n := by
      have h9 : n * (n - 1).descFactorial (m - 1) = m.factorial * n.choose m := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        obtain ⟨n', rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Nat.succ_descFactorial_succ]
        simp
      have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      rw [div_eq_div_iff hf.ne' hnR.ne']
      have : (n : ℝ) * ((n - 1).descFactorial (m - 1) : ℝ)
          = (m.factorial : ℝ) * (n.choose m : ℝ) := by exact_mod_cast h9
      linear_combination this
    have h10 := sum_le_sum h6
    rw [← mul_sum] at h10
    have h11 := h10.trans (mul_le_mul_of_nonneg_left (hc m hok) (Nat.cast_nonneg _))
    refine (div_le_div_of_nonneg_right h11 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mul_div_right_comm, h8]
    ring
  rw [h1]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h5) (inv_nonneg.2 h2n.le)).trans (le_of_eq ?_)
  have h12 : (∑ m ∈ range (n + 1), (n.choose m : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← sum_mul, h12]
  field_simp

end SzymanskiRouting
