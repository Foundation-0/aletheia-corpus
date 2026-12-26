import Conjectures.SzymanskiAlmostAll.Walk
import Mathlib.Data.Nat.Choose.Cast

/-!
# Visits of a random geodesic to a set of arcs

Expected number of visits to the arcs of a route (estimate (2) of the written
proof) and exponential moments of the visits to a polynomial set of arcs
(estimate (3)).
-/

namespace SzymanskiRouting

open Finset
open scoped symmDiff

variable {n : ℕ}

/-- The number of arcs of the walk which lie in `F`. -/
noncomputable def hit (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) : ℝ :=
  ∑ t ∈ range l.length, if ∃ a ∈ F, (arcs v l)[t]? = some a then 1 else 0

/-- The number of arcs of the walk in `F` at positions `r` modulo eight. -/
noncomputable def hmod (F : Finset (Finset (Fin n) × Fin n)) (r : ℕ) (v : Finset (Fin n))
    (l : List (Fin n)) : ℕ :=
  ((range l.length).filter fun t => t % 8 = r ∧ ∃ a ∈ F, (arcs v l)[t]? = some a).card

theorem hit_nonneg (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) : 0 ≤ hit F v l :=
  sum_nonneg fun t _ => by split <;> norm_num

theorem hit_eq_countP (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) : hit F v l = ((arcs v l).countP fun a => a ∈ F : ℕ) := by
  induction l generalizing v with
  | nil => simp [hit, arcs]
  | cons j l ih =>
    rw [hit, List.length_cons, sum_range_succ']
    have h1 : (∑ k ∈ range l.length,
        if ∃ a ∈ F, (arcs v (j :: l))[k + 1]? = some a then (1 : ℝ) else 0)
        = hit F (flip1 v j) l := by
      refine sum_congr rfl fun k _ => ?_
      simp [arcs]
    rw [h1, ih]
    simp [arcs, List.countP_cons]

theorem hit_append (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l l' : List (Fin n)) : hit F v (l ++ l') = hit F v l + hit F (endpt v l) l' := by
  simp only [hit_eq_countP, arcs_append, List.countP_append, Nat.cast_add]

/-- Reversing a walk reverses the set of arcs. -/
theorem hit_reverse (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) : hit F (endpt v l) l.reverse = hit (F.image arev) v l := by
  rw [hit_eq_countP, hit_eq_countP, arcs_reverse, List.countP_reverse, List.countP_map]
  congr 1
  refine List.countP_congr fun a _ => ?_
  simp only [Function.comp, decide_eq_true_eq, mem_image]
  constructor
  · intro h
    exact ⟨_, h, arev_arev a⟩
  · rintro ⟨b, hb, rfl⟩
    rwa [arev_arev]

theorem hit_eq_sum_hmod (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    (l : List (Fin n)) : hit F v l = ∑ r ∈ range 8, (hmod F r v l : ℝ) := by
  have h1 : ∀ r, (hmod F r v l : ℝ) = ∑ t ∈ range l.length,
      if t % 8 = r then (if ∃ a ∈ F, (arcs v l)[t]? = some a then (1 : ℝ) else 0) else 0 := by
    intro r
    rw [hmod, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [ite_and]
    split <;> simp
  simp only [h1]
  rw [sum_comm, hit]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (Nat.mod_lt _ (by norm_num)))]

/-! ### Expected visits -/

/-- The routes considered here contain few arcs at each distance from a vertex. -/
def Thin (F : Finset (Finset (Fin n) × Fin n)) : Prop :=
  ∀ v t, (F.filter fun a => (a.1 ∆ v).card = t).card ≤ 2 * (2 * t + 1)

theorem thin_of_walks {y1 y2 : Finset (Fin n)} {l1 l2 : List (Fin n)} (h1 : l1.Nodup)
    (h2 : l2.Nodup) : Thin ((arcs y1 l1).toFinset ∪ (arcs y2 l2).toFinset) := by
  intro v t
  rw [filter_union]
  refine (card_union_le _ _).trans ?_
  have := card_arcs_at_dist_le y1 v h1 t
  have := card_arcs_at_dist_le y2 v h2 t
  omega

theorem thin_arev_walks {y1 y2 : Finset (Fin n)} {l1 l2 : List (Fin n)} (h1 : l1.Nodup)
    (h2 : l2.Nodup) :
    Thin (((arcs y1 l1).toFinset ∪ (arcs y2 l2).toFinset).image arev) := by
  have key : ∀ (y : Finset (Fin n)) (l : List (Fin n)),
      (arcs y l).toFinset.image arev = (arcs (endpt y l) l.reverse).toFinset := by
    intro y l
    ext a
    rw [List.mem_toFinset, mem_arcs_reverse, mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [arev_arev]
      exact List.mem_toFinset.1 hb
    · intro h
      exact ⟨_, List.mem_toFinset.2 h, arev_arev a⟩
  rw [image_union, key, key]
  exact thin_of_walks (List.nodup_reverse.2 h1) (List.nodup_reverse.2 h2)

/-- The sum of the single step bounds. -/
theorem sum_pstep_le {a m : ℕ} (ha : 100 ≤ a) (hm : 7 * m ≤ 6 * a) :
    ∑ t ∈ range m, ((2 * t + 1 : ℕ) : ℝ) * pstep a t ≤ 16 / a := by
  have haR : (100 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have h3 : (a : ℝ) ^ 3 ≤ 12 * (a.choose 3 : ℝ) := by
    have h1 : a.descFactorial 3 = 6 * a.choose 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      rfl
    have h2 : a.descFactorial 3 = (a - 2) * ((a - 1) * a) := by
      simp [Nat.descFactorial_succ]
    have h3 : (6 : ℝ) * (a.choose 3 : ℝ) = ((a : ℝ) - 2) * (((a : ℝ) - 1) * a) := by
      have h4 : ((a.descFactorial 3 : ℕ) : ℝ) = 6 * (a.choose 3 : ℝ) := by
        rw [h1]; push_cast; ring
      rw [← h4, h2]
      push_cast [Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 1 ≤ a by omega)]
      ring
    nlinarith [mul_nonneg ha0.le (mul_nonneg ha0.le (sub_nonneg.2 haR))]
  have hC3 : (0 : ℝ) < a.choose 3 := by
    have : 0 < a.choose 3 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hterm : ∀ t ∈ range m, ((2 * t + 1 : ℕ) : ℝ) * pstep a t
      ≤ (if t = 0 then 1 / (a : ℝ) else 0) + (if t = 1 then 1 / (a : ℝ) else 0)
        + (if t = 2 then 1 / (a : ℝ) else 0) + 12 / (a : ℝ) ^ 2 := by
    intro t ht
    have htm := mem_range.1 ht
    have h12 : (0 : ℝ) ≤ 12 / (a : ℝ) ^ 2 := by positivity
    have h1a : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
    have hcast : ((a - t : ℕ) : ℝ) = (a : ℝ) - t := by
      rw [Nat.cast_sub (by omega)]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | ht3
    · simp only [pstep, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, mul_zero,
        zero_add, ite_true, zero_ne_one, ite_false, add_zero, OfNat.zero_ne_ofNat]
      linarith
    · have h5 : ((2 * 1 + 1 : ℕ) : ℝ) * pstep a 1 ≤ 1 / (a : ℝ) := by
        rw [pstep, hcast, Nat.choose_one_right, mul_one_div,
          div_le_div_iff₀ (mul_pos ha0 (by push_cast; linarith)) ha0]
        push_cast
        nlinarith [mul_nonneg ha0.le (sub_nonneg.2 haR)]
      simp only [one_ne_zero, ite_false, ite_true, zero_add, OfNat.one_ne_ofNat, add_zero]
      linarith
    · have h5 : ((2 * 2 + 1 : ℕ) : ℝ) * pstep a 2 ≤ 1 / (a : ℝ) := by
        have h6 : (11 : ℝ) ≤ (a.choose 2 : ℝ) * ((a : ℝ) - 2) / a := by
          rw [le_div_iff₀ ha0, Nat.cast_choose_two]
          nlinarith [mul_nonneg ha0.le (mul_nonneg (sub_nonneg.2 haR) ha0.le)]
        have h7 : (0 : ℝ) < (a.choose 2 : ℝ) * ((a : ℝ) - 2) := by
          have : 0 < a.choose 2 := Nat.choose_pos (by omega)
          have : (0 : ℝ) < a.choose 2 := by exact_mod_cast this
          exact mul_pos this (by linarith)
        rw [le_div_iff₀ ha0] at h6
        rw [pstep, hcast, mul_one_div, Nat.cast_ofNat (n := 2),
          div_le_div_iff₀ h7 ha0]
        push_cast
        nlinarith
      simp only [OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one, ite_true, zero_add]
      linarith
    · have h5 : ((2 * t + 1 : ℕ) : ℝ) * pstep a t ≤ 12 / (a : ℝ) ^ 2 := by
        have hC : a.choose 3 ≤ a.choose t := by
          have mono : ∀ k, 3 ≤ k → k ≤ a / 2 → a.choose 3 ≤ a.choose k := by
            intro k hk hk2
            induction k, hk using Nat.le_induction with
            | base => exact le_rfl
            | succ k hk ih =>
              exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
          rcases le_or_gt t (a / 2) with h | h
          · exact mono t ht3 h
          · rw [← Nat.choose_symm (show t ≤ a by omega)]
            exact mono (a - t) (by omega) (by omega)
        have hCR : (a.choose 3 : ℝ) ≤ a.choose t := by exact_mod_cast hC
        have hsub : (a : ℝ) / 7 ≤ (a : ℝ) - t := by
          have : (7 : ℝ) * t ≤ 6 * a := by exact_mod_cast (show 7 * t ≤ 6 * a by omega)
          linarith
        have h2t : ((2 * t + 1 : ℕ) : ℝ) ≤ 2 * a := by
          exact_mod_cast (show 2 * t + 1 ≤ 2 * a by omega)
        have hden : (a : ℝ) ^ 4 / 84 ≤ (a.choose t : ℝ) * ((a : ℝ) - t) := by
          have h8 : (a : ℝ) ^ 3 / 12 ≤ a.choose t := by linarith
          have h9 := mul_le_mul h8 hsub (by positivity) (Nat.cast_nonneg _)
          refine le_trans (le_of_eq ?_) h9
          ring
        have hden0 : (0 : ℝ) < (a : ℝ) ^ 4 / 84 := by positivity
        rw [pstep, hcast, mul_one_div]
        refine (div_le_div₀ (by positivity) h2t hden0 hden).trans ?_
        rw [div_le_iff₀ hden0, div_mul_div_comm, le_div_iff₀ (by positivity)]
        have : (168 : ℝ) * a ≤ 12 * a ^ 2 := by nlinarith
        have h10 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ a ^ 2 * a ^ 0)
        nlinarith [pow_pos ha0 3, mul_le_mul_of_nonneg_left haR (pow_pos ha0 3).le]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      linarith
  refine (sum_le_sum hterm).trans ?_
  have hone : ∀ k : ℕ, ∑ t ∈ range m, (if t = k then 1 / (a : ℝ) else 0) ≤ 1 / a := by
    intro k
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h11 : (m : ℝ) * (12 / (a : ℝ) ^ 2) ≤ 12 / a := by
    have hma : (m : ℝ) ≤ a := by exact_mod_cast (show m ≤ a by omega)
    refine (mul_le_mul_of_nonneg_right hma (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h12 : 1 / (a : ℝ) + 1 / a + 1 / a + 12 / a ≤ 16 / a := by
    have : (0 : ℝ) ≤ 1 / a := by positivity
    have e : 1 / (a : ℝ) + 1 / a + 1 / a + 12 / a = 15 * (1 / a) := by ring
    have e' : 16 / (a : ℝ) = 16 * (1 / a) := by ring
    rw [e, e']
    linarith
  have := hone 0
  have := hone 1
  have := hone 2
  linarith

theorem av_arcs_mem_le {A : Finset (Fin n)} {m t : ℕ} (ht : t < m) (hm : m ≤ A.card)
    (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n)) :
    av A m (fun l => if ∃ a ∈ F, (arcs v l)[t]? = some a then 1 else 0)
      ≤ ∑ a ∈ F, if (a.1 ∆ v).card = t then pstep A.card t else 0 := by
  have h1 : ∀ l : List (Fin n), (if ∃ a ∈ F, (arcs v l)[t]? = some a then (1 : ℝ) else 0)
      ≤ ∑ a ∈ F, if (arcs v l)[t]? = some (a.1, a.2) then 1 else 0 := by
    intro l
    have hn : ∀ a ∈ F, (0 : ℝ) ≤ if (arcs v l)[t]? = some (a.1, a.2) then 1 else 0 := by
      intro a _; split <;> norm_num
    split
    · rename_i h
      obtain ⟨a, ha, h⟩ := h
      refine le_trans (le_of_eq ?_) (single_le_sum hn ha)
      exact (ite_eq_left h).symm
    · exact sum_nonneg hn
  refine (av_mono fun l _ => h1 l).trans ?_
  rw [av_sum]
  exact sum_le_sum fun a _ => av_arc_le t A m v a.1 a.2 ht hm

/-- The expected number of visits of a random list to a thin set of arcs. -/
theorem av_hit_le {A : Finset (Fin n)} {m : ℕ} (hA : 100 ≤ A.card) (hm : 7 * m ≤ 6 * A.card)
    {F : Finset (Finset (Fin n) × Fin n)} (hF : Thin F) (v : Finset (Fin n)) :
    av A m (hit F v) ≤ 32 / A.card := by
  have hmA : m ≤ A.card := by omega
  have h1 : av A m (hit F v) = ∑ t ∈ range m,
      av A m (fun l => if ∃ a ∈ F, (arcs v l)[t]? = some a then 1 else 0) := by
    rw [← av_sum]
    refine av_congr fun l hl => ?_
    rw [hit, hl.1]
  have h2 : ∀ t ∈ range m,
      av A m (fun l => if ∃ a ∈ F, (arcs v l)[t]? = some a then 1 else 0)
        ≤ 2 * (((2 * t + 1 : ℕ) : ℝ) * pstep A.card t) := by
    intro t ht
    refine (av_arcs_mem_le (mem_range.1 ht) hmA F v).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pstep_nonneg _ _)
    exact_mod_cast hF v t
  rw [h1]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_pstep_le hA hm) zero_le_two).trans (le_of_eq ?_)
  ring

/-! ### Exponential moments -/

theorem hmod_split (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n)) {r : ℕ}
    (hr : r < 8) (l1 l2 : List (Fin n)) (h1 : l1.length = r + 1) :
    hmod F r v (l1 ++ l2)
      = (if ∃ a ∈ F, (arcs v l1)[r]? = some a then 1 else 0) + hmod F 7 (endpt v l1) l2 := by
  unfold hmod
  rw [card_filter, card_filter, List.length_append, sum_range_add, h1]
  congr 1
  · rw [sum_range_succ, sum_eq_zero, zero_add]
    · have h2 : (arcs v (l1 ++ l2))[r]? = (arcs v l1)[r]? := by
        rw [arcs_append, List.getElem?_append_left (by simp [h1])]
      simp only [h2, Nat.mod_eq_of_lt hr, true_and]
    · intro t ht
      have := mem_range.1 ht
      rw [ite_eq_right]
      rintro ⟨h, _⟩
      omega
  · refine sum_congr rfl fun t _ => ?_
    have h2 : (arcs v (l1 ++ l2))[r + 1 + t]? = (arcs (endpt v l1) l2)[t]? := by
      rw [arcs_append, List.getElem?_append_right (by simp [h1])]
      simp [h1]
    have h3 : ((r + 1 + t) % 8 = r) = (t % 8 = 7) := propext (by omega)
    simp only [h2, h3]

theorem hmod_of_le (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n)) {r : ℕ}
    (hr : r < 8) (l : List (Fin n)) (h : l.length ≤ r) : hmod F r v l = 0 := by
  rw [hmod, card_eq_zero, filter_eq_empty_iff]
  intro t ht
  have := mem_range.1 ht
  omega

/-- Exponential moment over the positions `7` modulo eight. -/
theorem av_pow_hmod7_le {F : Finset (Finset (Fin n) × Fin n)} {q p : ℝ} {K0 : ℕ} (hq : 1 ≤ q)
    (hp0 : 0 ≤ p) (hp : ∀ a, K0 ≤ a → (F.card : ℝ) * pstep a 7 ≤ p) :
    ∀ (m : ℕ) (A : Finset (Fin n)) (v : Finset (Fin n)), m + K0 ≤ A.card →
      av A m (fun l => q ^ hmod F 7 v l) ≤ (1 + (q - 1) * p) ^ (m / 8) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A v hA
    have hbase : 1 ≤ 1 + (q - 1) * p := by
      have := mul_nonneg (sub_nonneg.2 hq) hp0
      linarith
    by_cases hm : m < 8
    · refine av_le_const (by omega) fun l hl => ?_
      rw [hmod_of_le F v (by norm_num) l (by rw [hl.1]; omega), pow_zero]
      exact one_le_pow₀ hbase
    obtain ⟨m', rfl⟩ : ∃ k, m = 8 + k := ⟨m - 8, by omega⟩
    rw [av_split]
    set c := (1 + (q - 1) * p) ^ (m' / 8) with hc
    have hc0 : 0 ≤ c := pow_nonneg (by linarith) _
    have h1 : ∀ l1, Seq A 8 l1 → av (A \ l1.toFinset) m' (fun l2 => q ^ hmod F 7 v (l1 ++ l2))
        ≤ c * (1 + (q - 1) * if ∃ a ∈ F, (arcs v l1)[7]? = some a then 1 else 0) := by
      intro l1 hl1
      have h2 : (A \ l1.toFinset).card = A.card - 8 := by
        rw [card_sdiff_of_subset, List.toFinset_card_of_nodup hl1.2.1, hl1.1]
        exact fun j hj => hl1.2.2 j (List.mem_toFinset.1 hj)
      have h3 : (fun l2 => q ^ hmod F 7 v (l1 ++ l2))
          = fun l2 => q ^ (if ∃ a ∈ F, (arcs v l1)[7]? = some a then 1 else 0)
            * q ^ hmod F 7 (endpt v l1) l2 := by
        funext l2
        rw [hmod_split F v (by norm_num) l1 l2 hl1.1, pow_add]
      have h4 := ih m' (by omega) (A \ l1.toFinset) (endpt v l1) (by rw [h2]; omega)
      rw [h3, av_mul]
      have h5 : q ^ (if ∃ a ∈ F, (arcs v l1)[7]? = some a then 1 else 0)
          = 1 + (q - 1) * if ∃ a ∈ F, (arcs v l1)[7]? = some a then (1 : ℝ) else 0 := by
        split <;> simp
      rw [h5, mul_comm c]
      refine mul_le_mul_of_nonneg_left h4 ?_
      split
      · linarith
      · simp
    refine (av_mono h1).trans ?_
    rw [av_mul, av_add, av_const (by omega), av_mul]
    have h6 : av A 8 (fun l1 => if ∃ a ∈ F, (arcs v l1)[7]? = some a then 1 else 0) ≤ p := by
      refine (av_arcs_mem_le (by norm_num) (by omega) F v).trans ?_
      refine le_trans (sum_le_sum (g := fun _ => pstep A.card 7) fun a _ => ?_) ?_
      · split
        · exact le_rfl
        · exact pstep_nonneg _ _
      rw [sum_const, nsmul_eq_mul]
      exact hp _ (by omega)
    have h7 : (8 + m') / 8 = m' / 8 + 1 := by omega
    rw [h7, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hq)
    linarith

/-- Exponential moment over the positions `r` modulo eight. -/
theorem av_pow_hmod_le {F : Finset (Finset (Fin n) × Fin n)} {q p : ℝ} {K0 : ℕ} (hq : 1 ≤ q)
    (hp0 : 0 ≤ p) (hp : ∀ a, K0 ≤ a → (F.card : ℝ) * pstep a 7 ≤ p) {r : ℕ} (hr : r < 8)
    (m : ℕ) (A : Finset (Fin n)) (v : Finset (Fin n)) (hA : m + K0 ≤ A.card) :
    av A m (fun l => q ^ hmod F r v l) ≤ q * (1 + (q - 1) * p) ^ (m / 8) := by
  have hbase : 1 ≤ 1 + (q - 1) * p := by
    have := mul_nonneg (sub_nonneg.2 hq) hp0
    linarith
  by_cases hm : m ≤ r
  · refine av_le_const (by omega) fun l hl => ?_
    rw [hmod_of_le F v hr l (by rw [hl.1]; omega), pow_zero]
    exact one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hbase)
  obtain ⟨m', rfl⟩ : ∃ k, m = (r + 1) + k := ⟨m - (r + 1), by omega⟩
  rw [av_split]
  refine av_le_const (by omega) fun l1 hl1 => ?_
  have h2 : (A \ l1.toFinset).card = A.card - (r + 1) := by
    rw [card_sdiff_of_subset, List.toFinset_card_of_nodup hl1.2.1, hl1.1]
    exact fun j hj => hl1.2.2 j (List.mem_toFinset.1 hj)
  have h3 : (fun l2 => q ^ hmod F r v (l1 ++ l2))
      = fun l2 => q ^ (if ∃ a ∈ F, (arcs v l1)[r]? = some a then 1 else 0)
        * q ^ hmod F 7 (endpt v l1) l2 := by
    funext l2
    rw [hmod_split F v hr l1 l2 hl1.1, pow_add]
  rw [h3, av_mul]
  have h4 := av_pow_hmod7_le hq hp0 hp m' (A \ l1.toFinset) (endpt v l1) (by rw [h2]; omega)
  have h5 : q ^ (if ∃ a ∈ F, (arcs v l1)[r]? = some a then 1 else 0) ≤ q := by
    split
    · rw [pow_one]
    · rw [pow_zero]; exact hq
  refine mul_le_mul h5 (h4.trans (pow_le_pow_right₀ hbase (by omega)))
    (av_nonneg fun l => pow_nonneg (by linarith) _) (by linarith)

/-! ### A leg with fixed endpoints -/

/-- A walk is its first half from the start and its second half from the end. -/
theorem hit_halves (F : Finset (Finset (Fin n) × Fin n)) (v : Finset (Fin n))
    {D : Finset (Fin n)} {l : List (Fin n)} (hl : Seq D D.card l) (h : ℕ) :
    hit F v l = hit F v (l.take h)
      + hit (F.image arev) (v ∆ D) (l.reverse.take (D.card - h)) := by
  have hD : l.toFinset = D := by
    refine eq_of_subset_of_card_le (fun j hj => hl.2.2 j (List.mem_toFinset.1 hj)) ?_
    rw [List.toFinset_card_of_nodup hl.2.1, hl.1]
  have h1 : l.reverse.take (D.card - h) = (l.drop h).reverse := by
    rw [List.reverse_drop, hl.1]
  have h2 : v ∆ D = endpt (endpt v (l.take h)) (l.drop h) := by
    rw [← endpt_append, List.take_append_drop, endpt_eq_symmDiff _ hl.2.1, hD]
  have h3 : (arev (n := n)) ∘ arev = id := funext arev_arev
  rw [h1, h2, hit_reverse (F.image arev) (endpt v (l.take h)) (l.drop h), image_image, h3,
    image_id, ← hit_append, List.take_append_drop]

end SzymanskiRouting
