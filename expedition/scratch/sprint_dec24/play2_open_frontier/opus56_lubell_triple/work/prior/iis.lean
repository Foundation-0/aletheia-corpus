import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-!
# A sharp Lubell bound for families avoiding an induced two-chain and isolated point

This file proves Conjecture 1.5 in Yuan Si, arXiv:2612.37543v1.
The interval estimate is 'Lubell.interval_bound'. The sharp maximum, including
the construction attaining it, is 'Lubell.si_strong'.
-/

namespace Lubell

private theorem choose_le_half {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
      exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem single_bound {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k+2 ≤ n) :
    (n.choose k : ℚ)⁻¹ ≤ (n.choose 2 : ℚ)⁻¹ := by
  have h : n.choose 2 ≤ n.choose k := by
    by_cases h : k ≤ n/2
    · exact choose_le_half hk h
    · rw [← Nat.choose_symm (show k ≤ n by omega)]
      exact choose_le_half (by omega) (by omega)
  have hp : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hl : (0:ℚ) < n.choose k := by exact_mod_cast (hp.trans_le h)
  have hr : (0:ℚ) < n.choose 2 := by exact_mod_cast hp
  rw [← one_div, ← one_div (n.choose 2:ℚ), div_le_div_iff₀ hl hr, one_mul, one_mul]
  exact_mod_cast h

private theorem scaled_delta {n : ℕ} (hn : 4 ≤ n) :
    (n:ℚ) * (n.choose 2 : ℚ)⁻¹ ≤ (2:ℚ)/3 := by
  have hp : (0:ℚ) < n.choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
  have hn' : (4:ℚ) ≤ n := by exact_mod_cast hn
  rw [← div_eq_mul_inv, div_le_iff₀ hp, Nat.cast_choose_two]
  nlinarith

theorem delta_bound {n : ℕ} (hn : 4 ≤ n) :
    (n.choose 2 : ℚ)⁻¹ ≤ (n:ℚ)⁻¹ := by
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_inv_cancel₀ hn'.ne']
  linarith [scaled_delta hn]

/-- Adjoining one coordinate, either fixed inside the subset or outside it,
cannot increase the quotient of the ambient size by the binomial count. -/
private theorem choose_extend {d t n k : ℕ}
    (ht : 1 ≤ t) (htd : t < d) (htk : t ≤ k) (hgap : k+d ≤ n+t) :
    n * d.choose t ≤ d * n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hnd : n < d
    · obtain rfl : d = n+1 := by omega
      obtain rfl : k = t := by omega
      exact le_rfl
    have hn : 0 < n := by omega
    have hstep : ∀ j, t ≤ j → j+d ≤ n+t →
        (n+1) * n.choose j ≤ n * (n+1).choose k →
        (n+1) * d.choose t ≤ d * (n+1).choose k := by
      intro j hj hg he
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        n * ((n+1) * d.choose t) = (n+1) * (n * d.choose t) := by ring
        _ ≤ (n+1) * (d * n.choose j) := Nat.mul_le_mul_left _ (ih hj hg)
        _ = d * ((n+1) * n.choose j) := by ring
        _ ≤ d * (n * (n+1).choose k) := Nat.mul_le_mul_left _ he
        _ = _ := by ring
    by_cases hkt : k = t
    · apply hstep k htk (by omega)
      rw [Nat.mul_comm, Nat.choose_mul_succ_eq, Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ (by omega)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      apply hstep j (by omega) (by omega)
      rw [Nat.add_one_mul_choose_eq, Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ (by omega)

private theorem choose_extend_rat {d t n k : ℕ}
    (ht : 1 ≤ t) (htd : t < d) (htk : t ≤ k) (hgap : k+d ≤ n+t) :
    (n:ℚ) * (d.choose t : ℚ) ≤ (d:ℚ) * (n.choose k : ℚ) := by
  exact_mod_cast choose_extend ht htd htk hgap

/-- Add one coordinate on each side, then apply AM-GM to the two factors
(t+1) and (d+1-t) in the resulting quotient. -/
private theorem choose_inner_base {d t : ℕ} (ht : 1 ≤ t) (htd : t < d) :
    3 * ((d:ℚ)+2) * (d.choose t : ℚ) ≤
      (3*(d:ℚ)-2) * ((d+2).choose (t+1) : ℚ) := by
  have hd : (2:ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have h₁ : (d.choose t : ℚ) * ((d:ℚ)+1) =
      ((d+1).choose t : ℚ) * ((d:ℚ)+1-t) := by
    have h := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_mul_succ_eq d t)
    simpa only [Nat.cast_mul,Nat.cast_sub (show t ≤ d+1 by omega),
      Nat.cast_add,Nat.cast_one] using h
  have h₂ : ((d:ℚ)+2) * ((d+1).choose t : ℚ) =
      ((d+2).choose (t+1) : ℚ) * ((t:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (d+1) t
  have hp : ((d:ℚ)+2)*((d:ℚ)+1)*(d.choose t : ℚ) =
      ((t:ℚ)+1) * ((d:ℚ)+1-t) * ((d+2).choose (t+1) : ℚ) := by
    nlinarith only [congrArg (fun x : ℚ => ((d:ℚ)+2)*x) h₁,
      congrArg (fun x : ℚ => ((d:ℚ)+1-t)*x) h₂]
  have hineq : 3 * ((t:ℚ)+1) * ((d:ℚ)+1-t) ≤ (3*(d:ℚ)-2) * ((d:ℚ)+1) := by
    nlinarith only [sq_nonneg (2*(t:ℚ)-d),
      mul_nonneg (sub_nonneg.mpr hd) (show (0:ℚ) ≤ 9*d+10 by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < d+1 by positivity)
  nlinarith only [hp, mul_le_mul_of_nonneg_right hineq
    (show (0:ℚ) ≤ (d+2).choose (t+1) by positivity)]

private theorem choose_inner {d t n k : ℕ} (hn : 4 ≤ n)
    (ht : 1 ≤ t) (htd : t < d) (htk : t < k) (hgap : k+d < n+t) :
    (n:ℚ) * (d.choose t : ℚ) ≤
      ((d:ℚ) - (n:ℚ) * (n.choose 2 : ℚ)⁻¹) * (n.choose k : ℚ) := by
  have hd : (2:ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hbase := choose_inner_base ht htd
  have hext : (n:ℚ) * ((d+2).choose (t+1) : ℚ) ≤
      ((d:ℚ)+2) * (n.choose k : ℚ) := by
    exact_mod_cast choose_extend (d := d+2) (t := t+1) (n := n) (k := k)
      (by omega) (by omega) (by omega) (by omega)
  have hgoal : 3*(n:ℚ)*(d.choose t : ℚ) ≤ (3*(d:ℚ)-2) * (n.choose k : ℚ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < d+2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hext (show (0:ℚ) ≤ 3*d-2 by linarith)]
  nlinarith only [hgoal,
    mul_le_mul_of_nonneg_right (scaled_delta hn) (Nat.cast_nonneg (n.choose k))]

theorem binom_bound {n a b k : ℕ} (hn : 4 ≤ n) (hak : a < k) (hkb : k < b)
    (hbn : b ≤ n) :
    (n.choose k : ℚ)⁻¹ ≤ (((b:ℚ) - (a:ℚ))/n +
      (if a=0 then (n.choose 2 : ℚ)⁻¹ else 0) +
      (if b=n then (n.choose 2 : ℚ)⁻¹ else 0) -
      (n.choose 2 : ℚ)⁻¹) * ((b-a).choose (k-a) : ℚ)⁻¹ := by
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (0:ℚ) < n.choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
  have hd : (0:ℚ) < (b-a).choose (k-a) := by
    exact_mod_cast Nat.choose_pos (show k-a ≤ b-a by omega)
  rw [← Nat.cast_sub (show a ≤ b by omega), ← one_div (n.choose k:ℚ),
      ← div_eq_mul_inv, div_le_div_iff₀ hp hd, one_mul]
  have hsimple := choose_extend_rat (d := b-a) (t := k-a) (n := n) (k := k)
    (by omega) (by omega) (by omega) (by omega)
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc, mul_sub, mul_add, mul_add, mul_div_cancel₀ _ hn'.ne']
  have hp' := mul_nonneg (mul_nonneg hn'.le
    (show (0:ℚ) ≤ (n.choose 2 : ℚ)⁻¹ by
        rw [← one_div]
        exact div_nonneg zero_le_one (Nat.cast_nonneg _))) hp.le
  by_cases ha : a = 0
  · rw [if_pos ha]
    split <;> nlinarith only [hsimple, hp']
  · rw [if_neg ha]
    by_cases hb : b=n
    · rw [if_pos hb]
      nlinarith only [hsimple]
    · rw [if_neg hb, mul_zero, add_zero, add_zero]
      exact choose_inner hn (by omega) (by omega) (by omega) (by omega)

end Lubell

namespace Lubell
open Finset
set_option maxHeartbeats 4500000

variable {α : Type} [Fintype α] [DecidableEq α]

def Legal (F : Finset (Finset α)) : Prop :=
  (∀ X ∈ F, ∅ ⊂ X ∧ X ⊂ (univ : Finset α)) ∧
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ⊂ B →
    (A ⊆ C ∨ C ⊆ A) ∨ (B ⊆ C ∨ C ⊆ B)

def wt (n : ℕ) (F : Finset (Finset α)) : ℚ :=
  ∑ X ∈ F, ((n.choose X.card : ℚ)⁻¹)

def allowance (n a b : ℕ) : ℚ :=
  ((b:ℚ) - (a:ℚ))/n + (if a=0 then (n.choose 2 : ℚ)⁻¹ else 0) +
    (if b=n then (n.choose 2 : ℚ)⁻¹ else 0) - (n.choose 2 : ℚ)⁻¹

def Inside (L U : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ X ∈ F, L ⊂ X ∧ X ⊂ U

def project (L U X : Finset α) : Finset ↥(U \ L) :=
  X.subtype (fun x => x ∈ U \ L)

variable {F : Finset (Finset α)} {L U M X Y : Finset α}

omit [Fintype α] in
theorem project_card (hL : L ⊆ X) (hU : X ⊆ U) :
    (project L U X).card = X.card - L.card := by
  have h : X.filter (fun x => x ∈ U \ L) = X \ L := by
    ext x
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hU h.1,h.2⟩⟩
  rw [project,card_subtype,h,card_sdiff_of_subset hL]

omit [Fintype α] in
theorem project_reflect (hX : X ⊆ U) (hY : L ⊆ Y) (h : project L U X ⊆ project L U Y) :
    X ⊆ Y := by
  intro a ha
  by_cases hL : a ∈ L
  · exact hY hL
  let t : ↥(U\L) := ⟨a,mem_sdiff.mpr ⟨hX ha,hL⟩⟩
  have ht : t ∈ project L U X := mem_subtype.mpr ha
  exact mem_subtype.mp (h ht)

omit [Fintype α] in
theorem interval_lym (hl : L ⊂ U) (hc : Inside L U F)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    ∑ X ∈ F, (((U.card-L.card).choose (X.card-L.card) : ℚ)⁻¹) ≤ 1 := by
  have hi : Set.InjOn (project L U) (F : Set (Finset α)) := by
    intro x hx y hy he
    exact Subset.antisymm
      (project_reflect (hc x hx).2.1 (hc y hy).1.1 (by rw [he]))
      (project_reflect (hc y hy).2.1 (hc x hx).1.1 (by rw [he]))
  have hm : IsAntichain (· ⊆ ·) (↑(F.image (project L U)) : Set (Finset ↥(U\L))) := by
    intro x hx y hy hn he
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    have hab : a ≠ b := fun h => hn (congrArg (project L U) h)
    exact ha ha' hb' hab (project_reflect (hc _ ha').2.1 (hc _ hb').1.1 he)
  have h := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜:=ℚ) hm
  rw [Fintype.card_coe,card_sdiff_of_subset hl.1,sum_image hi] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro X hX
  rw [project_card (hc _ hX).1.1 (hc _ hX).2.1]

omit [DecidableEq α] in
theorem smaller (hf : Legal F) {G : Finset (Finset α)} (h : G ⊆ F) : Legal G :=
  ⟨fun x hx => hf.1 x (h hx),
    fun a ha b hb c hc => hf.2 a (h ha) b (h hb) c (h hc)⟩

/-- A separating set need not itself belong to the family. -/
theorem separator (hf : Legal F) (hc : Inside L U F)
    (ha : ¬ IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    ∃ M, L ⊂ M ∧ M ⊂ U ∧ ∀ Y ∈ F, Y ⊆ M ∨ M ⊆ Y := by
  classical
  have hpair : ∃ A ∈ F, ∃ B ∈ F, A ⊂ B := by
    by_contra h
    apply ha
    intro A hA B hB hn he
    exact h ⟨A,hA,B,hB,Finset.ssubset_iff_subset_ne.mpr ⟨he,hn⟩⟩
  obtain ⟨A,hA,B,hB,hAB⟩ := hpair
  let D := F.filter (fun X => X ⊂ B)
  let M := D.biUnion id
  have low : ∀ X ∈ F, X ⊂ B → X ⊆ M := by
    intro X hX hXB x hx
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,hXB⟩,hx⟩
  have high : M ⊆ B := by
    intro x hx
    obtain ⟨X,hX,hx'⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hX).2.1 hx'
  refine ⟨M,Finset.ssubset_of_ssubset_of_subset (hc A hA).1 (low A hA hAB),
    Finset.ssubset_of_subset_of_ssubset high (hc B hB).2,?_⟩
  intro Y hY
  by_cases hYB : Y ⊂ B
  · exact Or.inl (low Y hY hYB)
  right
  intro y hy
  obtain ⟨X,hX,hy'⟩ := mem_biUnion.mp hy
  obtain ⟨hXF,hXB⟩ := mem_filter.mp hX
  rcases hf.2 X hXF B hB Y hY hXB with ((h|h)|(h|h))
  · exact h hy'
  · exact False.elim (hYB (Finset.ssubset_of_subset_of_ssubset h hXB))
  · exact h (hXB.1 hy')
  · have hb : B ⊆ Y := by
      by_contra hn
      exact hYB ⟨h,hn⟩
    exact hb (hXB.1 hy')

omit [Fintype α] in
theorem wt_split (n : ℕ) (hs : ∀ X ∈ F, X ⊆ M ∨ M ⊆ X) :
    wt n F ≤ wt n (F.filter (fun X => X ⊂ M)) +
      wt n (F.filter (fun X => M ⊂ X)) + (n.choose M.card : ℚ)⁻¹ := by
  let f : Finset α → ℚ := fun X => (n.choose X.card : ℚ)⁻¹
  have hw : (∑ X ∈ F, if X=M then f M else 0) ≤ f M := by
    rw [sum_ite_eq']
    by_cases hh : M ∈ F
    · simp [hh]
    · simp [hh,f]
  unfold wt
  rw [sum_filter,sum_filter]
  refine le_trans ?_ (add_le_add_right hw _)
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro X hX
  by_cases h : X=M
  · subst X; simp [f,show ¬M ⊂ M from fun h => h.2 h.1]
  · rcases hs X hX with h' | h'
    · have he := Finset.ssubset_iff_subset_ne.mpr ⟨h',h⟩
      have hn : ¬M ⊂ X := fun em => he.2 em.1
      simp [he,hn,h]
    · have he := Finset.ssubset_iff_subset_ne.mpr ⟨h',Ne.symm h⟩
      have hn : ¬X ⊂ M := fun em => he.2 em.1
      simp [he,hn,h]

end Lubell

namespace Lubell
open Finset
set_option maxHeartbeats 4500000

variable {α : Type} [Fintype α] [DecidableEq α]

theorem allowance_nonneg {n a b : ℕ} (hn : 4 ≤ n) (hab : a < b) :
    0 ≤ allowance n a b := by
  have hqn : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have he : 1 ≤ (b:ℚ)-a := by
    have h : (a:ℚ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith
  have he' : (n:ℚ)⁻¹ ≤ ((b:ℚ)-a)/n := by
    rw [←one_div]
    exact div_le_div_of_nonneg_right he hqn.le
  have hd := delta_bound hn
  unfold allowance
  split_ifs <;> linarith [show 0 ≤ (n.choose 2:ℚ)⁻¹ by
    rw [← one_div]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)]

omit [Fintype α] in
theorem antichain_bound {L U : Finset α} {F : Finset (Finset α)} {n : ℕ} (hn : 4 ≤ n)
    (hu : U.card ≤ n) (hl : L ⊂ U) (hc : Inside L U F)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    wt n F ≤ allowance n L.card U.card := by
  have hp := allowance_nonneg hn (card_lt_card hl)
  have hw := interval_lym hl hc ha
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw hp).trans_eq (mul_one _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  exact binom_bound hn (card_lt_card (hc _ hx).1) (card_lt_card (hc _ hx).2) hu

omit [Fintype α] [DecidableEq α] in
theorem empty_interval {L U : Finset α} {F : Finset (Finset α)} (hc : Inside L U F)
    (h : U.card = L.card + 1) (n : ℕ) : wt n F = 0 := by
  have hF : F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hX
    have := card_lt_card (hc X hX).1
    have := card_lt_card (hc X hX).2
    omega
  simp [wt,hF]

/-- Ambient Lubell weight on any open interval of the Boolean lattice. -/
theorem interval_bound {L U : Finset α} {F : Finset (Finset α)}
    (n : ℕ) (hn : 4 ≤ n) (hu : U.card ≤ n) (hl : L ⊂ U) (hf : Legal F)
    (hc : Inside L U F) : wt n F ≤ allowance n L.card U.card := by
  by_cases ha : IsAntichain (· ⊆ ·) (F : Set (Finset α))
  · exact antichain_bound hn hu hl hc ha
  obtain ⟨M,hlm,hmu,hsep⟩ := separator hf hc ha
  let G := F.filter (fun X => X ⊂ M)
  let H := F.filter (fun X => M ⊂ X)
  have hG : Inside L M G := fun X hX =>
    ⟨(hc X (mem_filter.mp hX).1).1,(mem_filter.mp hX).2⟩
  have hH : Inside M U H := fun X hX =>
    ⟨(mem_filter.mp hX).2,(hc X (mem_filter.mp hX).1).2⟩
  have a := card_lt_card hlm
  have b := card_lt_card hmu
  have low := interval_bound n hn (by omega : M.card ≤ n) hlm
    (smaller hf (filter_subset _ _)) hG
  have high := interval_bound n hn hu hmu (smaller hf (filter_subset _ _)) hH
  have split : allowance n L.card M.card + allowance n M.card U.card +
      (n.choose 2 : ℚ)⁻¹ = allowance n L.card U.card := by
    simp only [allowance, if_neg (show M.card ≠ n by omega), if_neg (show M.card ≠ 0 by omega)]
    ring
  refine le_trans (wt_split n hsep) ?_
  change wt n G + wt n H + (n.choose M.card : ℚ)⁻¹ ≤ _
  have pos : 0 ≤ (n.choose 2 : ℚ)⁻¹ := by
    rw [← one_div]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  by_cases h1 : M.card = 1
  · have hg := empty_interval hG (by omega) n
    have hlow : allowance n L.card M.card = (n:ℚ)⁻¹ := by
      simp [allowance,h1,show L.card = 0 by omega,show 1 ≠ n by omega]
    rw [h1,Nat.choose_one_right]
    linarith only [hg, hlow, high, split, pos]
  by_cases h2 : M.card + 1 = n
  · have hh := empty_interval hH (by omega) n
    have hdiff : (U.card:ℚ) - M.card = 1 := by
      have h : (U.card:ℚ) = M.card + 1 := by exact_mod_cast (show U.card = M.card + 1 by omega)
      linarith
    have hhigh : allowance n M.card U.card = (n:ℚ)⁻¹ := by
      simp only [allowance,hdiff,if_neg (show M.card ≠ 0 by omega),if_pos (show U.card = n by omega)]
      simp
    have he : n.choose M.card = n := by
      rw [show M.card = n-1 by omega,Nat.choose_symm (show 1 ≤ n by omega),Nat.choose_one_right]
    rw [he]
    linarith only [hh, hhigh, low, split, pos]
  linarith only [low, high, split,
    single_bound (k:=M.card) hn (by omega) (by omega)]
termination_by U.card-L.card
decreasing_by all_goals omega

theorem upper (n : ℕ) (hn : 4 ≤ n) (F : Finset (Finset (Fin n))) (hf : Legal F) :
    wt n F ≤ 1 + (n.choose 2 : ℚ)⁻¹ := by
  have hl : (∅ : Finset (Fin n)) ⊂ univ := by
    rw [Finset.empty_ssubset,←card_pos]
    simp
    omega
  have h := interval_bound n hn (by simp) hl hf hf.1
  have nz : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [allowance,nz] at h
  linarith

/-- The two singletons of a fixed pair, the pair, and the coatoms containing it. -/
theorem sharp (n : ℕ) (hn : 4 ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Legal F ∧ wt n F = 1 + (n.choose 2 : ℚ)⁻¹ := by
  let E := (univ : Finset (Fin n))
  have hE : E.card = n := by simp [E]
  obtain ⟨A, hAE, hA⟩ := exists_subset_card_eq (show 2 ≤ E.card by omega)
  let L := A.image fun i => ({i} : Finset (Fin n))
  let H := (E \ A).image E.erase
  have low (X) (h : X ∈ L) : X ⊆ A ∧ X.card = 1 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact ⟨singleton_subset_iff.mpr hi, card_singleton _⟩
  have high (X) (h : X ∈ H) : A ⊆ X ∧ X.card = n - 1 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hiE, hiA⟩ := mem_sdiff.mp hi
    refine ⟨fun j hj => mem_erase.mpr ⟨?_, hAE hj⟩, by rw [card_erase_of_mem hiE, hE]⟩
    exact fun e => hiA (e ▸ hj)
  let F := insert A (L ∪ H)
  have casesF (X) (h : X ∈ F) : X = A ∨ (X ⊆ A ∧ X.card = 1) ∨
      (A ⊆ X ∧ X.card = n - 1) := by
    rcases mem_insert.mp h with e | h
    · exact .inl e
    exact .inr ((mem_union.mp h).imp (low X) (high X))
  have same (X Y) (hx : X ∈ F) (hy : Y ∈ F) (h : ¬(X ⊆ Y ∨ Y ⊆ X)) : X.card = Y.card := by
    rcases casesF X hx with rfl | ⟨s, e⟩ | ⟨s, e⟩ <;>
      rcases casesF Y hy with rfl | ⟨t, f⟩ | ⟨t, f⟩
    · exact (h (.inl Subset.rfl)).elim
    · exact (h (.inr t)).elim
    · exact (h (.inl t)).elim
    · exact (h (.inl s)).elim
    · exact e.trans f.symm
    · exact (h (.inl (s.trans t))).elim
    · exact (h (.inr s)).elim
    · exact (h (.inr (t.trans s))).elim
    · exact e.trans f.symm
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro X hx
    have hc : 0 < X.card ∧ X.card < E.card := by
      rcases casesF X hx with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, ?_⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩⟩
    · intro he
      have := congrArg card he
      rw [card_empty] at this
      omega
    · exact fun he => hc.2.ne (congrArg card he)
  · intro X hx Y hy Z hz hxy
    by_contra hc
    have h1 := same X Z hx hz (fun h => hc (.inl h))
    have h2 := same Y Z hy hz (fun h => hc (.inr h))
    exact (card_lt_card hxy).ne (h1.trans h2.symm)
  · have hdis : Disjoint L H := by
      refine disjoint_left.mpr fun X hl hh => ?_
      have := (low X hl).2
      have := (high X hh).2
      omega
    have hnot : A ∉ L ∪ H := by
      intro h
      rcases mem_union.mp h with l | r
      · have := (low A l).2
        omega
      · have := (high A r).2
        omega
    have cardLH : (L ∪ H).card = n := by
      have hL : L.card = 2 := by
        unfold L
        rw [card_image_of_injective _ (by intro i j h; simpa using h), hA]
      have hH : H.card = n - 2 := by
        unfold H
        rw [card_image_of_injective _ (fun i j h => (E.erase_inj (mem_univ i)).mp h),
          card_sdiff_of_subset hAE, hA, hE]
      rw [card_union_of_disjoint hdis, hL, hH]
      omega
    have hf : (∑ X ∈ L ∪ H, (n.choose X.card : ℚ)⁻¹) = ∑ _X ∈ L ∪ H, (n : ℚ)⁻¹ := by
      refine sum_congr rfl fun X h => ?_
      rcases mem_union.mp h with l | r
      · rw [(low X l).2, Nat.choose_one_right]
      · rw [(high X r).2, Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
    have nz : (n : ℚ) ≠ 0 := by positivity
    unfold wt F
    rw [sum_insert hnot, hA, hf, sum_const, cardLH, nsmul_eq_mul, mul_inv_cancel₀ nz, add_comm]

/-- Si's strong Lubell conjecture on every ground set Fin n, n ≥ 4. -/
theorem si_strong (n : ℕ) (hn : 4 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), Legal F → wt n F ≤ 1 + (n.choose 2 : ℚ)⁻¹) ∧
    (∃ F : Finset (Finset (Fin n)), Legal F ∧ wt n F = 1 + (n.choose 2 : ℚ)⁻¹) :=
  ⟨upper n hn, sharp n hn⟩

end Lubell

#print axioms Lubell.interval_bound
#print axioms Lubell.si_strong
