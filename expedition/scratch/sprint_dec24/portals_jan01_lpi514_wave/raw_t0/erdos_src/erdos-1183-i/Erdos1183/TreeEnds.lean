import Erdos1183.TreeEvents

/-! Counting cheap cells by the side on which a witnessing interval exits
the child of its origin. Within each group, every witness covers the cell of
the extreme site in the corresponding direction. -/

namespace Erdos1183.Tree.Nest
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {i j k p d t u : ℕ} {x : α} {S : Finset α} {s : Bool} {H : Finset ℕ}

def sites (d p : ℕ) := (range d).image (fun u => d*p+u)

theorem sites_card (d p : ℕ) : (sites d p).card = d := by
  rw [sites,card_image_of_injective,card_range]
  intro u v he
  exact Nat.add_left_cancel he

theorem mem_sites (hd : 0 < d) : t ∈ sites d p ↔ t/d = p := by
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact Block.cell hd (mem_range.mp hu) p
  · intro ht
    obtain ⟨h1,h2⟩ := Block.cell_bounds hd ht
    exact mem_image.mpr ⟨t-d*p,mem_range.mpr (by omega), by omega⟩

theorem mem_bounds (hl : left d t ≤ u) (hr : u < right d t) :
    u/d = t/d := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    exact hl
  · rw [Nat.succ_mul,Nat.mul_comm (t/d)]
    exact hr

theorem left_mono (d : ℕ) (h : t ≤ u) : left d t ≤ left d u :=
  Nat.mul_le_mul_left _ (Nat.div_le_div_right h)

theorem right_mono (d : ℕ) (h : t ≤ u) : right d t ≤ right d u :=
  Nat.add_le_add_right (left_mono d h) _

def Across (s : Bool) (x : α) (d t : ℕ) : Prop :=
  if s then right d t < last x+1 else first x < left d t

def toward (s : Bool) (t u : ℕ) : Prop := if s then t ≤ u else u ≤ t

noncomputable def endpoint (s : Bool) (x : α) := if s then first x else last x

theorem extreme (s : Bool) (h : H.Nonempty) : ∃ u ∈ H, ∀ t ∈ H, toward s t u := by
  cases s
  · exact H.exists_min_image id h
  · exact H.exists_max_image id h

namespace Rows

variable {r : Rows}

theorem Origin.side (h : r.Origin S i j t x) :
    Across true x (r.D (j+1)) t ∨ Across false x (r.D (j+1)) t := by
  have he := h.exit
  unfold Inside at he
  simp only [Across,↓reduceIte,Bool.false_eq_true]
  omega

theorem Origin.at_endpoint (h : r.Origin S i j t x) (hi : i < r.N)
    (hs : Across s x (r.D (j+1)) t) :
    endpoint s x / r.D i = t / r.D i := by
  have hf := h.far
  have hn := h.fresh
  unfold Contains at hn
  obtain ⟨_,hl,hr⟩ := mem_core.mp h.member
  have h1 := r.subcell (by omega : j+1 ≤ i) hi.le t
  have h2 := r.subcell (show i ≤ i+1 by omega) hi t
  have h3 := bounds (r.pos (i+1) hi) t
  apply mem_bounds
  all_goals cases s <;> simp only [endpoint,Across,↓reduceIte,Bool.false_eq_true] at * <;> omega

theorem Origin.common (h : r.Origin S i j t x) (hi : i < r.N)
    (hs : Across s x (r.D (j+1)) t)
    (ht : t / r.D (j+1) = u / r.D (j+1)) (hu : toward s t u) :
    x ∈ core S (r.D (i+1)) u ∧ Inside x (r.D j) u ∧ ¬ Contains x (r.D j) u := by
  have hf := h.far
  have hj : j+1 ≤ r.N := by omega
  have he := Block.coarser (r.divides (Nat.le_succ _) hj) ht
  have hn : ¬Contains x (r.D j) t := fun hh =>
    h.fresh (hh.down (r.pos _ hi.le) (r.pos _ (by omega)) (r.divides (by omega) hi.le))
  refine ⟨?_,(Inside.congr he).mp h.inside,(not_congr (Contains.congr he)).mp hn⟩
  obtain ⟨hx,hl,hr⟩ := mem_core.mp h.member
  have h1 := r.subcell (by omega : j+1 ≤ i+1) hi u
  have hleft : left (r.D (j+1)) t = left (r.D (j+1)) u := by rw [left,left,ht]
  have hright : right (r.D (j+1)) t = right (r.D (j+1)) u := by rw [right,right,hleft]
  apply mem_core.mpr
  refine ⟨hx,?_⟩
  cases s
  · have h2 := right_mono (r.D (i+1)) (show u ≤ t from hu)
    exact ⟨by change first x < left (r.D (j+1)) t at hs; omega,h2.trans hr⟩
  · have h2 := left_mono (r.D (i+1)) (show t ≤ u from hu)
    exact ⟨hl.trans h2,by change right (r.D (j+1)) t < last x+1 at hs; omega⟩



/-- All cheap sites in a single exit group are contained in the paying
parents of a short list of witnesses, regardless of their multiplicities. -/
theorem group_le (hi : i < r.N)
    (hh : ∀ t ∈ H, t / r.D (j+1) = p ∧
      ∃ x, r.Origin S i j t x ∧ Across s x (r.D (j+1)) t) :
    H.card ≤ 2^(i+1-j) * r.D i := by
  by_cases hne : H.Nonempty
  · obtain ⟨u,hu,hmax⟩ := extreme s hne
    obtain ⟨hup,x,hx,_⟩ := hh u hu
    have hf := hx.far
    let X := univ.filter fun y => ∃ t ∈ H, r.Origin S i j t y ∧ Across s y (r.D (j+1)) t
    have hX : ∀ y ∈ X, y ∈ core S (r.D (i+1)) u ∧
        Inside y (r.D j) u ∧ ¬Contains y (r.D j) u := by
      intro y hy
      obtain ⟨t,ht,ho,ha⟩ := (mem_filter.mp hy).2
      exact ho.common hi ha ((hh t ht).1.trans hup.symm) (hmax t ht)
    have hlen : X.card ≤ 2^(i+1-j) := by
      have h1 := R_many (X := X) (r.pos _ hi) (r.pos j (by omega))
        (r.divides (show j ≤ i+1 by omega) hi)
        (fun y hy => (hX y hy).1) (fun y hy => (hX y hy).2)
      have h2 := h1.trans_lt hx.slow
      rw [Nat.mul_comm] at h2
      exact (Nat.lt_of_mul_lt_mul_right h2).le
    let P (y : α) := sites (r.D i) (endpoint s y / r.D i)
    have hm : H ⊆ X.biUnion P := by
      intro t ht
      obtain ⟨_,y,ho,ha⟩ := hh t ht
      exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,t,ht,ho,ha⟩,
        (mem_sites (r.pos _ hi.le)).mpr (ho.at_endpoint hi ha).symm⟩
    calc
      _ ≤ _ := card_le_card hm
      _ ≤ ∑ y ∈ X, (P y).card := card_biUnion_le
      _ = X.card * r.D i := by simp [P,sites_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hlen
  · simp [not_nonempty_iff_eq_empty.mp hne]

def Happens (S : Finset α) (i j t : ℕ) : Prop := ∃ x, r.Origin S i j t x

theorem child_le (hi : i < r.N) (hj : j ≤ i) (S : Finset α) (p : ℕ) :
    ((sites (r.D (j+1)) p).filter (r.Happens S i j)).card ≤ 2 * (2^(i+1-j) * r.D i) := by
  let H (s : Bool) := (sites (r.D (j+1)) p).filter fun t =>
    ∃ x, r.Origin S i j t x ∧ Across s x (r.D (j+1)) t
  have hb (s : Bool) : (H s).card ≤ 2^(i+1-j) * r.D i := by
    apply group_le (s := s) (S := S) (p := p) hi
    intro t ht
    obtain ⟨ht,ha⟩ := mem_filter.mp ht
    exact ⟨(mem_sites (r.pos _ (by omega))).mp ht,ha⟩
  rw [two_mul]
  refine le_trans ?_ ((card_union_le (H true) (H false)).trans (Nat.add_le_add (hb _) (hb _)))
  apply card_le_card
  intro t ht
  obtain ⟨ht,x,hx⟩ := mem_filter.mp ht
  rcases hx.side with ha|ha
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,x,hx,ha⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ht,x,hx,ha⟩)



theorem card_few {A : Finset ℕ} {n m : ℕ} (H : ℕ → Finset ℕ)
    (hs : ∀ t ∈ A, ∃ k < n, t ∈ H k) (hb : ∀ k, (H k).card ≤ m) :
    A.card ≤ n*m := by
  have h1 : A ⊆ (range n).biUnion H := by
    intro t ht
    obtain ⟨k,hk,he⟩ := hs t ht
    exact mem_biUnion.mpr ⟨k,mem_range.mpr hk,he⟩
  calc
    _ ≤ _ := card_le_card h1
    _ ≤ ∑ k ∈ range n, (H k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range n, m := sum_le_sum fun k _ => hb k
    _ = _ := by simp

theorem origin_le (hi : i < r.N) (hj : j ≤ i) (S : Finset α) (p : ℕ) :
    ((sites (r.D j) p).filter (r.Happens S i j)).card ≤
      512 * (2 * (2^(i+1-j) * r.D i)) := by
  let H (k : ℕ) :=
    (sites (r.D (j+1)) (512*p+k)).filter (r.Happens S i j)
  refine card_few H ?_ (fun _ => child_le hi hj S _)
  · intro t ht
    have ht' := (mem_filter.mp ht).1
    have he := (mem_filter.mp ht).2
    have hj' : j < r.N := hj.trans_lt hi
    have h1 := (mem_sites (r.pos _ hj'.le)).mp ht'
    rw [r.step j hj',← Nat.div_div_eq_div_mul] at h1
    have h2 := Nat.mod_add_div (t / r.D (j+1)) 512
    rw [h1,Nat.add_comm] at h2
    refine ⟨t/r.D (j+1)%512,Nat.mod_lt _ (by decide),?_⟩
    exact mem_filter.mpr ⟨(mem_sites (r.pos _ hj')).mpr h2.symm,he⟩


theorem origin_gain (hi : i < r.N) (hj : j ≤ i) (S : Finset α) (p : ℕ) :
    128^(i+1-j) * (2^(i+1-j) *
      ((sites (r.D j) p).filter (r.Happens S i j)).card) ≤
      2^19 * r.D j := by
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (origin_le hi hj S p))) ?_
  rw [r.expand (show j ≤ i+1 by omega) hi,r.step i hi]
  have hp : (128 : ℕ)^(i+1-j) * 2^(i+1-j) * 2^(i+1-j) = 512^(i+1-j) := by
    rw [← mul_pow,← mul_pow]; norm_num
  calc
    _ = (128^(i+1-j) * 2^(i+1-j) * 2^(i+1-j)) *
        (512*2*512*r.D (i+1)) := by ring
    _ ≤ _ := by rw [hp]; exact le_of_eq (by ring)

end Rows
end Erdos1183.Tree.Nest



