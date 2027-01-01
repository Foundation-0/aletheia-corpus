import Erdos1183.TerminalProjection

/-! Select a trace avoiding any large prescribed one-sided pattern. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {Y T : Finset α} {g : ℕ}

/-- A trace avoiding every prescribed event fixing more than g bits. -/
theorem avoid_fixed {ι : Type*} (Y : Finset α) (R : Finset ι) (bits : ι → Finset α)
    (value : ι → Prop) (hb : ∀ i ∈ R, bits i ⊆ Y) (hg : R.card < 2^g) :
    ∃ T ⊆ Y, ∀ i ∈ R, (∀ x ∈ bits i, x ∈ T ↔ value i) → (bits i).card ≤ g := by
  let E := fun i => Y.powerset.filter
    (fun T : Finset α => g < (bits i).card ∧ (∀ x ∈ bits i, x ∈ T ↔ value i))
  by_contra! h
  have hc : ∀ T ∈ Y.powerset, ∃ i ∈ R, T ∈ E i := by
    intro T ht
    obtain ⟨i,hi,hv,hs⟩ := h T (mem_powerset.mp ht)
    exact ⟨i,hi,mem_filter.mpr ⟨ht,hs,hv⟩⟩
  obtain ⟨i,hi,hn,hle⟩ := large_branch _ _ _ (powerset_nonempty Y) hc
  obtain ⟨T,hT⟩ := hn
  have hf : (E i).card * 2^g ≤ 2^Y.card := by
    refine fixed_count (hb i hi) (filter_subset _ _) ?_ (le_of_lt (mem_filter.mp hT).2.1)
    intro X hx Z hz x hb h
    exact ((mem_filter.mp hz).2.2 x hb).mpr (((mem_filter.mp hx).2.2 x hb).mp h)
  rw [card_powerset] at hle
  have hlt := Nat.mul_lt_mul_of_pos_right hg (card_pos.mpr (show (E i).Nonempty from ⟨T,hT⟩))
  rw [Nat.mul_comm (2^g)] at hlt
  omega

variable [PartialOrder α] {x y : α} {I J : Finset α}

noncomputable def below (Y : Finset α) (x : α) : Finset α :=
  Y.filter (· ≤ x)

noncomputable def above (Y : Finset α) (x : α) : Finset α :=
  Y.filter (x ≤ ·)

omit [DecidableEq α] in
@[simp] theorem mem_below : y ∈ below Y x ↔ y ∈ Y ∧ y ≤ x := mem_filter

omit [DecidableEq α] in
@[simp] theorem mem_above : y ∈ above Y x ↔ y ∈ Y ∧ x ≤ y := mem_filter

structure Balanced (Y T : Finset α) (g : ℕ) : Prop where
  lo : ∀ x, below Y x ⊆ T → (below Y x).card ≤ g
  hi : ∀ x, Disjoint (above Y x) T → (above Y x).card ≤ g

structure BalancedAt (Y T : Finset α) (g : ℕ) (x : α) : Prop where
  lo : below Y x ⊆ T → (below Y x).card ≤ g
  hi : Disjoint (above Y x) T → (above Y x).card ≤ g

theorem exists_balanced_on (Y K : Finset α) (hg : K.card * 2 < 2^g) :
    ∃ T ⊆ Y, ∀ x ∈ K, BalancedAt Y T g x := by
  let R := K ×ˢ ({false,true} : Finset Bool)
  let f := fun p : α × Bool => if p.2 then below Y p.1 else above Y p.1
  have hsub : ∀ p ∈ R, f p ⊆ Y := by
    intro p _
    dsimp [f]
    split <;> exact filter_subset _ _
  have hcard : R.card < 2^g := by simpa [R,card_product] using hg
  obtain ⟨T,ht,h⟩ := avoid_fixed Y R f (fun p => p.2 = true) hsub hcard
  refine ⟨T,ht,fun x hK => ⟨?_,?_⟩⟩
  · intro hx
    exact h (x,true) (by simp [R,hK]) (fun y hy => ⟨fun _ => rfl,fun _ => hx hy⟩)
  · intro hx
    apply h (x,false) (by simp [R,hK])
    intro y hy
    exact ⟨fun h => (disjoint_left.mp hx hy h).elim, by simp⟩

theorem exists_balanced [Fintype α] (Y : Finset α) (hg : Fintype.card α * 2 < 2^g) :
    ∃ T ⊆ Y, Balanced Y T g := by
  obtain ⟨T,hT,h⟩ := exists_balanced_on Y univ (g := g) (by simpa using hg)
  exact ⟨T,hT,⟨fun x => (h x (mem_univ _)).lo,fun x => (h x (mem_univ _)).hi⟩⟩

theorem Balanced.down (h : Balanced Y T g) (hi : IsIdeal I) (ht : Y ∩ I = T)
    (hx : x ∈ I) : (below Y x).card ≤ g := by
  apply h.lo x
  intro y hy
  obtain ⟨hy,hxy⟩ := mem_below.mp hy
  exact ht ▸ (mem_inter.mpr ⟨hy,hi hxy hx⟩ : y ∈ Y ∩ I)

theorem Balanced.up (h : Balanced Y T g) (hj : IsIdeal J) (ht : Y ∩ J = T)
    (hx : x ∉ J) : (above Y x).card ≤ g := by
  apply h.hi x
  apply disjoint_left.mpr
  intro y hy hyt
  exact hx (hj (mem_above.mp hy).2 (mem_inter.mp (ht.symm ▸ hyt : y ∈ Y ∩ J)).2)

theorem Balanced.touches (h : Balanced Y T g)
    (hi : IsIdeal I) (hti : Y ∩ I = T) (hx : x ∈ I)
    (hj : IsIdeal J) (htj : Y ∩ J = T) (hx' : x ∉ J) :
    (neighbors Y x).card ≤ 2 * g := by
  have hsub : neighbors Y x ⊆ below Y x ∪ above Y x := by
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_neighbors.mp hy
    exact mem_union.mpr (hxy.imp (fun l => mem_below.mpr ⟨hy,l⟩) (fun l => mem_above.mpr ⟨hy,l⟩))
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := h.down hi hti hx
  have h3 := h.up hj htj hx'
  omega

end Erdos1183.Terminal
