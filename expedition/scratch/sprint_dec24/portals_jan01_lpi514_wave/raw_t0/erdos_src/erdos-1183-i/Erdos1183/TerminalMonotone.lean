import Erdos1183.Ideal
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite monotone extraction with explicit cardinal loss.
Values and the key of an item may have ties. Later applications use
an injective key refining the cardinal order on ideals. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {β ι : Type*} [DecidableEq β]
variable {X Y : Finset β} {key val : β → ℕ}

def Ascending (key val : β → ℕ) (X : Finset β) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, key x < key y → val x ≤ val y

def Descending (key val : β → ℕ) (X : Finset β) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, key x < key y → val y ≤ val x

def OrderedOn (key val : β → ℕ) (X : Finset β) : Prop :=
  Ascending key val X ∨ Descending key val X

omit [DecidableEq β] in
theorem OrderedOn.sub (h : OrderedOn key val X) (hs : Y ⊆ X) : OrderedOn key val Y :=
  h.imp (fun h _ hx _ hy => h _ (hs hx) _ (hs hy))
    (fun h _ hx _ hy => h _ (hs hx) _ (hs hy))

theorem Ascending.last {x : β} (h : Ascending key val X)
    (hl : ∀ y ∈ X, key y < key x ∧ val y ≤ val x) : Ascending key val (insert x X) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with hb | hb
  · exact (hab.ne (congrArg key hb.symm)).elim
  · exact (Nat.lt_asymm hab (hl _ hb).1).elim
  · subst b
    exact (hl _ ha).2
  · exact h _ ha _ hb hab

theorem monotone_extract (key val : β → ℕ) (X : Finset β) :
    ∃ Y ⊆ X, OrderedOn key val Y ∧ X.card ≤ Y.card^2 := by
  let L := X.powerset.filter (OrderedOn key val)
  have h0 : Ascending key val ∅ := fun _ hx => (notMem_empty _ hx).elim
  have hne : L.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),Or.inl h0⟩⟩
  obtain ⟨Y,hy,hymax⟩ := exists_max_image L Finset.card hne
  obtain ⟨hy,ho⟩ := mem_filter.mp hy
  refine ⟨Y,mem_powerset.mp hy,ho,?_⟩
  let Q := fun x => X.powerset.filter fun W =>
    Ascending key val W ∧ ∀ y ∈ W, key y < key x ∧ val y ≤ val x
  have hqn : ∀ x, (Q x).Nonempty := fun _ =>
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h0,fun _ hz => (notMem_empty _ hz).elim⟩⟩
  choose T ht hmax using fun x => exists_max_image (Q x) Finset.card (hqn x)
  have hsub : ∀ x, T x ⊆ X := fun x => mem_powerset.mp (mem_filter.mp (ht x)).1
  have hlast : ∀ x, ∀ y ∈ T x, key y < key x ∧ val y ≤ val x :=
    fun x => (mem_filter.mp (ht x)).2.2
  have ha : ∀ x, Ascending key val (insert x (T x)) :=
    fun x => ((mem_filter.mp (ht x)).2.1).last (hlast x)
  have hcard : ∀ x, (insert x (T x)).card = (T x).card+1 := fun x =>
    card_insert_of_notMem (fun hx => (Nat.lt_irrefl _) (hlast x x hx).1)
  have hle : ∀ x ∈ X, (T x).card < Y.card := by
    intro x hx
    have hm : insert x (T x) ∈ L := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx (hsub x)),Or.inl (ha x)⟩
    exact (hcard x).symm.trans_le (hymax _ hm)
  let U := fun j => X.filter fun x => (T x).card = j
  have hU : ∀ j, (U j).card ≤ Y.card := by
    intro j
    refine hymax _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),Or.inr ?_⟩)
    intro x hx y hy hxy
    obtain ⟨hx,hcx⟩ := mem_filter.mp hx
    obtain ⟨_,hcy⟩ := mem_filter.mp hy
    by_contra! hlt
    have hm : insert x (T x) ∈ Q y := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (hsub x)),ha x,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨hxy,hlt.le⟩
      · exact ⟨(hlast x z hz).1.trans hxy,(hlast x z hz).2.trans hlt.le⟩
    have := hmax y _ hm
    rw [hcard] at this
    omega
  have hu : X ⊆ (range Y.card).biUnion U :=
    fun x hx => mem_biUnion.mpr ⟨_,mem_range.mpr (hle x hx),mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    X.card ≤ ((range Y.card).biUnion U).card := card_le_card hu
    _ ≤ ∑ j ∈ range Y.card, (U j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range Y.card, Y.card := sum_le_sum (fun _ _ => hU _)
    _ = Y.card^2 := by rw [sum_const,Nat.nsmul_eq_mul,card_range,pow_two]

theorem ordered_extract (key : β → ℕ) (vals : ι → β → ℕ) (R : Finset ι) (X : Finset β) :
    ∃ Y ⊆ X, (∀ i ∈ R, OrderedOn key (vals i) Y) ∧ X.card ≤ Y.card^(2^R.card) := by
  induction R using Finset.induction with
  | empty => exact ⟨X,Subset.rfl,by simp,by simp⟩
  | @insert j R hj ih =>
    obtain ⟨Y,hy,ho,hc⟩ := ih
    obtain ⟨Z,hz,hj',hc'⟩ := monotone_extract key (vals j) Y
    refine ⟨Z,hz.trans hy,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hj'
      · exact (ho _ hi).sub hz
    · rw [card_insert_of_notMem hj,Nat.pow_succ',Nat.pow_mul]
      exact hc.trans (Nat.pow_le_pow_left hc' _)

end Erdos1183.Terminal
