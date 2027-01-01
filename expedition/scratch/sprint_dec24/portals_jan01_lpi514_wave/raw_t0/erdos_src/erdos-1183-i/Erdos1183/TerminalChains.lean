import Erdos1183.TerminalPeaks
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Hall.Finite

/-! Finite chain partition. Give every vertex a distinct larger
successor or terminal colour by Hall's marriage theorem. Following
successor paths produces at most w chains. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {w : ℕ} {f : α → α ⊕ Fin w} {x y : α} {k : Fin w} {m n : ℕ}

def WidthLE (α : Type*) [PartialOrder α] (w : ℕ) : Prop :=
  ∀ X : Finset α, Anti X → X.card ≤ w

def ChainCover (c : α → Fin w) : Prop :=
  ∀ x y, c x = c y → x ≤ y ∨ y ≤ x

noncomputable def upperTargets (w : ℕ) (x : α) : Finset (α ⊕ Fin w) :=
  (univ.filter (fun y => x < y)).disjSum univ

theorem WidthLE.hall (hw : WidthLE α w) (X : Finset α) :
    X.card ≤ (X.biUnion (upperTargets w)).card := by
  by_cases hn : X.Nonempty
  · let Y := X.filter fun y => ∃ x ∈ X, x < y
    have hy : Y ⊆ X := filter_subset _ _
    have ha : Anti (X \ Y) := by
      intro x y hx hy hle
      by_contra hne
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp hy).1,x,(mem_sdiff.mp hx).1,lt_of_le_of_ne hle hne⟩)
    have hs : Y.disjSum (univ : Finset (Fin w)) ⊆ X.biUnion (upperTargets w) := by
      intro t ht
      rcases mem_disjSum.mp ht with ⟨y,hy,rfl⟩ | ⟨k,-,rfl⟩
      · obtain ⟨x,hx,hlt⟩ := (mem_filter.mp hy).2
        exact mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,hlt⟩)⟩
      · obtain ⟨x,hx⟩ := hn
        exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr (mem_univ _)⟩
    have hb := hw _ ha
    have hu := card_sdiff_add_card_eq_card hy
    apply le_trans _ (card_le_card hs)
    rw [card_disjSum,card_univ,Fintype.card_fin]
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

omit [DecidableEq α] in
theorem WidthLE.successor (hw : WidthLE α w) :
    ∃ f : α → α ⊕ Fin w, Function.Injective f ∧
      ∀ x y, f x = Sum.inl y → x < y := by
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' (upperTargets w)).mp hw.hall
  refine ⟨f,hf,?_⟩
  intro x y h
  have hx := ht x
  rw [h,upperTargets,inl_mem_disjSum] at hx
  exact (mem_filter.mp hx).2

/-- A path of n proper successor edges before exit at colour k. -/
inductive Reaches (f : α → α ⊕ Fin w) : α → Fin w → ℕ → Prop
  | last {x : α} {k : Fin w} (h : f x = Sum.inr k) : Reaches f x k 0
  | more {x y : α} {k : Fin w} {n : ℕ} (h : f x = Sum.inl y) (hy : Reaches f y k n) : Reaches f x k (n+1)

omit [DecidableEq α] in
theorem reaches_exists (hs : ∀ x y, f x = Sum.inl y → x < y) (x : α) :
    ∃ k n, Reaches f x k n := by
  let upper := fun x : α => univ.filter fun y => x ≤ y
  have aux : ∀ n x, (upper x).card ≤ n → ∃ k m, Reaches f x k m := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hp : 0 < (upper x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
      omega
    | succ n ih =>
      intro x hx
      cases he : f x with
      | inr k => exact ⟨k,0,.last he⟩
      | inl y =>
        have hlt := hs _ _ he
        have hu : upper y ⊂ upper x := by
          refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,hlt.le.trans (mem_filter.mp hz).2⟩,?_⟩
          intro h
          exact hlt.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x,le_rfl⟩))).2
        have hc := card_lt_card hu
        obtain ⟨k,m,hr⟩ := ih y (by omega)
        exact ⟨k,m+1,.more he hr⟩
  exact aux _ x le_rfl

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem Reaches.unique (hx : Reaches f x k n) (hy : Reaches f y k n)
    (hf : Function.Injective f) : x = y := by
  induction hx generalizing y with
  | last h =>
    cases hy with
    | last h' => exact hf (h.trans h'.symm)
  | more h _ ih =>
    cases hy with
    | more h' hr => exact hf (h.trans ((congrArg Sum.inl (ih hr)).trans h'.symm))

omit [DecidableEq α] [Fintype α] in
theorem Reaches.order (hx : Reaches f x k m) (hy : Reaches f y k n)
    (hf : Function.Injective f) (hs : ∀ x y, f x = Sum.inl y → x < y)
    (hle : m ≤ n) : y ≤ x := by
  induction hy with
  | last h =>
    obtain rfl := Nat.eq_zero_of_le_zero hle
    exact (hx.unique (.last h) hf).ge
  | @more y z k n h hr ih =>
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · subst m
      exact (hx.unique (.more h hr) hf).ge
    · exact (hs _ _ h).le.trans (ih hx (Nat.le_of_lt_succ hlt))

omit [DecidableEq α] in
theorem WidthLE.chain_cover (hw : WidthLE α w) : ∃ c : α → Fin w, ChainCover c := by
  obtain ⟨f,hf,hs⟩ := hw.successor
  choose c n hn using reaches_exists hs
  refine ⟨c,?_⟩
  intro x y heq
  have hx := hn x
  rw [heq] at hx
  rcases le_total (n x) (n y) with h | h
  · exact Or.inr (hx.order (hn y) hf hs h)
  · exact Or.inl ((hn y).order hx hf hs h)

end Erdos1183.Terminal
