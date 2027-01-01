import UniversalDet.Search
import UniversalDet.Pair
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Induction

/-!
# Absoluteness tests for projections

A missing internal branch through a tree in a transitive ZFC universe gives an
ordinal rank there. A rank can be used even when the scope of possible paths
changes. We keep the two scopes explicit, including for the synchronized product.
-/
namespace UniversalDet.Search
open Descriptive
universe u v z
variable {A : Type u} {X : Type u} {Y : Type v} {Z : Type z}

def Path (T : tree A) (a : Play A) := ∀ n, prefixAt a n ∈ T

def Ranked (T : tree A) : Prop :=
  ∃ ρ : List A → Ordinal.{u}, ∀ t a, t ++ [a] ∈ T → ρ (t ++ [a]) < ρ t

/-- A transitive model containing this tree can produce either an internal path
or an ordinal rank. The rank is tested on finite nodes only. -/
def PathOrRank (T : tree A) (L : Play A → Prop) :=
  (∃ a, L a ∧ Path T a) ∨ Ranked T

theorem Ranked.no_path {T : tree A} (hr : Ranked T) {a : Play A} (h : Path T a) : False := by
  obtain ⟨ρ,hρ⟩ := hr
  have descend (n) : ρ (prefixAt a (n+1)) < ρ (prefixAt a n) := by
    have hh := h (n+1)
    rw [prefix_succ] at hh ⊢
    exact hρ _ _ hh
  exact (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_lt).elim
    ⟨fun n => ρ (prefixAt a n),descend⟩

private def Child (T : tree A) (b a : List A) := ∃ x, b = a ++ [x] ∧ b ∈ T

/-- For one universe of discourse, produce the ordinal rank explicitly. -/
theorem ranked_of_no_path (T : tree A) (hn : ∀ a, ¬Path T a) : Ranked T := by
  have root : Acc (Child T) [] := by
    by_contra bad
    obtain ⟨f,h0,hf⟩ := not_acc_iff_exists_descending_chain.mp bad
    let a : Play A := fun n => (hf n).choose
    have heq (n : ℕ) : prefixAt a n = f n := by
      induction n with
      | zero => simp [prefixAt,h0]
      | succ n ih =>
        rw [prefix_succ,ih]
        exact (hf n).choose_spec.1.symm
    apply hn a
    intro n
    have hi : prefixAt a (n+1) ∈ T := by rw [heq]; exact (hf n).choose_spec.2
    rw [prefix_succ] at hi
    exact T.prop hi
  have acc (t : List A) : Acc (Child T) t := by
    induction t using List.reverseRecOn with
    | nil => exact root
    | append_singleton t a ih =>
      by_cases hta : t ++ [a] ∈ T
      · exact ih.inv ⟨a,rfl,hta⟩
      · apply Acc.intro
        rintro _ ⟨b,rfl,hb⟩
        exact (hta (T.prop hb)).elim
  exact ⟨fun t => (acc t).rank,fun t a h => Acc.rank_lt_of_rel (acc t) ⟨a,rfl,h⟩⟩

theorem path_or_rank (T : tree A) : PathOrRank T (fun _ => True) := by
  by_cases h : ∃ a, Path T a
  · obtain ⟨a,ha⟩ := h
    exact Or.inl ⟨a,trivial,ha⟩
  · exact Or.inr (ranked_of_no_path T (fun a ha => h ⟨a,ha⟩))

/-- Fix the input and regard the witness coordinate as a tree in its own right. -/
def sectionAt (T : tree (X × Y)) (x : Play X) : tree Y :=
  ⟨{l | (prefixAt x l.length).zip l ∈ T}, by
    intro t a h
    change (prefixAt x (t ++ [a]).length).zip (t ++ [a]) ∈ T at h
    rw [List.length_append,List.length_singleton,prefix_succ,List.zip_append (prefix_length x _)] at h
    exact Tree.mem_of_append h⟩

theorem section_path (T : tree (X × Y)) (x : Play X) (w : Play Y) :
    Path (sectionAt T x) w ↔ Branch T x w := by
  unfold Path Branch
  apply forall_congr'
  intro n
  change ((prefixAt x (prefixAt w n).length).zip (prefixAt w n) ∈ T) ↔ _
  have heq : (prefixAt x n).zip (prefixAt w n) = prefixAt (fun i => (x i,w i)) n := by
    apply List.ext_getElem
    · simp [prefix_length]
    · intro i h₁ h₂
      simp [List.getElem_zip,prefixAt]
  rw [prefix_length,heq]

theorem project_of_external_branch {T : tree (X × Y)} {x : Play X} {w : Play Y}
    {H : Play Y → Prop} (hr : PathOrRank (sectionAt T x) H)
    (h : Branch T x w) : Projects T H x := by
  rcases hr with ⟨v,hv,bv⟩ | r
  · exact ⟨v,hv,(section_path T x v).mp bv⟩
  · exact (r.no_path ((section_path T x w).mpr h)).elim

def synchronized (t : PairTrees X Y Z) : tree (X × Y × Z) :=
  ⟨{l | l.map (fun a => (a.1, a.2.1)) ∈ t.positive ∧
        l.map (fun a => (a.1, a.2.2)) ∈ t.negative}, by
    rintro l b ⟨hp,hn⟩
    rw [List.map_append,List.map_singleton] at hp hn
    exact ⟨t.positive.prop hp,t.negative.prop hn⟩⟩

theorem synchronized_path (t : PairTrees X Y Z) (a : Play (X × Y × Z)) :
    Path (synchronized t) a ↔
    Branch t.positive (fun i => (a i).1) (fun i => (a i).2.1) ∧
    Branch t.negative (fun i => (a i).1) (fun i => (a i).2.2) := by
  unfold Path Branch
  rw [← forall_and]
  apply forall_congr'
  intro n
  change ((prefixAt a n).map (fun z => (z.1,z.2.1)) ∈ t.positive ∧
    (prefixAt a n).map (fun z => (z.1,z.2.2)) ∈ t.negative) ↔ _
  simp only [prefixAt,List.map_ofFn,Function.comp_def]

def tripleScope (I : Play X → Prop) (H : Play Y → Prop) (K : Play Z → Prop)
    (a : Play (X × Y × Z)) :=
  I (fun i => (a i).1) ∧ H (fun i => (a i).2.1) ∧ K (fun i => (a i).2.2)

theorem synchronized_rank {t : PairTrees X Y Z}
    {I : Play X → Prop} {H : Play Y → Prop} {K : Play Z → Prop} {A : Play X → Prop}
    (h : t.Represents I H K A) (hr : PathOrRank (synchronized t) (tripleScope I H K)) :
    Ranked (synchronized t) := by
  rcases hr with ⟨a,⟨hx,hw,hv⟩,ha⟩ | r
  · obtain ⟨pos,neg⟩ := (synchronized_path t a).mp ha
    obtain ⟨p,n⟩ := h _ hx
    exact (n.mp ⟨_,hv,neg⟩ (p.mp ⟨_,hw,pos⟩)).elim
  · exact r

theorem no_simultaneous {t : PairTrees X Y Z} {x : Play X}
    (r : Ranked (synchronized t)) {H : Play Y → Prop} {K : Play Z → Prop}
    (pos : Projects t.positive H x) (neg : Projects t.negative K x) : False := by
  obtain ⟨w,_,hw⟩ := pos
  obtain ⟨v,_,hv⟩ := neg
  exact r.no_path ((synchronized_path t (fun n => (x n,w n,v n))).mpr ⟨hw,hv⟩)

end UniversalDet.Search
