import Erdos1183.TreeBins

/-! An incoming item at least as heavy as a short ancestor interval is
already present at that ancestor. Otherwise the traces immediately
before and after inserting it would place points too far apart in
one and the same ancestor copy. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P Q : Node α} {wt : α → ℕ} {X Y : Finset α} {x : α}
    {A T : ℕ} {U : Tile}

theorem adjacent (hx : x ∈ X) :
    ∃ I ∈ traces X, x ∉ I ∧ insert x I ∈ traces X := by
  let I := X.filter (· < x)
  have hs : I ⊆ X := filter_subset _ _
  have hi : I ∈ traces X := by
    refine mem_traces.mpr ⟨hs,?_⟩
    intro a b ha hb he
    exact mem_filter.mpr ⟨ha,he.trans_lt (mem_filter.mp hb).2⟩
  refine ⟨I,hi,fun hm => lt_irrefl _ (mem_filter.mp hm).2,
    mem_traces.mpr ⟨insert_subset hx hs,?_⟩⟩
  intro a b ha hb he
  rcases mem_insert.mp hb with rfl|h
  · rcases he.eq_or_lt with rfl|hlt
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨ha,hlt⟩)
  exact mem_insert_of_mem ((mem_traces.mp hi).2 ha h he)

theorem Parent.retained (hp : Parent P Q wt) (hs : P.length wt < T)
    (hx : x ∈ Q.carry) (hw : T ≤ wt x) : x ∈ P.carry := by
  by_contra hn
  obtain ⟨I,hi,hni,hj⟩ := adjacent hx
  have he : insert x I ∩ P.carry = I ∩ P.carry := by
    ext y
    by_cases hy : y = x
    · subst y;simp [hn]
    simp [hy]
  have hQ (J : Finset α) : Q.Copy wt J (Q.start wt J) :=
    ⟨0,Nat.succ_pos _,Nat.add_zero _⟩
  obtain ⟨a,ha,hea⟩ := hp.copy hi (hQ _)
  obtain ⟨b,hb,heb⟩ := hp.copy hj (hQ _)
  rw [he] at heb
  unfold Node.start at hea heb
  unfold weight at hea heb
  rw [sum_insert hni] at heb
  omega

theorem Bridge.retained (B : Bridge P Q wt U T A)
    (hx : x ∈ Q.carry) (hw : T ≤ wt x) : x ∈ P.projected wt T U.b := by
  by_contra hn
  have hh := B.parent.retained B.small hx hw
  have hi : x ∈ (P.child wt U).carry \
      ((P.child wt U).carry ∩ P.projected wt T U.b) :=
    mem_sdiff.mpr ⟨hh,fun h => hn (mem_inter.mp h).2⟩
  exact hw.not_gt (Node.rest_light Subset.rfl ⟨le_rfl,U.ordered⟩ B.clean B.pos hi)

end Erdos1183.Tree


