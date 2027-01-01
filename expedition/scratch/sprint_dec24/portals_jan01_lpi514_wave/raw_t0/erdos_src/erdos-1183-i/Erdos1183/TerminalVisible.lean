import Erdos1183.TerminalPacking
import Erdos1183.TerminalBinary

/-! Every visible shift adds another separated site unless a short
cycle already certifies that it is small. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {D : Neighbourhood} {X Y S : Finset ℕ} {u P k : ℕ}

theorem short_cycle (hX : X.Nonempty) (hc : X.card ≤ P)
    (hs : ∀ x ∈ X, ∃ y ∈ X, ((x : ℤ)+u)-y ∈ D.sets 2) : D.Small P u := by
  choose! f hf hclose using hs
  have hstep : ∀ n : ℕ, ∀ x ∈ X,
      f^[n] x ∈ X ∧ ((x : ℤ)+(n : ℤ)*u)-(f^[n] x) ∈ D.sets (2*n) := by
    intro n
    induction n with
    | zero => exact fun x hx => ⟨hx,by simpa using D.zero 0⟩
    | succ n ih =>
      intro x hx
      obtain ⟨hf',h⟩ := ih x hx
      rw [Function.iterate_succ_apply',Nat.mul_succ]
      refine ⟨hf _ hf',?_⟩
      convert D.add h (hclose _ hf') using 1
      push_cast
      ring
  obtain ⟨x,hx⟩ := hX
  have hlt : X.card < (range (P+1)).card := by rw [card_range]; omega
  obtain ⟨i,hi,j,hj,hn,hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun n => f^[n] x) hlt (fun n _ => (hstep n x hx).1)
  rw [mem_range] at hi hj
  have hh : ∀ i j, i < j → j ≤ P → f^[i] x = f^[j] x → D.Small P u := by
    intro i j hij hj he
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hij.le
    refine ⟨a,by omega,by omega,?_⟩
    have h := (hstep a _ (hstep i x hx).1).2
    rw [← Function.iterate_add_apply,Nat.add_comm a i,← he] at h
    simpa using h
  rcases lt_or_gt_of_ne hn with h | h
  · exact hh i j h (by omega) hij
  · exact hh j i h (by omega) hij.symm

theorem Packing.grow (h : D.Packing X) (hX : X.Nonempty) (hc : X.card ≤ P)
    (hv : ¬ D.Small P u) :
    ∃ x ∈ X, x+u ∉ X ∧ D.Packing (insert (x+u) X) := by
  have he : ∃ x ∈ X, ∀ y ∈ X, ((x : ℤ)+u)-y ∉ D.sets 2 := by
    by_contra! hn
    exact hv (short_cycle hX hc hn)
  obtain ⟨x,hx,hn⟩ := he
  have hn' : ∀ y ∈ X, ((x+u : ℕ) : ℤ)-y ∉ D.sets 2 := by simpa using hn
  refine ⟨x,hx,fun hm => hn' _ hm (by simpa using D.zero 2),?_⟩
  intro y hy z hz hh
  rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with he | hz
  · exact he.symm
  · exact (hn' _ hz hh).elim
  · subst z
    exact (hn' _ hy (by rw [← neg_sub]; exact D.neg hh)).elim
  · exact h _ hy _ hz hh

variable {α : Type*} [DecidableEq α] {wt : α → ℕ} {W : Finset α}

theorem visible_packing (hc : W.card ≤ P) (hv : ∀ x ∈ W, ¬D.Small P (wt x)) :
    ∃ X ⊆ sums (binary wt) W, D.Packing X ∧ X.card = W.card+1 := by
  induction W using Finset.induction with
  | empty =>
    refine ⟨{0},singleton_subset_iff.mpr (binary_sums.mpr ⟨∅,Subset.rfl,by simp [weight]⟩),
      fun _ hx _ hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm,rfl⟩
  | @insert x W hx ih =>
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨X,hX,h,hs⟩ := ih (by omega) (fun _ hm => hv _ (mem_insert_of_mem hm))
    obtain ⟨z,hz,hn,hp⟩ := h.grow (card_pos.mp (by omega)) (by omega)
      (hv x (mem_insert_self _ _))
    refine ⟨insert (z+wt x) X,?_,hp,by rw [card_insert_of_notMem hn,card_insert_of_notMem hx,hs]⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · obtain ⟨A,ha,rfl⟩ := binary_sums.mp (hX hz)
      refine binary_sums.mpr ⟨insert x A,insert_subset_insert x ha,?_⟩
      rw [weight,sum_insert (fun hm => hx (ha hm)),Nat.add_comm]
      rfl
    · obtain ⟨A,ha,rfl⟩ := binary_sums.mp (hX hy)
      exact binary_sums.mpr ⟨A,ha.trans (subset_insert _ _),rfl⟩


variable [PartialOrder α] [Fintype α] {a : ℕ}

noncomputable def visible (D : Neighbourhood) (wt : α → ℕ) (P : ℕ) :=
  univ.filter fun x => ¬ D.Small P (wt x)

omit [DecidableEq α] [PartialOrder α] in
@[simp] theorem mem_visible {x : α} :
    x ∈ D.visible wt P ↔ ¬ D.Small P (wt x) := by simp [visible]

theorem Guard.visible_bound (h : D.Guard S k) (hk : 0 < k)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (ha : Anti W) (hv : W ⊆ D.visible wt (k*k*k)) : W.card ≤ 2*(k*k*k) := by
  by_contra! hlarge
  let P := k*k*k
  obtain ⟨X,hx,hc⟩ := exists_subset_card_eq (show P ≤ W.card by dsimp [P]; omega)
  obtain ⟨Y,hy,hd⟩ := exists_subset_card_eq (show P ≤ (W \ X).card by
    have := card_sdiff_add_card_eq_card hx
    dsimp [P] at *
    omega)
  have hy' : Y ⊆ W := hy.trans sdiff_subset
  have hdis : Disjoint X Y := disjoint_sdiff.mono_right hy
  obtain ⟨U,hu,hU,hc'⟩ := visible_packing hc.le
    (fun _ hm => mem_visible.mp (hv (hx hm)))
  obtain ⟨V,hv',hV,hd'⟩ := visible_packing hd.le
    (fun _ hm => mem_visible.mp (hv (hy' hm)))
  refine h.no_product hk hU hV (by rw [hc',hc]; exact Nat.le_succ _)
    (by rw [hd',hd]; exact Nat.le_succ _) (a := a+weight wt (predSet W)) ?_
  intro u hum v hvm
  obtain ⟨I,hI,rfl⟩ := binary_sums.mp (hu hum)
  obtain ⟨J,hJ,rfl⟩ := binary_sums.mp (hv' hvm)
  rw [Nat.add_assoc]
  refine ha.expose hs _ (binary_sums.mpr ⟨I ∪ J,union_subset (hI.trans hx) (hJ.trans hy'),?_⟩)
  exact sum_union (hdis.mono hI hJ)

end Erdos1183.Terminal.Neighbourhood
