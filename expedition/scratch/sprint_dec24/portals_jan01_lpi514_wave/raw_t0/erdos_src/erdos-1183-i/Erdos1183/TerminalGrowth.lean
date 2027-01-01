import Erdos1183.TerminalOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An elementary one-direction growth lemma. If an old sumset has
no K-gap row in the direction of an additional binary choice, then it
has at most K times as many sites as the new part. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {S T : Finset ℕ} {x w n K D : ℕ}

theorem first_exit (hs : ∀ y ∈ S, y+w ∈ T) (hx : x ∈ S) (hn : x+n*w ∉ S) :
    ∃ j < n, x+(j+1)*w ∈ T \ S := by
  induction n with
  | zero => simp [hx] at hn
  | succ n ih =>
    by_cases h : x+n*w ∈ S
    · refine ⟨n,Nat.lt_succ_self _,mem_sdiff.mpr ⟨?_,hn⟩⟩
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact hs _ h
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j,by omega,hj'⟩

theorem boundary_growth (h : S ⊆ T) (hs : ∀ y ∈ S, y+w ∈ T)
    (hn : ∀ a, ¬row a w K ⊆ S) :
    S.card ≤ K * (T.card - S.card) := by
  let E := fun j => (T \ S).image (fun y => y-(j+1)*w)
  have hsub : S ⊆ (range K).biUnion E := by
    intro x hx
    have hu : ∃ n ≤ K, x+n*w ∉ S := by
      by_contra! hh
      apply hn x
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_row.mp hy
      exact hh i hi
    obtain ⟨n,hn',hu⟩ := hu
    obtain ⟨j,hj,hj'⟩ := first_exit hs hx hu
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (hj.trans_le hn'),
      mem_image.mpr ⟨_,hj',Nat.add_sub_cancel _ _⟩⟩
  calc
    S.card ≤ ((range K).biUnion E).card := card_le_card hsub
    _ ≤ ∑ i ∈ range K, (E i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range K, (T \ S).card := sum_le_sum fun _ _ => card_image_le
    _ = K*(T.card-S.card) := by rw [sum_const,card_range,Nat.nsmul_eq_mul,card_sdiff_of_subset h]

variable {α : Type*} [DecidableEq α] {F : Finset α → Finset ℕ}
variable {X Y Z : Finset α} {wt : α → ℕ}

/-- A system of finite sumsets admitting the binary shifts wt x.
The full factor at x may have other choices as well. -/
structure Shifts (F : Finset α → Finset ℕ) (X : Finset α) (wt : α → ℕ) : Prop where
  init : (F ∅).Nonempty
  mono : ∀ ⦃Y Z⦄, Y ⊆ Z → Z ⊆ X → F Y ⊆ F Z
  add : ∀ ⦃Y x⦄, Y ⊆ X → x ∈ X → x ∉ Y → ∀ a ∈ F Y, a+wt x ∈ F (insert x Y)

theorem Shifts.sub (h : Shifts F X wt) (hy : Y ⊆ X) : Shifts F Y wt :=
  ⟨h.init,fun _ _ hl hu => h.mono hl (hu.trans hy),
    fun _ _ hs hx => h.add (hs.trans hy) (hy hx)⟩

theorem Shifts.linear (h : Shifts F X wt)
    (hn : ∀ i ∈ X, ∀ a, ¬row a (wt i) K ⊆ F X)
    (hy : Y ⊆ X) (hz : Z ⊆ X) (hd : Disjoint Y Z) :
    Z.card * (F Y).card ≤ K * ((F (Y ∪ Z)).card - (F Y).card) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert i Z hi ih =>
    have hx := hz (mem_insert_self i Z)
    have hz' : Z ⊆ X := (subset_insert _ _).trans hz
    have hd' : Disjoint Y Z := hd.mono_right (subset_insert _ _)
    have ht := ih hz' hd'
    have hu := union_subset hy hz'
    have hu' := insert_subset hx hu
    have hni : i ∉ Y ∪ Z := by
      intro h
      rcases mem_union.mp h with h | h
      · exact disjoint_left.mp hd h (mem_insert_self _ _)
      · exact hi h
    have hstep := boundary_growth (h.mono (subset_insert _ _) hu') (h.add hu hx hni)
      (K := K) (fun a hrow => hn i hx a (hrow.trans (h.mono hu (Subset.refl _))))
    have hle := card_le_card (h.mono subset_union_left hu)
    have hle' := card_le_card (h.mono (subset_insert _ _) hu')
    rw [card_insert_of_notMem hi,Nat.succ_mul,union_insert]
    have heq : (F (insert i (Y ∪ Z))).card - (F Y).card =
        ((F (Y ∪ Z)).card - (F Y).card) +
          ((F (insert i (Y ∪ Z))).card - (F (Y ∪ Z)).card) := by omega
    rw [heq,Nat.mul_add]
    exact Nat.add_le_add ht (hle.trans hstep)


theorem Shifts.power (h : Shifts F X wt) (hk : 0 < K)
    (hn : ∀ i ∈ X, ∀ a, ¬row a (wt i) K ⊆ F X) (hx : D*K ≤ X.card) :
    2^D ≤ (F X).card := by
  induction D generalizing X with
  | zero =>
    exact card_pos.mpr (h.init.mono (h.mono (empty_subset _) (Subset.refl _)))
  | succ D ih =>
    rw [Nat.succ_mul] at hx
    obtain ⟨Z,hz,hsize⟩ := exists_subset_card_eq (show K ≤ X.card by omega)
    have hdiff := card_sdiff_add_card_eq_card hz
    have hsub : X \ Z ⊆ X := sdiff_subset
    have hl := ih (h.sub hsub) (fun i hi a hrow =>
      hn i (hsub hi) a (hrow.trans (h.mono hsub (Subset.refl _)))) (by omega)
    have hh := h.linear hn hsub hz sdiff_disjoint
    rw [hsize,sdiff_union_of_subset hz] at hh
    have hg := Nat.le_of_mul_le_mul_left hh hk
    have hp : 0 < (2:ℕ)^D := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem Shifts.ap (h : Shifts F X wt) (hk : 0 < K)
    (hx : (D+1)*K ≤ X.card) (hf : (F X).card ≤ 2^D) :
    ∃ i ∈ X, ∃ a, row a (wt i) K ⊆ F X := by
  by_contra! hn
  have hl := h.power hk hn hx
  have hp : 0 < (2:ℕ)^D := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at hl
  omega

end Erdos1183.Terminal
