import Erdos1183.TreeCoupling
import Erdos1183.TerminalHull

/-! A rank interval carrying nearly all ideals locks the statuses of all
items heavier than the interval. The exceptional fraction is measured
by counting ideals themselves, including distinct ideals of equal rank. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

noncomputable def absent (x : α) := box ∅ (univ.erase x)
noncomputable def present (x : α) := box {x} univ

variable {x : α} {X : Finset α}

@[simp] theorem mem_absent : X ∈ absent x ↔ IsIdeal X ∧ x ∉ X := by
  simp [absent, subset_erase]

omit [DecidableEq α] in
@[simp] theorem mem_present : X ∈ present x ↔ IsIdeal X ∧ x ∈ X := by
  simp [present]

theorem cross_products (wt : α → ℕ) (D : ℕ) (good : Finset (Finset α))
    (hwidth : ∀ I ∈ good, ∀ J ∈ good, weight wt I ≤ weight wt J + D)
    (hx : D < wt x) :
    ((absent x) ∩ good).card * ((present x) ∩ good).card ≤
    ((absent x) \ good).card * ((present x) \ good).card := by
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn (couple (univ.erase x) {x}) ?_
    (couple_injective _ _).injOn
  rintro ⟨I, J⟩ hp
  obtain ⟨hI, hJ⟩ := mem_product.mp hp
  obtain ⟨hi, ig⟩ := mem_inter.mp hI
  obtain ⟨hj, jg⟩ := mem_inter.mp hJ
  have hc : (∅ : Finset α) ⊆ {x} := empty_subset _
  have hu : (univ.erase x) ⊆ (univ : Finset α) := subset_univ _
  obtain ⟨i', j', il, jl⟩ := couple_spec hc hu hi hj
  apply mem_product.mpr
  constructor
  · refine mem_sdiff.mpr ⟨i', ?_⟩
    intro h
    have h₁ := weight_gain wt il (mem_absent.mp i').2 (mem_present.mp hj).2
    have h₂ := hwidth _ jg _ h
    simp only at h₁ h₂
    omega
  · refine mem_sdiff.mpr ⟨j', ?_⟩
    intro h
    have h₁ := weight_gain wt jl (mem_absent.mp hi).2 (mem_present.mp j').2
    have h₂ := hwidth _ h _ ig
    simp only at h₁ h₂
    omega

/-- One of the two statuses is as rare as the exceptional set. -/
theorem one_status_rare (wt : α → ℕ) (D : ℕ) (good : Finset (Finset α))
    (hwidth : ∀ I ∈ good, ∀ J ∈ good, weight wt I ≤ weight wt J + D)
    (hx : D < wt x) :
    (absent x).card ≤ (ideals α \ good).card ∨
    (present x).card ≤ (ideals α \ good).card := by
  have hd : Disjoint (absent x \ good) (present x \ good) := by
    apply disjoint_left.mpr
    intro I ha hp
    exact (mem_absent.mp (mem_sdiff.mp ha).1).2 (mem_present.mp (mem_sdiff.mp hp).1).2
  have hs : (absent x \ good) ∪ (present x \ good) ⊆ ideals α \ good := by
    intro I h
    rcases mem_union.mp h with h | h
    · exact mem_sdiff.mpr ⟨mem_ideals.mpr (mem_absent.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
    · exact mem_sdiff.mpr ⟨mem_ideals.mpr (mem_present.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
  have hb := card_le_card hs
  rw [card_union_of_disjoint hd] at hb
  have ha := card_sdiff_add_card_inter (absent x) good
  have hp := card_sdiff_add_card_inter (present x) good
  by_contra! h
  have ham : (present x \ good).card < (absent x ∩ good).card := by omega
  have hpm : (absent x \ good).card < (present x ∩ good).card := by omega
  have hlt := Nat.mul_lt_mul_of_lt_of_lt ham hpm
  rw [Nat.mul_comm (present x \ good).card] at hlt
  exact (Nat.not_lt_of_ge (cross_products wt D good hwidth hx)) hlt

/-- Simultaneously retain one status of each item of weight greater than D.
No penalty is paid for the number of distinct attainable weights. -/
theorem concentrated_box (wt : α → ℕ) (D : ℕ) (good : Finset (Finset α))
    (hwidth : ∀ I ∈ good, ∀ J ∈ good, weight wt I ≤ weight wt J + D) :
    ∃ C U : Finset α, IsIdeal C ∧ IsIdeal U ∧
      (∀ x ∈ U \ C, wt x ≤ D) ∧ weight wt (U \ C) ≤ Fintype.card α * D ∧
      (∀ I ∈ box C U, ∀ J : Finset α, IsIdeal J →
        (∀ x, D < wt x → (x ∈ I ↔ x ∈ J)) → J ∈ box C U) ∧
      (ideals α \ box C U).card ≤ Fintype.card α * (ideals α \ good).card := by
  let n := (ideals α \ good).card
  let err : α → Finset (Finset α) := fun x =>
    if D < wt x then (if (absent x).card ≤ n then absent x else present x) else ∅
  have hcnt (x : α) : (err x).card ≤ n := by
    by_cases hx : D < wt x
    · simp only [err, ite_eq_left hx]
      by_cases htest : (absent x).card ≤ n
      · simpa only [ite_eq_left htest] using htest
      · rw [ite_eq_right htest]
        exact (one_status_rare wt D good hwidth hx).resolve_left htest
    · simp [err,hx]
  let exceptions := univ.biUnion err
  have hex : exceptions.card ≤ Fintype.card α * n := by
    calc
      exceptions.card ≤ ∑ x : α, (err x).card := card_biUnion_le
      _ ≤ ∑ _x : α, n := sum_le_sum fun x _ => hcnt x
      _ = _ := by rw [sum_const,card_univ,Nat.nsmul_eq_mul]
  let F : Finset α → Prop := fun I => IsIdeal I ∧ I ∉ exceptions
  have hF (I : Finset α) (hi : F I) : IsIdeal I := hi.1
  have hsmall : ∀ x ∈ hull F \ core F, wt x ≤ D := by
    intro x hx
    obtain ⟨hu,hc⟩ := mem_sdiff.mp hx
    obtain ⟨J, hJ, hxJ⟩ := mem_hull.mp hu
    by_contra! hlarge
    by_cases htest : (absent x).card ≤ n
    · apply hc
      refine mem_core.mpr fun I hI => ?_
      by_contra hxI
      apply hI.2
      refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
      rw [show err x = absent x by simp only [err, ite_eq_left hlarge, ite_eq_left htest]]
      exact mem_absent.mpr ⟨hI.1, hxI⟩
    · apply hJ.2
      refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
      rw [show err x = present x by simp only [err, ite_eq_left hlarge, ite_eq_right htest]]
      exact mem_present.mpr ⟨hJ.1, hxJ⟩
  refine ⟨core F,hull F,core_ideal hF,hull_ideal hF,hsmall,?_,?_,?_⟩
  · calc
      weight wt (hull F \ core F) ≤ ∑ _x ∈ hull F \ core F, D := sum_le_sum hsmall
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right D (card_le_univ _)
  · intro I hI J hJ hs
    have hh : F J := by
      refine ⟨hJ, ?_⟩
      intro hm
      obtain ⟨x,_,he⟩ := mem_biUnion.mp hm
      by_cases hlarge : D < wt x
      · simp only [err,ite_eq_left hlarge] at he
        by_cases htest : (absent x).card ≤ n
        · rw [ite_eq_left htest] at he
          apply (mem_absent.mp he).2
          apply (hs x hlarge).mp
          apply (mem_box.mp hI).2.1
          refine mem_core.mpr fun V hV => ?_
          by_contra hxV
          apply hV.2
          refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
          simp only [err,ite_eq_left hlarge,ite_eq_left htest]
          exact mem_absent.mpr ⟨hV.1,hxV⟩
        · rw [ite_eq_right htest] at he
          have hxI := (hs x hlarge).mpr (mem_present.mp he).2
          obtain ⟨V,hV,hxV⟩ := mem_hull.mp ((mem_box.mp hI).2.2 hxI)
          apply hV.2
          refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
          simp only [err,ite_eq_left hlarge,ite_eq_right htest]
          exact mem_present.mpr ⟨hV.1,hxV⟩
      · simp [err,hlarge] at he
    exact mem_box.mpr ⟨hJ, core_subset hh, subset_hull hh⟩
  · refine le_trans (card_le_card ?_) hex
    intro I h
    obtain ⟨hi,hb⟩ := mem_sdiff.mp h
    by_contra hn
    have hf : F I := ⟨mem_ideals.mp hi, hn⟩
    exact hb (mem_box.mpr ⟨hf.1, core_subset hf, subset_hull hf⟩)

end Erdos1183.Terminal
