import Erdos1183.TreeClockProof

/-! Clean pieces of a linear extension.
Count ideals by independent restrictions to consecutive pieces.
All ranks of the next piece occur above the previous endpoint.
Two separating elements cost at most a factor of four. -/

namespace Erdos1183.Tree.Pieces
open Finset
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {A X Y I : Finset α} {S : Finset ℕ} {wt : α → ℕ} {a c n : ℕ}

def ranks (wt : α → ℕ) (a : ℕ) (A : Finset α) :=
  (traces A).image fun I => a+weight wt I

theorem initial (h : X ∈ traces A) (hi : I ∈ traces X) : I ∈ traces A := by
  obtain ⟨hx,hh⟩ := mem_traces.mp h
  obtain ⟨hs,hd⟩ := mem_traces.mp hi
  exact mem_traces.mpr ⟨hs.trans hx, fun _ _ ha hb he => hd (hh ha (hs hb) he) hb he⟩

theorem suffix (h : X ∈ traces A) (hi : I ∈ traces (A \ X)) : X ∪ I ∈ traces A := by
  obtain ⟨hx,hh⟩ := mem_traces.mp h
  obtain ⟨hs,hd⟩ := mem_traces.mp hi
  refine mem_traces.mpr ⟨union_subset hx (hs.trans sdiff_subset),?_⟩
  intro x y ha hb he
  rcases mem_union.mp hb with hy|hy
  · exact mem_union_left _ (hh ha hy he)
  by_cases h : x ∈ X
  · exact mem_union_left _ h
  exact mem_union_right _ (hd (mem_sdiff.mpr ⟨ha,h⟩) hy he)

theorem before (h : X ∈ traces A) : ranks wt a X ⊆ ranks wt a A := by
  intro z hz
  obtain ⟨I,hI,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨I,initial h hI,rfl⟩

theorem after (h : X ∈ traces A) :
    ranks wt (a+weight wt X) (A \ X) ⊆ ranks wt a A := by
  intro z hz
  obtain ⟨I,hI,rfl⟩ := mem_image.mp hz
  have hd : Disjoint X I := disjoint_left.mpr fun _ hx hi =>
    (mem_sdiff.mp ((mem_traces.mp hI).1 hi)).2 hx
  exact mem_image.mpr ⟨X ∪ I,suffix h hI,by rw [weight,sum_union hd,← Nat.add_assoc];rfl⟩

theorem apart (h : a+weight wt X < c) : Disjoint (ranks wt a X) (ranks wt c Y) := by
  refine disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨I,hI,rfl⟩ := mem_image.mp hx
  obtain ⟨J,hJ,he⟩ := mem_image.mp hy
  have hi : weight wt I ≤ weight wt X :=
    sum_le_sum_of_subset (mem_traces.mp hI).1
  omega

theorem independent (A X : Finset α) :
    (traces (X ∪ A)).card ≤ (traces X).card * (traces A).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun I => (I ∩ X,I ∩ A))
    (fun _ hi => mem_product.mpr ⟨trace_restrict subset_union_left hi,
      trace_restrict subset_union_right hi⟩) ?_
  intro I hi J hj he
  have hh : I ∩ X ∪ I ∩ A = J ∩ X ∪ J ∩ A :=
    congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) he
  rwa [trace_pair_split hi,trace_pair_split hj] at hh

theorem divide (h : X ⊆ A) :
    (traces A).card ≤ (traces X).card * (traces (A \ X)).card := by
  simpa only [union_sdiff_of_subset h] using independent (A \ X) X

theorem one (A : Finset α) (z : α) :
    (traces A).card ≤ 2 * (traces (A.erase z)).card := by
  have hh : A ⊆ {z} ∪ A.erase z := by
    intro x hx
    by_cases h : x = z
    · exact mem_union_left _ (mem_singleton.mpr h)
    exact mem_union_right _ (mem_erase.mpr ⟨h,hx⟩)
  apply (trace_card_mono hh).trans
  apply (independent _ _).trans
  apply Nat.mul_le_mul_right
  have ht : traces ({z} : Finset α) ⊆ ({z} : Finset α).powerset :=
    fun _ hx => mem_powerset.mpr (mem_traces.mp hx).1
  exact (card_le_card ht).trans (by simp)

theorem peel (h : A.Nonempty) : ∃ z ∈ A, A.erase z ∈ traces A := by
  obtain ⟨z,hz⟩ := exists_maximal h
  refine ⟨z,hz.1,mem_traces.mpr ⟨erase_subset _ _,?_⟩⟩
  intro x y hx hy he
  refine mem_erase.mpr ⟨?_,hx⟩
  intro h
  subst x
  exact (mem_erase.mp hy).1 (le_antisymm (hz.2 (mem_erase.mp hy).2 he) he)

theorem advance (h : A.Nonempty) : ∃ z ∈ A, ({z} : Finset α) ∈ traces A := by
  obtain ⟨z,hz⟩ := exists_minimal h
  refine ⟨z,hz.1,mem_traces.mpr ⟨singleton_subset_iff.mpr hz.1,?_⟩⟩
  intro x y hx hy he
  obtain rfl := mem_singleton.mp hy
  exact mem_singleton.mpr (le_antisymm he (hz.2 hx he))

end
end Erdos1183.Tree.Pieces


