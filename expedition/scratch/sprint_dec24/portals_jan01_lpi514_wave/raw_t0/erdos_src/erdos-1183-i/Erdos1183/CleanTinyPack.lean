import Erdos1183.CleanTinyEarn

/-!
Combine different accelerated steps, including different cutoff
epochs, in one probability comparison on the disjoint physical union.
-/
namespace Erdos1183.World.Lid.Tiny
open Finset Growth Growth.Time Terminal Law
open scoped Classical
noncomputable section

variable {P : World} {n g k A D U V : ℕ} {S : Finset ℕ} {r : Record}
    {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω} {c : ℝ}
    {a d j s : Fin k → ℕ}

theorem tag {F : Fin k → Finset ℕ} (j : Fin k → ℕ)
    (h : ∀ i l, i ≠ l → Disjoint (F i) (F l)) :
    ∃ level : ℕ → ℕ, ∀ i, ∀ x ∈ F i, level x = j i := by
  have he (x : ℕ) : ∃ u : ℕ, ∀ i, x ∈ F i → u = j i := by
    by_cases hh : ∃ i, x ∈ F i
    · obtain ⟨i,hi⟩ := hh
      refine ⟨j i,fun l hl => congrArg j ?_⟩
      exact of_not_not fun hn => disjoint_left.mp (h i l hn) hi hl
    exact ⟨0,fun i hi => False.elim (hh ⟨i,hi⟩)⟩
  choose level hl using he
  exact ⟨level,fun i x => hl x i⟩

theorem pack (m : P.Model S A (P.B+1) D U V R μ c) (hc : c ≤ 3)
    (hp : ∀ i, Plan P n g (d i) (s i) (j i)) (hd : ∀ i, 0 < d i)
    (hs : ∀ i, row (a i) (d i) g ⊆ S)
    (hw : ∀ i, ∀ x ∈ row (a i) (d i) g, ∀ l, ∀ y ∈ row (a l) (d l) g,
      |(x:ℤ)-y| < (P.book.D (lg (lg n)+1):ℤ))
    (h : ∀ i l, i ≠ l → Disjoint (row (a i) (d i) g) (row (a l) (d l) g))
    {E : Set Ω} (he : ∀ z, 0 < μ.mass z → z ∈ E → ∀ i, ∀ v,
      row v (s i*d i) (2*pad (j i)) ⊆ row (a i) (d i) g →
      ∃ x ∈ row v (s i*d i) (2*pad (j i)), struck P V (j i) (R z) x) :
    μ.P E * 2^(k*g*target n) ≤ 1 := by
  let F := fun i => row (a i) (d i) g
  have ht : Set.PairwiseDisjoint (↑(univ : Finset (Fin k))) F := fun i _ l _ => h i l
  let H := univ.biUnion F
  have hs' : H ⊆ S := biUnion_subset.mpr (fun i _ => hs i)
  obtain ⟨level,hl⟩ := tag (F := F) j h
  refine tail (t := lg (lg n)+1) m hs' (start ∘ level) (fee ∘ level) ?_ ?_ hc ?_ ?_
  · intro x hx u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    rw [Function.comp_apply,hl _ _ hi] at hu
    exact (hp i).exposed hu
  · intro x hx y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hy
    exact hw i x hi l y hl
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    simp only [Function.comp_apply,hl _ _ hi]
    exact cheap (P.large.trans (hp i).active.le)
  intro z hz hv
  have hc : H.card = k*(g+1) := by
    rw [card_biUnion ht]
    have he : ∀ i, (F i).card = g+1 := fun _ => row_card (hd _)
    simp only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [hc,sum_biUnion ht]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ =>
    (hp i).credit (hd i) (hl i) (he z hz hv i)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

end
end Erdos1183.World.Lid.Tiny
