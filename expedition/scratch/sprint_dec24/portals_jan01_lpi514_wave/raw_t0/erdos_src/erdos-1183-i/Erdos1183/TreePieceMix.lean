import Erdos1183.TreePiecePrice

/-! Homogeneous disjoint tails suffice, even when failures of
the three types have arbitrary correlations. -/

namespace Erdos1183.Tree.Pieces
open Finset
open scoped Classical BigOperators
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
    {k r n c R : ℕ} {bad : ι → Finset ℕ → Prop} {S : Finset ℕ}
    {X : Ω → Finset ℕ} {μ : Law Ω}

theorem packed_color (h : Packed (fun Y => ∃ i, bad i Y) S k) (hr : 0 < r)
    (hk : Fintype.card ι*(r-1) < k) : ∃ i, Packed (bad i) S r := by
  obtain ⟨f,hf,hd⟩ := h
  choose t ht using fun j => (hf j).2
  let V := fun i => (univ : Finset (Fin k)).filter fun j => t j = i
  have he : ∃ i, r ≤ (V i).card := by
    by_contra! he
    have hs : (univ : Finset (Fin k)) ⊆ (univ : Finset ι).biUnion V :=
      fun j hj => mem_biUnion.mpr ⟨t j,mem_univ _,mem_filter.mpr ⟨hj,rfl⟩⟩
    have hh := (card_le_card hs).trans
      (Tree.union_cost _ _ (fun i _ => (show (V i).card ≤ r-1 by have := he i;omega)))
    rw [card_univ,Fintype.card_fin,card_univ] at hh
    omega
  obtain ⟨i,hi⟩ := he
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hi
  let e := (Fintype.equivFinOfCardEq (α := ↥U) (by simpa using hU : Fintype.card ↥U = r)).symm
  refine ⟨i,fun j => f (e j).val,fun j => ⟨(hf _).1,?_⟩,?_⟩
  · have hh := (mem_filter.mp (hu (e j).property)).2
    rw [← hh]
    exact ht (e j).val
  exact fun j l hne => hd _ _ (fun hh => hne (e.injective (Subtype.ext hh)))

def quoteRate (D : ℕ) := 3*(rate D+8)

theorem combine (hc : Fintype.card ι = 3) (hn : 2 ≤ n) (hk : 0 < k)
    (hh : ∀ i j, 0 < j → j ≤ k →
      μ.P {ω | Packed (bad i) (X ω) j} * n^(quoteRate c*j) ≤ 1) :
    μ.P {ω | Packed (fun Y => ∃ i, bad i Y) (X ω) k} * n^(rate c*k+5) ≤ 1 := by
  let r := (k+2)/3
  have hr : 0 < r := by unfold r;omega
  have h₀ : Fintype.card ι*(r-1) < k := by rw [hc];unfold r;omega
  let E := fun i => {ω | Packed (bad i) (X ω) r}
  let A := {ω | Packed (fun Y => ∃ i, bad i Y) (X ω) k}
  have h₁ : μ.P A ≤ ∑ i, μ.P (E i) := by
    apply Law.union_bound
    intro ω h
    obtain ⟨i,hi⟩ := packed_color h hr h₀
    exact ⟨i,mem_univ _,hi⟩
  have h₂ : rate c*k+5+2 ≤ quoteRate c*r := by
    have hv := Nat.mul_le_mul_left (rate c) (show k ≤ 3*r by unfold r;omega)
    unfold quoteRate
    nlinarith only [hv,hr]
  have h₃ : 0 < (n:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_right _ h₃
  rw [mul_assoc,← pow_add,one_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine (mul_le_mul h₁ (pow_le_pow_right₀ hn' h₂) (by positivity)
    (sum_nonneg fun _ _ => μ.P_nn _)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ 1 (fun i _ => hh i _ hr (by unfold r;omega))).trans ?_
  rw [card_univ,hc,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 3 ≤ n^2 from le_trans (by decide : 3 ≤ (2:ℕ)^2)
    (Nat.pow_le_pow_left hn 2))

end
end Erdos1183.Tree.Pieces



