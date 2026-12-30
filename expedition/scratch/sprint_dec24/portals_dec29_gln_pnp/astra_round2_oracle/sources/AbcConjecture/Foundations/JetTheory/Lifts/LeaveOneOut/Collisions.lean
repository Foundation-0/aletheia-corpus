module

public import AbcConjecture.Foundations.JetTheory.Lifts.CurveLattice

@[expose] public section

open scoped BigOperators
namespace AbcFoundations.JetTheory.LeaveOne
open Finset

variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]

theorem expect_update (f : (α → ι) → ℝ) (v : α) :
    (𝔼 σ, 𝔼 i, f (Function.update σ v i)) = 𝔼 σ, f σ := by
  let e : (α → ι) × ι ≃ (α → ι) × ι := Function.Involutive.toPerm
    (fun p => (Function.update p.1 v p.2, p.1 v)) fun p => by simp
  have swap := Fintype.expect_equiv e (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1) fun p => rfl
  rw [← univ_product_univ, expect_product, expect_product] at swap
  simpa using swap

theorem expect_eval (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  rw [← expect_update (fun σ => g (σ v)) v]
  simp

variable {K : Type} {ν : ι → K} {π : ℝ}

open Classical in
theorem expect_indicator_eq_le_of_spread (hν : Spread ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ pos]
  exact hν c

theorem spread_nonneg (hν : Spread ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by positivity).trans (expect_indicator_eq_le_of_spread hν (ν (Classical.arbitrary ι)))

open Classical in
theorem expect_pair (hν : Spread ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← expect_update _ v]
  refine expect_le univ_nonempty fun σ _ => ?_
  simpa [Function.update_of_ne h] using expect_indicator_eq_le_of_spread hν (ν (σ w))

open Classical in
theorem expect_collide (hν : Spread ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have point : ∀ σ : Fin k → ι, (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      (∑ p ∈ (univ : Finset (Fin k)).offDiag, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) / 2 := fun σ => by
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun _ _ => by positivity) zero_le_two
    · obtain ⟨v, w, hvw, ne⟩ := Function.not_injective_iff.1 h
      have sub : ({(v, w), (w, v)} : Finset (Fin k × Fin k)) ⊆ univ.offDiag := by
        simp [insert_subset_iff, ne, ne.symm]
      have := sum_le_sum_of_subset_of_nonneg (f := fun p => if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) sub
        fun _ _ _ => by positivity
      rw [sum_pair (by simp [ne]), ite_eq_left (by exact hvw), ite_eq_left (by exact hvw.symm)] at this
      linarith
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [← expect_div, expect_sum_comm]
  have pairs := sum_le_card_nsmul (univ : Finset (Fin k)).offDiag
    (fun p => 𝔼 σ : Fin k → ι, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) π
    fun p hp => expect_pair hν (mem_offDiag.1 hp).2.2.symm
  have card : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ k ^ 2 := by
    rw [offDiag_card, card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  rw [nsmul_eq_mul] at pairs
  have := mul_le_mul_of_nonneg_right card (spread_nonneg hν)
  linarith

end AbcFoundations.JetTheory.LeaveOne
