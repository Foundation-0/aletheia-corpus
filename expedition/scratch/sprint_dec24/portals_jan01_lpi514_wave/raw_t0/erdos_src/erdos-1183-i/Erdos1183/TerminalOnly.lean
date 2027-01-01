import Erdos1183.TerminalPruneSamples

/-! Direct prices for deterministic finite lists of physical
requests having many distinct letters at one height. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {α γ Ω : Type*} [Fintype Ω] {μ : Law Ω} {B E : Set Ω}
variable {W : ℤ → γ} {A T : Finset ℕ} {X : Ω → Finset ℕ}
variable {w : ℕ} {b : ℝ}

def Only (μ : Law Ω) (B : Set Ω) (X : Ω → Finset ℕ) (W : ℤ → γ)
    (A : Finset ℕ) (w : ℕ) (b : ℝ) :=
  ∀ Y ⊆ A, Y.card = w → Set.InjOn (fun x : ℕ => W x) ↑Y →
    μ.P {ω | ω ∈ B ∧ Y ⊆ X ω} ≤ b

theorem Only.price (h : Only μ B X W A w b)
    (ht : T ⊆ A) (hw : w ≤ keyCount W T) :
    μ.P {ω | ω ∈ B ∧ T ⊆ X ω} ≤ b := by
  obtain ⟨R,hr,hi,he⟩ := representatives W T
  have hc : w ≤ R.card := by
    rw [← card_image_of_injOn hi,he]
    exact hw
  obtain ⟨Y,hy,hy'⟩ := exists_subset_card_eq hc
  refine (μ.P_mono ?_).trans (h _ (hy.trans (hr.trans ht)) hy' (hi.mono (coe_subset.mpr hy)))
  exact fun _ hx => ⟨hx.1,hy.trans (hr.trans hx.2)⟩

theorem Only.cover (h : Only μ B X W A w b) (hb : 0 ≤ b)
    (V : Finset α) (F : α → Finset ℕ)
    (hx : ∀ ω ∈ E, ω ∈ B ∧ ∃ j ∈ V, F j ⊆ A ∧ w ≤ keyCount W (F j) ∧ F j ⊆ X ω) :
    μ.P E ≤ (V.card:ℝ)*b := by
  let R := V.filter fun j => F j ⊆ A ∧ w ≤ keyCount W (F j)
  let hit j := {ω | ω ∈ B ∧ F j ⊆ X ω}
  refine (μ.union_bound R hit ?_).trans ?_
  · intro ω hω
    obtain ⟨hB,j,hj,ha,hw,ht⟩ := hx ω hω
    exact ⟨j,mem_filter.mpr ⟨hj,ha,hw⟩,hB,ht⟩
  have hh (j : α) (hj : j ∈ R) : μ.P (hit j) ≤ b :=
    h.price (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hb

end
end Erdos1183.Terminal.Run
