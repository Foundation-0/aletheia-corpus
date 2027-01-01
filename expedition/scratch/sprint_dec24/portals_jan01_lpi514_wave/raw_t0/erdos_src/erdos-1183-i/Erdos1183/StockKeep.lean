import Erdos1183.WorldTrim
import Erdos1183.Uniform

/-! It suffices to cover failures on the support of a finite law. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}

theorem keep {ι : Type*} [Fintype ι] {E : Set α} {f : ι → Set α} {p : ℝ}
    (hc : 0 ≤ c) (hs : c ≤ 1/2)
    (hv : ∀ x, 0 < μ.mass x → (∀ i, x ∉ f i) → x ∈ E)
    (ht : ∀ i, μ.P (f i) ≤ p) (ha : (∑ _ : ι, p) ≤ c) : Keeps μ E c := by
  have hh : μ.E (fun _ => 1) ≤ μ.E (fun x => ind E x + ∑ i, ind (f i) x) := by
    apply E_mono_support
    intro x hx
    by_cases hp : ∀ i, x ∉ f i
    · rw [ind_of_mem (hv x hx hp)]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => ind_nn _ _))
    push Not at hp
    obtain ⟨i,hi⟩ := hp
    rw [← ind_of_mem hi]
    exact le_add_of_nonneg_of_le (ind_nn _ _) (single_le_sum
      (f := fun j => ind (f j) x) (fun _ _ => ind_nn _ _) (mem_univ i))
  rw [E_const,E_add,μ.E_sum univ (fun i => ind (f i))] at hh
  refine ⟨hc,hs,sub_le_iff_le_add.mpr (hh.trans (add_le_add_right ?_ _))⟩
  exact (sum_le_sum (fun i _ => ht i)).trans ha
end Stock
end World
end
end Erdos1183
