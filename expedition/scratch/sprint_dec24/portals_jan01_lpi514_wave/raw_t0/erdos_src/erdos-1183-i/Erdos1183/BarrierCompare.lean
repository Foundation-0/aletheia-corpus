import Erdos1183.BarrierSample
import Erdos1183.WorldScanned

/-! Pay the comparison on the queried support only. The exterior
and the retained supermask histories enter with total mass one. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}

theorem Zone.model (h : Zone P S H A B D U i g)
    (m : P.Model S A B D U U R μ c) (w : Bool) (d : ℝ) :
    μ.P {x | fails P H i g U w d (R x)} ≤ Real.exp (c*H.card - d/2) := by
  let E := {x | fails P H i g U w d (R x)}
  have hr : Sees (fun a => Record.view H (R a)) (ind E) := by
    intro x y he
    have hh : x ∈ E ↔ y ∈ E := ⟨visible he,visible he.symm⟩
    by_cases hx : x ∈ E
    · rw [ind_of_mem hx,ind_of_mem (hh.mp hx)]
    rw [ind_of_notMem hx,ind_of_notMem (mt hh.mpr hx)]
  have hh := m.against.sites h.site _ hr (ind_nn _)
  rw [cut_univ] at hh
  refine hh.trans ?_
  rw [sub_eq_add_neg,Real.exp_add,source_E]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_trans _ (m.display.source.outside.E_const (Real.exp (-(d/2)))).le
  apply E_mono
  intro ξ
  apply le_trans _ ((m.display.source.old ξ).E_const (Real.exp (-(d/2)))).le
  apply E_mono
  intro y
  exact h.sample (m.display.decoded ξ y) m.display.valid w d
end Barrier
end World
end
end Erdos1183
