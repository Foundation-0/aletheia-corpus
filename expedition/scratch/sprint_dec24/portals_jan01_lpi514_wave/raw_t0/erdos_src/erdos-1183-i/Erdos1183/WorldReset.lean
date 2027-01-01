import Erdos1183.WorldReserve
import Erdos1183.CleanIndependent

/-! Start a new cutoff at the current actual law. Every previous
decision is frozen. No older reference comparison is spent here. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
variable [Fintype α] {μ : Law α}

def nothing : Pins Unit Unit where
  home _ := 0
  field _ := .sign 0
  sign _ _ := ()
  trial _ _ _ := ()
  bits _ _ := ∅
  hit _ _ := Set.univ
  cost _ _ := 1

def reset (P : World) (S : Finset ℕ) (A B : ℕ) (R : α → Record) (μ : Law α) :
    Presentation P S A B A B B R α Unit Unit where
  source := ⟨μ,fun _ => uniform Unit,fun _ _ => fair _,fun x _ _ => x⟩
  pins := nothing
  frozen x := (R x).before A B
  valid := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro _ h h' <;> exact False.elim (h'.not_ge h)
  reserved := by
    intro ξ
    refine ⟨fun _ _ => zero_lt_one,?_,fun _ h h' => False.elim (h'.not_ge h),
      fun _ h h' => False.elim (h'.not_ge h)⟩
    intro I _ f _ _
    refine (P_le _ _).trans (one_le_prod₀ ?_)
    intro x _
    norm_num [nothing]
  decoded := by
    intro ξ y
    refine ⟨fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
    all_goals intros; omega

theorem source_E (s : Source α Ξ Y ι) (f : α → ℝ) :
    s.law.E f = s.outside.E (fun ξ => (s.old ξ).E fun y =>
      (s.bank ξ y).law.E (fun v => f (s.decode ξ y v))) := by
  rw [Source.law,transport_E,E_step,E_step]

theorem reset_law : (P.reset S A B R μ).source.law = μ := by
  apply law_eq
  intro f
  rw [source_E]
  simp only [reset,E_const]

theorem reset_against : P.Against S A B R μ (P.reset S A B R μ).source.law 0 := by
  rw [reset_law]
  exact against_id P S A B R μ

end World
end
end Erdos1183
