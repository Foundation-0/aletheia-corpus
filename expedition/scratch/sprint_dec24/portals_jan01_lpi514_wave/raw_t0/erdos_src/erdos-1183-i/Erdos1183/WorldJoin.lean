import Erdos1183.WorldReset
import Erdos1183.CleanFlatten

/-! Adjoin arbitrary independent coins to a displayed source.
The decoding may turn the new bank into an entire ordinary table. -/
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
variable {γ δ : Type*}

def augment (s : Source α Ξ Y ι) (p : Bank γ) (g : (γ → Bool) → δ) :
    Source (α × δ) Ξ Y (ι ⊕ γ) where
  outside := s.outside
  old := s.old
  bank ξ y := (s.bank ξ y).join p
  decode ξ y v := (s.decode ξ y (Bank.left v),g (Bank.right v))

theorem augment_law [Fintype γ] [DecidableEq γ] [Fintype α] [Fintype δ]
    (s : Source α Ξ Y ι) (p : Bank γ) (g : (γ → Bool) → δ) (ν : Law δ)
    (hν : ∀ f, p.law.E (fun v => f (g v)) = ν.E f) :
    (augment s p g).law = s.law.step (fun _ => ν) := by
  apply law_eq
  intro f
  rw [source_E,E_step,source_E]
  apply s.outside.E_congr
  intro ξ
  apply (s.old ξ).E_congr
  intro y
  refine (Bank.join_E (s.bank ξ y) p (fun b z => f (s.decode ξ y b,g z))).trans ?_
  exact (s.bank ξ y).law.E_congr fun b => hν (fun d => f (s.decode ξ y b,d))

def injL (γ : Type*) : ι ↪ ι ⊕ γ := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

omit [DecidableEq ι] [Fintype ι] in
theorem pass_map (e : ι ↪ γ) (b : Finset ι) (f : γ → Bool) :
    f ∈ passes (b.map e) ↔ (f ∘ e) ∈ passes b := by
  simp [passes]

omit [DecidableEq ι] [Fintype ι] in
theorem pass_L (b : Finset ι) (f : ι ⊕ γ → Bool) :
    f ∈ passes (b.map (injL γ)) ↔ Bank.left f ∈ passes b :=
  pass_map _ _ _

omit [DecidableEq ι] [Fintype ι] in
theorem price_L (b : Finset ι) (p : Bank ι) (q : Bank γ) :
    (∏ k ∈ b.map (injL γ), ((p.join q) k).1) = ∏ k ∈ b, (p k).1 := by
  rw [prod_map]
  rfl

end World
end
end Erdos1183
