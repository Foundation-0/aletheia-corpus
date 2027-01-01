import Erdos1183.PlaneMix

/-! Recombination of conditioned historical slabs with fresh bits
has precisely the product law used for site queries. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
variable (r : p.Kernel Ω) (x : Ω) (s : Finset G)

def slabs (Λ : G → Type*) [∀ g, Fintype (Λ g)] (s : Finset G) : Finset (Sigma Λ) :=
  univ.filter fun z => z.1 ∈ s

theorem choose_E (a : W → Bool) (F : Draws W Λ → ℝ) :
    (product (r.first x)).E (fun y =>
      (product (fun _ : Sigma Λ => toss W (valid (rate_nn J)))).E
        (fun v => F (pair a (fun z => if z.1 ∈ s then v z else y z)))) =
    (product (κ := fun _ : Sigma Λ => W → Bool) (fun z => r.hybridLaw x s (.inr z))).E
      (fun v => F (pair a v)) := by
  have he := pick_E (r.first x) (fun _ : Sigma Λ => toss W (valid (rate_nn J))) (slabs Λ s)
    (fun b => F (pair a b))
  have hp (b v : Stack W Λ) : Law.pick (slabs Λ s) b v =
      fun z => if z.1 ∈ s then v z else b z := by
    funext z
    simp only [Law.pick,slabs,mem_filter,mem_univ,true_and]
  simp only [hp] at he
  refine he.trans ?_
  have hq : (fun i : Sigma Λ => if i ∈ slabs Λ s then toss W (valid (rate_nn J)) else r.first x i) =
      (fun i : Sigma Λ => (r.hybridLaw x s (.inr i) : Law (W → Bool))) := by
    funext i
    by_cases hi : i.1 ∈ s
    · rw [ite_eq_left (show i ∈ slabs Λ s from mem_filter.mpr ⟨mem_univ _,hi⟩)]
      exact (ite_eq_left hi).symm
    rw [ite_eq_right (show i ∉ slabs Λ s from fun h => hi (mem_filter.mp h).2)]
    exact (ite_eq_right hi).symm
  exact congrArg (fun q : Sigma Λ → Law (W → Bool) => (product q).E (fun v => F (pair a v))) hq

theorem toss_E (y : Stack W Λ) (F : Draws W Λ → ℝ) :
    p.free.law.E (fun f => F (mix s y f)) =
      p.thinBank.law.E (fun a =>
        (product (fun _ : Sigma Λ => toss W (valid (rate_nn J)))).E
          (fun v => F (pair a (fun z => if z.1 ∈ s then v z else y z)))) := by
  let g := fun a (v : Stack W Λ) => F (pair a (fun z => if z.1 ∈ s then v z else y z))
  refine (Bank.join_E p.thinBank (Bank.collect (κ := fun _ : Sigma Λ => W) (freshBank J W))
    (fun a b => g a (Bank.split b))).trans ?_
  apply E_congr
  intro a
  exact Bank.collect_E (κ := fun _ : Sigma Λ => W) (freshBank J W) (g a)

theorem mix_E (F : Draws W Λ → ℝ) :
    (product (r.first x)).E (fun y => p.free.law.E (fun f => F (mix s y f))) =
      (product (r.hybridLaw x s)).E F := by
  rw [pair_E]
  refine ((product (r.first x)).E_congr (fun y => toss_E (p := p) s y F)).trans ?_
  rw [commute]
  exact p.thinBank.law.E_congr fun a => choose_E r x s a F

end
end Erdos1183.Near.Remote.Plane
