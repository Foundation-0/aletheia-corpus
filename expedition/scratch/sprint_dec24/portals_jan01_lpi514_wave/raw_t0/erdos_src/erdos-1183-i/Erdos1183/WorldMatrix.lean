import Erdos1183.FactorLaw
import Erdos1183.WorldJoin

/-! A product of reference presentations is a single external
draw, a single old draw and a single labelled bank. -/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

namespace Source
variable {K : Type} [Fintype K] [DecidableEq K] {α Ξ Y ι : K → Type}
  [∀ k, Fintype (α k)] [∀ k, Fintype (Ξ k)] [∀ k, Fintype (Y k)]
  [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (a : ∀ k, Source (α k) (Ξ k) (Y k) (ι k))

def matrix : Source (∀ k, α k) (∀ k, Ξ k) (∀ k, Y k) (Sigma ι) where
  outside := product fun k => (a k).outside
  old x := product fun k => (a k).old (x k)
  bank x y := Bank.collect fun k => (a k).bank (x k) (y k)
  decode x y f k := (a k).decode (x k) (y k) (Bank.split f k)

theorem product_test (g : ∀ k, α k → ℝ) :
    (matrix a).law.E (fun z => ∏ k, g k (z k)) = ∏ k, (a k).law.E (g k) := by
  let F := fun k (x : Ξ k) (y : Y k) (f : ι k → Bool) => g k ((a k).decode x y f)
  let G := fun k (x : Ξ k) (y : Y k) => ((a k).bank x y).law.E (F k x y)
  let H := fun k (x : Ξ k) => ((a k).old x).E (G k x)
  have he (x : ∀ k, Ξ k) (y : ∀ k, Y k) :
      ((matrix a).bank x y).law.E (fun f => ∏ k, g k ((matrix a).decode x y f k)) =
        ∏ k, G k (x k) (y k) := by
    let b := fun k => (a k).bank (x k) (y k)
    exact (Bank.collect_E b (fun f => ∏ k, F k (x k) (y k) (f k))).trans
      (E_prod (fun k => (b k).law) univ (fun k => F k (x k) (y k)))
  rw [World.source_E]
  simp only [he]
  refine ((matrix a).outside.E_congr (g := fun x => ∏ k, H k (x k))
    (fun x => E_prod (fun k => (a k).old (x k)) univ (fun k => G k (x k)))).trans ?_
  exact (E_prod (fun k => (a k).outside) univ H).trans
    (prod_congr rfl fun k _ => (World.source_E (a k) (g k)).symm)

theorem matrix_law : (matrix a).law = product (fun k => (a k).law) :=
  split_tests fun g => (product_test a g).trans (E_prod (fun k => (a k).law) univ g).symm

end Source
end
end Erdos1183.Near.Schedule
