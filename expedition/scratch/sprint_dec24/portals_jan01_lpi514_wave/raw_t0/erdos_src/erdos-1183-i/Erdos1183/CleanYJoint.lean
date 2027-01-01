import Erdos1183.CleanYAccuracy

/-!
A prescribed set of distinct positive queries in one first-conditioned
Y slab. This cost depends on the selected entries only.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth
open scoped Classical
noncomputable section

variable {K : Type*} [Fintype K] [DecidableEq K] {μ : Law (K → Bool)}
    {d δ : ℝ} {hd : 0 ≤ d}

def allYes (U : Finset K) := {x : K → Bool | ∀ k ∈ U, x k = true}

omit [DecidableEq K] [Fintype K] in
theorem allYes_read (U : Finset K) : Reads U (ind (allYes U)) := by
  apply readInd
  intro x y he
  unfold allYes
  simp only [Set.mem_ofPred_eq]
  apply propext
  exact forall_congr' (fun k => forall_congr' (fun h => by rw [he _ h]))

theorem allYes_price (U : Finset K) :
    (toss K (valid hd)).P (allYes U) = (nominal d)^U.card := by
  have he : ind (allYes U) = fun y => ∏ k ∈ U, ind (ask k true) y :=
    (funext (ind_all U (fun k => ask k true))).symm
  rw [P,he]
  refine (factors (fun _ : K => coin (nominal d) (valid hd))
    (fun k _ => ask_read k true) (singleton_separate U)).trans ?_
  exact (prod_congr rfl (fun k _ => (toss_ask (valid hd) k true :
    (toss K (valid hd)).E (ind (ask k true)) = nominal d))).trans (prod_const _)

theorem Controls.yes_price (h : Controls μ hd δ) (U : Finset K) :
    μ.P (allYes U) ≤ (Real.exp δ * nominal d)^U.card := by
  have he := h U _ (allYes_read U) (ind_nn _)
  rw [show (toss K (valid hd)).E (ind (allYes U)) = (nominal d)^U.card from allYes_price (hd := hd) U] at he
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (U.card:ℝ)]
  exact he

end
end Erdos1183.Near.Remote
