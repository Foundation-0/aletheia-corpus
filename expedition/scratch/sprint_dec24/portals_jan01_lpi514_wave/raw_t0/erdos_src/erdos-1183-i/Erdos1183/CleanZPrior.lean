import Erdos1183.CleanZWeight
import Erdos1183.CleanSheetBudget

/-!
A supermask prior reads only the initial words and targets. For any
given anchor it can depend on the entire list. Lists missing this
anchor have zero price, so no prior is needed for them.
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Law Schedule
open scoped Classical
noncomputable section

variable {Ω W M ι τ A β Ξ Y : Type*} {κ : ι → Type*} {J : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq M] [DecidableEq W]
  {v : Grid Ω τ W M ι κ J} {k : W} {h l : List τ} {j : τ}
  [Fintype Ω] [Fintype Ξ] [Fintype Y] [Fintype A] [DecidableEq A]
  {μ : Law Ω} {c : ℝ}

structure Report (v : Grid Ω τ W M ι κ J) (μ : Law Ω) (h : List τ) (c : ℝ)
    (β Ξ Y A : Type*) [Fintype Ξ] [Fintype Y] [Fintype A] [DecidableEq A] where
  source : Source Ω Ξ Y A
  obs : Ω → β
  prior : Dominates μ source.law Set.univ obs (Real.exp c)
  reads : ∀ j ∈ h, ∀ x y, obs x = obs y →
    (v.gate j).word x = (v.gate j).word y ∧
    (v.gate j).target x = (v.gate j).target y
  frame : ∀ ξ y, v.Frame h (source.bank ξ y) (source.decode ξ y)

omit [DecidableEq W] [DecidableEq M] in
theorem Report.sees (a : v.Report μ h c β Ξ Y A) : Sees a.obs (v.bill h) := by
  intro x y he
  unfold bill
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  obtain ⟨hw,ht⟩ := a.reads j hj _ _ he
  rw [Gate.quoteAt,Gate.quoteAt,hw,ht]

theorem Report.cost (a : v.Report μ h c β Ξ Y A) (ha : v.present k h) :
    a.source.law.E (v.bill h) ≤ ledger (v.price k) h := by
  rw [Source.law,transport_E,E_step,E_step]
  refine (a.source.outside.E_mono (g := fun _ => ledger (v.price k) h) ?_).trans_eq
    (a.source.outside.E_const _)
  intro ξ
  exact ((a.source.old ξ).E_mono (fun y => (a.frame ξ y).paid ha)).trans_eq
    ((a.source.old ξ).E_const _)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq M] in
theorem covered (hm : v.marginals μ) {x : Ω} (hx : 0 < μ.mass x) (ha : v.present k h) :
    (h.map (fun j => Stage.anchored v.stage v.hits k j x)).prod ≤ v.bill h x := by
  induction h with
  | nil => exact le_rfl
  | cons j h ih =>
    have hh := hm.quote k j x hx
    rw [quoteAt,ite_eq_left (show k ∈ v.hits x j from ha _ List.mem_cons_self)] at hh
    rw [List.map_cons,List.prod_cons,bill_cons,mul_comm (v.bill h x)]
    exact mul_le_mul_of_nonneg_left (ih (fun _ hr => ha _ (List.mem_cons_of_mem _ hr)))
      (Stage.anchored_nn _ _ _) |>.trans (mul_le_mul_of_nonneg_right hh (bill_nn _ _))

theorem leaf (hm : v.marginals μ)
    (a : v.present k h → Nonempty (v.Report μ h c β Ξ Y A)) :
    μ.E (fun x => (h.map (fun j => Stage.anchored v.stage v.hits k j x)).prod) ≤
      Real.exp c * ledger (v.price k) h := by
  by_cases ha : v.present k h
  · obtain ⟨a⟩ := a ha
    exact (compare_support a.prior (fun _ hx => covered hm hx ha) a.sees (bill_nn _)).trans
      (mul_le_mul_of_nonneg_left (a.cost ha) (Real.exp_pos _).le)
  unfold present at ha
  push Not at ha
  obtain ⟨j,hj,hk⟩ := ha
  refine (μ.E_mono (g := fun _ => 0) ?_).trans
    ((μ.E_const 0).le.trans (mul_nonneg (Real.exp_pos _).le (ledger_nn (v.price_nn k) h)))
  intro x
  apply le_of_eq
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨j,hj,ite_eq_right (show k ∉ v.hits x j from hk)⟩

end
end Erdos1183.Near.Opening.Grid
