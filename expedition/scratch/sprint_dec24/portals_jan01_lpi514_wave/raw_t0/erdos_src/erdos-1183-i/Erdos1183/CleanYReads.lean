import Erdos1183.CleanYKernel

/-! The supermask intersects one event per active group and a final coin. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth
open scoped Classical
noncomputable section

variable {W : Type} {Ω D G : Type*} {Λ : G → Type*} {J n : ℕ}
    [Fintype G] [DecidableEq W] [DecidableEq G] [∀ g, DecidableEq (Λ g)]
    (p : Plane W G Λ D J n)

omit [DecidableEq W] [DecidableEq G] [∀ g, DecidableEq (Λ g)] in
theorem reads_point (w : W) (j : Option G) :
    Reads {p.point w j} (fun y => p.test w j y = true) := by
  intro x y h
  have he := h _ (mem_singleton_self _)
  cases j with
  | none => exact congrArg (fun b : Bool => b = true) he
  | some g => exact congrArg (fun f : W → Bool => f w = true) he

theorem reads (w : W) : Reads (p.points w) (fun y => y ∈ p.takes w) := by
  intro x y he
  change (∀ j, p.test w j x = true) = (∀ j, p.test w j y = true)
  apply congrArg (fun f : Option G → Prop => ∀ j, f j)
  funext j
  exact p.reads_point w j x y
    (fun i hi => he _ ((mem_singleton.mp hi).symm ▸ mem_image_of_mem _ (mem_univ _)))

omit [DecidableEq W] [DecidableEq G] [∀ g, DecidableEq (Λ g)] in
theorem separate (w : W) : Separate univ (fun j => {p.point w j}) := by
  intro i _ j _ hn
  simp [(p.injective w).ne hn]

namespace Kernel
variable [Fintype W] [∀ g, Fintype (Λ g)] {p} (r : p.Kernel Ω)

def expected (G : Type*) [Fintype G] (J : ℕ) : Option G → ℝ
  | none => thinning J (Fintype.card G)
  | some _ => nominal (remoteRate J)

def delta (G : Type*) (J : ℕ) : Option G → ℝ
  | none => 0
  | some _ => tolerance J

theorem relative (x : Ω) (w : W) (j : Option G) :
    Relative (product (r.law x)) {y | p.test w j y = true} (expected G J j) (delta G J j) := by
  cases j with
  | none => simp only [Relative,r.coin_hit,expected,delta,sub_zero,add_zero,one_mul,le_refl,and_self]
  | some g => exact r.group_hit x w g

theorem marginal (x : Ω) (w : W) :
    Schedule.Zrate J/2 ≤ (product (r.law x)).P (p.takes w) ∧
      (product (r.law x)).P (p.takes w) ≤ 2*Schedule.Zrate J := by
  have hs : ∑ j, delta G J j ≤ 1/2 := by
    rw [Fintype.sum_option]
    simpa only [delta,sum_const,card_univ,nsmul_eq_mul,zero_add] using error_sum p.bound
  have hp := Near.marginal (r.law x) (A := fun j => {y | p.test w j y = true})
    (nom := expected G J) (fun j _ => p.reads_point w j) (p.separate w)
    (fun j _ => by cases j; exact (thinning_pos _ _).le; exact (Real.exp_pos _).le)
    (fun j _ => r.relative x w j)
    (fun j _ => by cases j; exact le_rfl; exact tolerance_nn _) hs
  rw [Fintype.prod_option] at hp
  simpa only [expected,prod_const,card_univ,assembled,mem_univ,forall_true_left,
    Set.mem_ofPred_eq,takes] using hp

end Kernel
end
end Erdos1183.Near.Remote.Plane
