import Erdos1183.CleanYBundle
import Erdos1183.CleanYJoint

/-!
The one-slab query bounds multiply across distinct slab variables.
Interchanging the products then charges just the actually selected
vertices, with one factor two for each entire old reservation.
-/
namespace Erdos1183.Near.Remote.Bundle
open Finset Law Growth
open scoped Classical
noncomputable section

variable {Z γ : Type*} {W : Z → Type*} [∀ z, Fintype (W z)] [∀ z, DecidableEq (W z)]
    {b : Bundle Z W} {I T : Finset γ} {sel : γ → ℕ}

def costed (b : Bundle Z W) (z : Z) :=
  Real.exp (charge (b.band z) (b.epoch z))*nominal (remoteRate (b.epoch z))

theorem costed_nn (b : Bundle Z W) (z : Z) : 0 ≤ b.costed z :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

namespace Menu
variable (a : b.Menu γ)

theorem bound (j : γ) (u : ℕ) :
    ∏ z ∈ a.need j u, b.costed z ≤ 2*a.cover j u := by
  unfold costed cover
  rw [prod_mul_distrib,← Real.exp_sum]
  have hs : ∑ z ∈ a.need j u, charge (b.band z) (b.epoch z) ≤ 1/2 := by
    refine (sum_le_sum (g := fun _ => tolerance (a.startOf u)) ?_).trans ?_
    · intro z hz
      exact (b.small z).trans_eq (congrArg tolerance (a.timed j u z hz))
    rw [sum_const,nsmul_eq_mul]
    exact error_sum (a.width _ _)
  have he : Real.exp (1/2) ≤ 2 :=
    (exp_small_linear (by norm_num) le_rfl).trans (by norm_num)
  refine mul_le_mul ((Real.exp_le_exp.mpr hs).trans he) ?_
    (prod_nonneg (fun _ _ => (Real.exp_pos _).le)) (by norm_num)
  exact (prod_congr rfl (fun z hz =>
    congrArg (fun t => nominal (remoteRate t)) (a.timed j u z hz))).trans (prod_const _) |>.le

variable [DecidableEq Z]

def requesting (T : Finset γ) (sel : γ → ℕ) (z : Z) :=
  T.filter (fun j => z ∈ a.need j (sel j))

def entry (T : Finset γ) (sel : γ → ℕ) (z : Z) (j : a.requesting T sel z) :=
  a.bit j.val (sel j.val) z (mem_filter.mp j.property).2

def keys (T : Finset γ) (sel : γ → ℕ) (z : Z) :=
  univ.image (a.entry T sel z)

theorem size (ha : a.Apart I) (ht : T ⊆ I)
    (hs : ∀ j ∈ T, sel j ∈ a.register.fees.times j) (z : Z) :
    (a.keys T sel z).card = (a.requesting T sel z).card := by
  have hi : Function.Injective (a.entry T sel z) := by
    intro j k h
    have hj := (mem_filter.mp j.property).1
    have hk := (mem_filter.mp k.property).1
    exact Subtype.ext (ha j.val (ht hj) k.val (ht hk)
      _ (hs _ hj) _ (hs _ hk) z (mem_filter.mp j.property).2
      (mem_filter.mp k.property).2 h)
  rw [keys,card_image_of_injective _ hi,card_univ,Fintype.card_coe]

variable [Fintype Z]

theorem selected (ha : a.Apart I) :
    Selected (product b.law) I a.register.fees.times a.register.fees.hit a.register.fees.mass := by
  intro T ht sel hs
  let E := fun z => allYes (a.keys T sel z)
  have he : {y | ∀ j ∈ T, y ∈ a.register.fees.hit j (sel j)} ⊆
      {y | ∀ z ∈ univ, y z ∈ E z} := by
    intro y hy z _ k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact hy j.val (mem_filter.mp j.property).1 z (mem_filter.mp j.property).2
  refine ((product b.law).P_mono he).trans ?_
  have hq : ind {y : ∀ z, W z → Bool | ∀ z ∈ univ, y z ∈ E z} =
      fun y => ∏ z, ind (E z) (y z) := by
    funext y
    have hv := ind_all univ (fun z => {y : ∀ z, W z → Bool | y z ∈ E z}) y
    simpa only [ind,cut,Set.mem_ofPred_eq] using hv.symm
  rw [P,hq,E_prod b.law univ (fun z => ind (E z))]
  refine (prod_le_prod₀ (fun z _ => (b.law z).P_nn (E z))
    (fun z _ => (b.cost z).yes_price (a.keys T sel z))).trans ?_
  have hp (z : Z) :
      b.costed z ^ (a.keys T sel z).card =
        ∏ j ∈ T, if z ∈ a.need j (sel j) then b.costed z else 1 := by
    rw [a.size ha ht hs z,← prod_filter,prod_const]
    rfl
  change ∏ z, b.costed z ^ (a.keys T sel z).card ≤ _
  simp only [hp]
  rw [prod_comm]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg (fun z _ => ?_)) ?_
  · split; exact b.costed_nn _; exact zero_le_one
  intro j _
  rw [← prod_filter]
  have heq : univ.filter (fun z => z ∈ a.need j (sel j)) = a.need j (sel j) := by ext; simp
  rw [heq]
  exact a.bound _ _

end Menu
end
end Erdos1183.Near.Remote.Bundle
