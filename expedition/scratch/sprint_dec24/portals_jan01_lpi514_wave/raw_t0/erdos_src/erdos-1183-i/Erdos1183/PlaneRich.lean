import Erdos1183.PlaneStackBound

/-! A prescribed collection of distinct W letters keeps at
least half the nominal exponent, including every old slab. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
variable (r : p.Kernel Ω) (x : Ω) (s : Finset G)

theorem lower_product (m : ℕ) (hm : m ≤ lg J+1) :
    nominal (remoteRate J)^m / 2 ≤ lowerRate J ^ m := by
  have hs : ∑ _ : Fin m, tolerance J ≤ 1/2 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact error_sum hm
  have he := (relative_product (ε := fun _ : Fin m => tolerance J)
    (I := univ) (fun _ _ => tolerance_nn _) hs).1
  rw [prod_const,card_univ,Fintype.card_fin] at he
  rw [lowerRate,mul_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using he)
    (pow_nonneg (Real.exp_pos _).le _)

theorem Kernel.rich {ι : Type*} (I : Finset ι) (v : ι → W) (hi : Set.InjOn v ↑I)
    (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ Zrate J) :
    (product (r.first x)).E (fun y => ∏ j ∈ I,
      (1 - q / Plane.cost J s * ind (p.hit s (v j)) y)) ≤
        Real.exp (-(q / 2) * I.card) := by
  have hm := (card_le_univ sᶜ).trans p.bound
  have hc : 0 < Plane.cost J s := cost_pos _
  have ht : q ≤ Plane.cost J s := hu.trans (by
    rw [← assembled J sᶜ.card]
    exact mul_le_of_le_one_left hc.le (thinning_valid p.epoch hm).2)
  have hn : q / Plane.cost J s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hq hc.le,(div_le_one hc).mpr ht⟩
  have he := StackCost.full (r.first x) (lower_between J)
    (fun z => (r.cost x z).miss (p.active z.1)) (p.need s)
    (I := I.image v) (q := fun _ => q / Plane.cost J s) (fun _ _ => hn)
  have ha : q/2 ≤ q / Plane.cost J s * lowerRate J ^ sᶜ.card := by
    have h₁ : Plane.cost J s / 2 ≤ lowerRate J ^ sᶜ.card := lower_product _ hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hn.1)
    rw [← mul_div_assoc,div_mul_cancel₀ _ hc.ne']
  have hb : 0 ≤ 1 - q / Plane.cost J s * lowerRate J ^ sᶜ.card :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hn.1 (pow_le_one₀ (lower_between J).1
      (lower_between J).2)).trans hn.2)
  have hz : 1 - q / Plane.cost J s * lowerRate J ^ sᶜ.card ≤ Real.exp (-(q/2)) :=
    le_trans (by linarith only [ha]) (Real.add_one_le_exp _)
  simp only [prod_image hi,p.need_size,prod_const] at he
  have hf := pow_le_pow_left₀ hb hz I.card
  rw [← Real.exp_nat_mul,mul_comm (I.card:ℝ)] at hf
  exact he.trans hf

end
end Erdos1183.Near.Remote.Plane
