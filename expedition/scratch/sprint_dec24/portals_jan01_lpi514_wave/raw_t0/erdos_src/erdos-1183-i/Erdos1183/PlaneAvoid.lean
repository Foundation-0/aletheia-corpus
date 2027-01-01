import Erdos1183.PlaneSaved

/-! Componentwise upper bounds on the probability of missing
a whole set extend to independently thinned observations.
All coefficients in this expansion are nonnegative. -/
namespace Erdos1183.Near.Remote
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n A : ℕ}
    [Fintype W] [DecidableEq W] {μ : Law (W → Bool)}

def allNo (I : Finset W) := {x : W → Bool | ∀ w ∈ I, x w = false}

omit [DecidableEq W] [Fintype W] in
theorem allNo_read (I : Finset W) : Reads I (ind (allNo I)) := by
  apply readInd
  intro x y he
  unfold allNo
  simp only [Set.mem_ofPred_eq]
  exact propext (forall_congr' fun w => forall_congr' fun h => by rw [he w h])

def lowerRate (J : ℕ) := (1 - tolerance J)*nominal (remoteRate J)

theorem lower_between (J : ℕ) : lowerRate J ∈ Set.Icc (0:ℝ) 1 := by
  have ht : tolerance J ≤ 1/2 := by
    simpa using error_sum (J := J) (m := 1) (by omega)
  have hh := valid (rate_nn J)
  exact ⟨mul_nonneg (by linarith only [ht]) hh.1,
    (mul_le_of_le_one_left hh.1 (by linarith only [tolerance_nn J])).trans hh.2⟩

theorem Controls.miss (h : Controls μ (rate_nn J) (charge A J)) (ha : Active A J n)
    (I : Finset W) : μ.P (allNo I) ≤ (1-lowerRate J)^I.card := by
  have hp : (toss W (valid (rate_nn J))).P (allNo I) =
      (1 - nominal (remoteRate J))^I.card := by
    have he : ind (allNo I) = fun y => ∏ w ∈ I, ind (ask w false) y :=
      (funext (ind_all I (fun w => ask w false))).symm
    rw [P,he]
    refine (factors (fun _ : W => coin _ (valid (rate_nn J)))
      (fun w _ => ask_read w false) (singleton_separate I)).trans ?_
    exact (prod_congr rfl fun w _ => (toss_ask (valid (rate_nn J)) w false :
      (toss W (valid (rate_nn J))).E (ind (ask w false)) =
        1 - nominal (remoteRate J))).trans (prod_const _)
  have he := h I _ (allNo_read I) (ind_nn _)
  unfold Law.P at hp
  rw [hp,mul_comm _ (I.card:ℝ),Real.exp_nat_mul,← mul_pow] at he
  have hd := valid (rate_nn J)
  have hh : 0 ≤ charge A J := (Real.exp_pos _).le
  refine he.trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hd.2)) ?_ _)
  refine (mul_le_mul_of_nonneg_right (exp_small_linear hh ha.small)
    (sub_nonneg.mpr hd.2)).trans ?_
  unfold lowerRate
  nlinarith only [ha.small_error,mul_nonneg hh hd.1]

theorem relax {R : ℝ} (h : ∀ U, μ.P (allNo U) ≤ (1-R)^U.card)
    (I : Finset W) (u : W → ℝ) (hu : ∀ w ∈ I, u w ∈ Set.Icc (0:ℝ) 1) :
    μ.E (fun f => ∏ w ∈ I, (1 - u w * ind (ask w true) f)) ≤
      ∏ w ∈ I, (1 - u w * R) := by
  let g := fun w => 1 - u w
  let v := fun w => u w * (1-R)
  have hv (w : W) : 1 - u w * R = v w + g w := by unfold g v; ring
  have hF (w : W) (f : W → Bool) :
      1 - u w * ind (ask w true) f = u w * ind (ask w false) f + g w := by
    cases he : f w <;> simp [g,ask,ind,cut,he]
  simp_rw [hF,hv]
  rw [prod_add v g]
  simp_rw [prod_add (fun w => u w * ind (ask w false) _) g]
  rw [μ.E_sum I.powerset (fun T f => (∏ w ∈ T, u w * ind (ask w false) f) *
    ∏ w ∈ I \ T, g w)]
  apply sum_le_sum
  intro T ht
  have hs := mem_powerset.mp ht
  let c := (∏ w ∈ T, u w) * ∏ w ∈ I \ T, g w
  have hc : 0 ≤ c := mul_nonneg (prod_nonneg fun w hw => (hu w (hs hw)).1)
    (prod_nonneg fun w hw => sub_nonneg.mpr (hu _ (mem_sdiff.mp hw).1).2)
  refine le_trans (b := c * μ.P (allNo T)) ?_
    ((mul_le_mul_of_nonneg_left (h T) hc).trans_eq ?_)
  · rw [P,← Law.E_mul]
    apply le_of_eq
    apply μ.E_congr
    intro f
    have hh : (∏ w ∈ T, ind (ask w false) f) = ind (allNo T) f :=
      ind_all T (fun w => ask w false) f
    rw [prod_mul_distrib,hh]
    unfold c
    ring
  unfold v c
  rw [prod_mul_distrib,prod_const]
  ring

end
end Erdos1183.Near.Remote
