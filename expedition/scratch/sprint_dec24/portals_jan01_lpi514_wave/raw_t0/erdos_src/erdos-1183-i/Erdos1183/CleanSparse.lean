import Erdos1183.CleanPattern

/-!
Sparse synthetic masks. At half nominal rate each occupied-part pattern
is priced independently of the prior row signs. The combined cost of
the comparison, shortage probability and two free bits per selected
part remains exponentially small at the chosen threshold.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {K : Type*} [Fintype K] [DecidableEq K] {s b : ℕ} {r z : ℝ}

theorem sparse_rate (K : Type*) [Fintype K] [DecidableEq K]
    (hr : r ∈ Set.Icc (0:ℝ) 1) (b : ℕ) :
    (toss K hr).P (sparse K b) ≤ 2^b * Real.exp (-r*(Fintype.card K)/2) := by
  let g := fun h : Bool => if h then (1/2:ℝ) else 1
  have hprod : ∀ x : K → Bool, (∏ k, g (x k)) = (1/2:ℝ)^(yes x).card := by
    intro x
    unfold g
    rw [← prod_filter (fun k => x k = true) (fun _ => (1/2:ℝ)),prod_const]
    rfl
  have hhit : (1/2:ℝ)^b * (toss K hr).P (sparse K b) ≤
      (toss K hr).E (fun x => ∏ k, g (x k)) := by
    apply markov
    · intro x
      rw [hprod]
      positivity
    · intro x hx
      rw [hprod]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hx
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^b)] at hhit
  refine hhit.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [toss,E_prod (fun _ => coin r hr) univ (fun _ => g),prod_const,card_univ]
  have he : (coin r hr).E g ≤ Real.exp (-(r/2)) := by
    rw [coin_E]
    simp only [g,↓reduceIte,Bool.false_eq_true]
    linarith only [Real.add_one_le_exp (-(r/2))]
  have hg : 0 ≤ (coin r hr).E g := (coin r hr).E_nn (by
    intro y
    unfold g
    split <;> norm_num)
  refine (pow_le_pow_left₀ hg he (Fintype.card K)).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem sparse_sites {key : Fin s → K} (hd : Double key)
    (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (b : ℕ) :
    (toss K hr).P (sparse K b) ≤ 2^b * Real.exp (-z*s/8) := by
  have hs : s ≤ Fintype.card K * 2 := by
    have he := (hd.image univ).trans (Nat.mul_le_mul_right 2 (card_le_univ _))
    simpa using he
  have hc : (s:ℝ) ≤ (Fintype.card K:ℝ)*2 := by exact_mod_cast hs
  refine (sparse_rate K hr b).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity))
  have hz : 0 ≤ z := by linarith only [hr.1]
  linarith only [mul_le_mul_of_nonneg_left hc hz]

theorem compressed_price (hb : 80*(b:ℝ) ≤ z*s) :
    (8:ℝ)^b * (2^(b*2) * (2^b * Real.exp (-z*s/8))) ≤ Real.exp (-z*s/32) := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hn : 0 ≤ z*s := le_trans (by positivity) hb
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he (6*b)
  have h₂ : (8:ℝ)^b * 2^(b*2) * 2^b = 2^(6*b) := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  rw [← mul_assoc,← mul_assoc,h₂]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hb,hn]

end
end Erdos1183.Near
