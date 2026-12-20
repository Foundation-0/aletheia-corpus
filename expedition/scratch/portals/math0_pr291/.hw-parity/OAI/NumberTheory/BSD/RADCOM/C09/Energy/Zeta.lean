/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Ramps
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula
import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth

/-!
# Scalar ramp estimate

Use the spectrum bound from the analytic input directly in the integrated explicit formula.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar

open OAI.NumberTheory.HeckeWeil.E1
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.Window
open OAI.NumberTheory.RankCircuits.HW.Scalar

attribute [local instance] OAI.NumberTheory.RankCircuits.Zeta.ratGal

lemma even (s : ℂ) : X (-s) = X s := by
  rw [X, show -s+1/2 = 1-(s+1/2) by ring, Zeta.xi_symm]
  rfl

lemma growth : SmallGrowth X := by
  obtain ⟨C,hC,h⟩ := Zeta.growth ℚ
  intro ε he
  have ht : Tendsto (fun j : ℕ => C * ((j+1 : ℝ)/2^j)) atTop (𝓝 0) := by
    have hp := fun k => tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
    simpa [add_div] using ((hp 1).add (hp 0)).const_mul C

  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds he))
  refine ⟨ε * ((2:ℝ)^n)^2, fun z => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ max ((2:ℝ)^n) ‖z‖ from (one_le_pow₀ (by norm_num)).trans (le_max_left ..))
    (by norm_num : (1:ℝ) < 2)
  have hjn : n ≤ j := Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num)).mp
    ((le_max_left ..).trans_lt hj'))
  have hz : ‖z+1/2‖ ≤ 4*(2:ℝ)^j := by
    rw [pow_succ] at hj'
    refine (norm_add_le ..).trans ?_
    norm_num
    linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2),
      le_max_right ((2:ℝ)^n) ‖z‖]
  refine (h j _ hz).trans (Real.exp_le_exp.mpr ?_)
  have hjc : C * ((j+1 : ℝ)/2^j) ≤ ε := hn j hjn
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hjc
  calc
    _ ≤ ε * (2^j)^2 := by
      rw [Zeta.bill, ← mul_assoc, sq, ← mul_assoc ε]
      gcongr
    _ ≤ _ := by
      rw [← mul_add]
      gcongr
      rcases le_max_iff.mp hj with hj|hj
      · exact le_add_of_le_of_nonneg (by gcongr) (sq_nonneg _)
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)

lemma spectral (rh : Zeta.RH ℚ) : Spectral X 0 where
  diff := X_diff
  symmetry := ⟨1, one_ne_zero, fun z => by rw [even,one_mul]⟩
  zeros z hz := by
    have hz' : Zeta.normxi ℚ (z + 1/2) = 0 := by
      rw [Zeta.normxi, show Zeta.xi ℚ (z + 1/2) = 0 from hz, zero_div]
    have ord := ((Zeta.normxi_entire ℚ).analyticAt _).analyticOrderAt_ne_zero.mpr hz'
    rw [← Zeta.order_cast] at ord
    have pos : 0 < analyticOrderNatAt (Zeta.normxi ℚ) (z + 1/2) :=
      Nat.pos_of_ne_zero (by exact_mod_cast ord)
    have h : (z + 1/2).re = 1/2 := rh ⟨_,⟨0,pos⟩⟩
    simpa using h
  growth := growth
  center := by
    have : X 0 ≠ 0 := by simpa [X] using Zeta.no_real_zero (1/2)
    rw [analyticOrderNatAt, (X_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr this]
    rfl

lemma completion (rh : Zeta.RH ℚ) : Completion one 1 0 := by
  refine ⟨X, Zeta.C ℚ, 1/2, 2, spectral rh, by norm_num, Or.inr rfl, fun s hs => ?_⟩
  have hz : 1 < ((s:ℂ)+1/2).re := by simp; linarith [hs.gt_one]
  have hd : logDeriv X s = Zeta.formGrad ℚ (s+1/2) := by
    unfold X
    rw [← (Zeta.xi_jet ℚ hz).logDeriv_eq, logDeriv_apply, logDeriv_apply,
      deriv_comp_add_const]
  rw [tone, hd, Zeta.formGrad, Zeta.d_rat, Zeta.k_rat, arch, poles,
    show (s:ℂ)+1/2-1 = s-1/2 by ring]
  have inv (x : ℝ) : (1/(x:ℂ)).re = 1/x := by rw [← Complex.ofReal_one, ← Complex.ofReal_div]; rfl
  have h₁ := inv (s+1/2)
  have h₂ := inv (s-1/2)
  push_cast at h₁ h₂
  simp only [Complex.add_re, Complex.sub_re, h₁, h₂]
  simp
  ring

public theorem bound (rh : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ) (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2))) := by
  have ha : Agrees one (fun _ _ => 1) := Eventually.of_forall fun _ _ _ => rfl
  simpa only [one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero, Energy.polar] using
    coarse_ramps (completion rh) ha h

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar
