import Erdos1183.TerminalPruneSamples
import Erdos1183.TerminalOnly
import Erdos1183.CleanDensity
import Erdos1183.PriceExp

/-! Direct finite support quotes in the units used by the row tests. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Near.Schedule
open scoped Classical
noncomputable section

variable {Ω β γ : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {X : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {A : Finset ℕ}
variable {L J s g w t q : ℕ} {c : ℝ}

def mixedRate (J : ℕ) : ℝ := finalRate (budget J) J / 2

def gainFits (J d t : ℕ) := 2*2^J*t ≤ budget J * J^8 * d

structure Samples (μ : Law Ω) (B : Set Ω) (X : Ω → Finset ℕ) (A : Finset ℕ)
    (G : ℤ → β) (W : ℤ → γ) (J L : ℕ) : Prop where
  finer : ∀ x y : ℕ, W x = W y → G x = G y
  quote : ∀ Y ⊆ A, Y.card ≤ L → Set.InjOn (fun x : ℕ => W x) ↑Y →
    ∀ Z ⊆ Y, Set.InjOn (fun x : ℕ => G x) ↑Z →
      μ.P {ω | ω ∈ B ∧ Y ⊆ X ω} ≤
        2*(1/2:ℝ)^Z.card * Real.exp (-mixedRate J*(Y.card-Z.card:ℕ))

theorem samples_of_balance
    (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hc : c*(4*(L:ℝ)) ≤ 1)
    (h : ∀ Y ⊆ A, Set.InjOn (fun x : ℕ => W x) ↑Y →
      ∀ Z ⊆ Y, Set.InjOn (fun x : ℕ => G x) ↑Z →
        μ.P {ω | ω ∈ B ∧ Y ⊆ X ω} ≤
          Real.exp (c*Y.card)*(1/2:ℝ)^Z.card * Real.exp (-mixedRate J*(Y.card-Z.card:ℕ))) :
    Samples μ B X A G W J L := by
  refine ⟨hr,?_⟩
  intro Y hy hL hw Z hz hg
  refine (h Y hy hw Z hz hg).trans ?_
  have he : c*Y.card ≤ 1/2 := by
    rcases le_total c 0 with hs|hs
    · exact (mul_nonpos_of_nonpos_of_nonneg hs (by positivity)).trans (by norm_num)
    have hp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL) hs
    linarith only [hc,hp]
  have he' : Real.exp (c*Y.card) ≤ 2 := by
    rw [← inv_inv (Real.exp _),← Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [Real.add_one_le_exp (-(c*Y.card)),he]
  gcongr

theorem gainFits.exp (h : gainFits J w t) :
    Real.exp (-mixedRate J*(w:ℝ)) ≤ (1/2:ℝ)^t := by
  have hh : (t:ℝ) ≤ mixedRate J * w := by
    unfold mixedRate finalRate
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_div,
      le_div_iff₀ (by positivity)]
    have he : t*(2^J*2) ≤ budget J*J^8*w := by
      rw [show t*(2^J*2) = 2*2^J*t by ring]
      exact h
    exact_mod_cast he
  have ht : (2:ℝ)^t ≤ Real.exp (mixedRate J*w) := by
    exact_mod_cast bit_exp (Bits.refl _) hh
  rw [neg_mul,Real.exp_neg,one_div,inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) ht

theorem Samples.pure (h : Samples μ B X A G W J L) (hg : g ≤ L) :
    Only μ B X G A g (2*(1/2:ℝ)^g) := by
  intro Y hy hc he
  have hw : Set.InjOn (fun x : ℕ => W x) ↑Y :=
    fun x hx y hy e => he hx hy (h.finer x y e)
  simpa only [hc,Nat.sub_self,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    using h.quote _ hy (hc.le.trans hg) hw Y (Subset.refl _) he

theorem Samples.mixed (h : Samples μ B X A G W J L) (hw : g ≤ w) (hL : q*w ≤ L)
    (ht : gainFits J (w-g) t) (hq : 0 < q) :
    Quote μ B X G W A (q*s) (q*g) (q*w) (((2:ℝ)/2^(g+t))^q) := by
  refine quote_of_samples h.finer (Nat.mul_le_mul_left _ hw) ?_
  intro Y hy hy' hv Z hz hz' hi
  refine (h.quote Y hy (hy'.le.trans hL) hv Z hz hi).trans ?_
  have hh : gainFits J (q*(w-g)) (q*t) := by
    unfold gainFits
    rw [mul_left_comm _ q,mul_left_comm (budget J*J^8) q]
    exact Nat.mul_le_mul_left _ ht
  rw [hy',hz',← Nat.mul_sub_left_distrib]
  refine (mul_le_mul_of_nonneg_left hh.exp (by positivity)).trans ?_
  rw [mul_assoc,← pow_add,← Nat.mul_add,one_div,inv_pow,← div_eq_mul_inv]
  rw [div_pow (2:ℝ),← pow_mul,mul_comm q]
  exact div_le_div_of_nonneg_right (le_self_pow₀ (by norm_num) hq.ne') (by positivity)

end
end Erdos1183.Terminal.Run
