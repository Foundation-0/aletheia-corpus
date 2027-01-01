import Erdos1183.CleanWitnessRange
import Erdos1183.CleanErosion
import Erdos1183.CleanRemoteTest

/-!
Full quantitative early witness charge. Each epoch is allowed a
telescoping share of stretch/128. Already the final independent
thinning entries, before ordinary corrections begin, suffice.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Erdos1183.Growth Erdos1183.Growth.Time Erdos1183.Growth.Design
open Schedule
open scoped Classical
noncomputable section

def witnessBudget (i : ℕ) := (stretch i:ℝ)/128
def witnessRate (J : ℕ) := (J:ℝ)/128

structure Window (i J n : ℕ) : Prop where
  mature : 4*Levy.depth J ≤ stretch i
  short : stretch i ≤ 2^i
  up : i < assign J
  room : assign J+12 ≤ Levy.depth J
  heads : (assign J:ℝ) ≤ Real.exp J
  later : J+5 ≤ Levy.depth J
  elapsed : 268435456*(n+1)*(n+2) ≤ J

theorem windows : ∀ᶠ i in atTop, ∀ J, i < assign J → J ≤ horizon i →
    ∀ n ≤ 32*(lg J+1), Window i J n := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (assigned_size.and ((Levy.enough 5 1).and (ample 268435456)))
  filter_upwards [weight,smaller,eventually_ge_atTop (assign a)] with i hr hi hs
  intro J hu he n hn
  have hj : a ≤ J := by
    by_contra! hh
    have hm : assign J ≤ assign a := front_mono
      (Nat.add_le_add hh.le (Nat.div_le_div_right hh.le))
    omega
  obtain ⟨⟨hr',ha'⟩,hl,hg⟩ := ha J hj
  rw [pow_one] at hl
  exact ⟨hr J he,hi,hu,hr',ha',by omega,hg _ hn⟩

namespace Window
variable {i J n : ℕ} (h : Window i J n)
include h

theorem large : 2 ≤ witnessRate J := by
  have hp : 1 ≤ (n+1)*(n+2) := Nat.succ_le_of_lt (by positivity)
  have hj := h.elapsed
  rw [mul_assoc] at hj
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr
  exact_mod_cast (show 2*128 ≤ J by omega)

theorem span : 256*(stretch i:ℝ) ≤ witnessRate J * quota (witnessBudget i) n := by
  have he : 268435456*((n:ℝ)+1)*(n+2) ≤ J := by exact_mod_cast h.elapsed
  unfold witnessRate witnessBudget quota
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (stretch i))]

theorem pays : 12*(stretch i:ℝ) + J + Levy.depth J + 5 ≤
    witnessRate J * quota (witnessBudget i) n := by
  refine le_trans ?_ h.span
  exact_mod_cast (show 12*stretch i + J + Levy.depth J + 5 ≤ 256*stretch i from
    by have := h.later; have := h.mature; omega)

theorem light {m : ℕ} (hm : m ≤ 256*stretch i) : Levy.charge J * m ≤ 1/2 := by
  have hs : m ≤ 2^(8+i) :=
    hm.trans ((Nat.mul_le_mul_left _ h.short).trans_eq (by rw [pow_add]; norm_num))
  have hu : (m:ℝ) ≤ 2^(8+i) := by exact_mod_cast hs
  have hb : (8+i)+1 ≤ Levy.depth J := by have := h.up; have := h.room; omega
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ((Levy.balance hb).trans ?_)
  rw [Nat.cast_one,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by linarith only [Real.add_one_le_exp 1])

theorem fits {K : Type*} [DecidableEq K] {r : Restriction K}
    (hpos : 0 < r.length) (hm : r.length ≤ 256*stretch i)
    (hk : Double r.key) (hc : r.cap = quota (witnessBudget i) n) :
    r.Fit (witnessRate J) (Levy.charge J) := by
  have hq : 0 ≤ r.cap := by rw [hc]; exact quota_nn (by unfold witnessBudget; positivity) _
  refine ⟨hpos,h.light hm,hk,h.large,hq,?_⟩
  have hl : witnessRate J ≤ Real.exp (witnessRate J) :=
    le_trans (by linarith : witnessRate J ≤ witnessRate J+1) (Real.add_one_le_exp _)
  have hh : (r.length:ℝ) ≤ 256*stretch i := by exact_mod_cast hm
  have hv : 256*(stretch i:ℝ) ≤ witnessRate J*r.cap := hc.symm ▸ h.span
  exact hh.trans (hv.trans (mul_le_mul hl (by linarith) hq (Real.exp_pos _).le))

end Window
end
end Erdos1183.Near.Remote
