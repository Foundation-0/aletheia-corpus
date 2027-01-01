import Erdos1183.AuxRisk
import Erdos1183.AuxPhysical

/-! Quantitative auxiliary test on the canonical subset. -/
namespace Erdos1183.Auxiliary
open Finset
open scoped Classical
noncomputable section

variable {B C : Type*} [DecidableEq B] [DecidableEq C]
    {s t : Finset ℕ} {b c d e : ℕ} {F : ℕ → B} {G : ℕ → C}

open Law Near Terminal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : Bank ι}
    {key : ℕ → ι} {T : ℕ → Bool} {j : ℕ}

theorem price (hp : ∀ i ∈ s, (p (key i)).1 = 1/2)
    (hs : s.card ≤ 2*b)
    (hg : 2*(s.image F).card+b ≤ 2*(s.image key).card+c)
    (hb : 2*(d+((j+1)*e+2*b/(2^j)+1))+c ≤ b) (T : ℕ → Bool) :
    p.law.P (failure s F key T e) * 2^d ≤ 1 := by
  have he := binom_bits s.card e j
  have hle : (s.image F).card + ((j+1)*e+s.card/(2^j)+1) + d ≤ (s.image key).card := by
    have : s.card/(2^j) ≤ 2*b/(2^j) := Nat.div_le_div_right hs
    omega
  have hu : (2^(s.image F).card * binomSum s.card e : ℕ) * 2^d ≤ 2^(s.image key).card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)).trans (by
      rw [← Nat.pow_add,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) hle)
  refine (mul_le_mul_of_nonneg_right (probability hp F T e) (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  rw [mul_right_comm,div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hu

theorem short_price (hp : ∀ i ∈ s, (p (key i)).1 = 1/2)
    (hs : s.card ≤ 2*b)
    (hg : 2*(s.image F).card+b ≤ 2*(s.image key).card+c)
    (h1 : 8*c ≤ b) (h2 : 8192*e ≤ b) (h3 : 32 ≤ b)
    (T : ℕ → Bool) :
    p.law.P (failure s F key T e) * 2^(3*b/8) ≤ 1 := by
  apply price (j := 8) hp hs hg _ T
  norm_num
  omega

end
end Erdos1183.Auxiliary
