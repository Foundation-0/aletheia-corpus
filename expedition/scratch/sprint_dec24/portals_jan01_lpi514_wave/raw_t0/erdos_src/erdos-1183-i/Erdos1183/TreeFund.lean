import Erdos1183.TreeCatalogue

/-! Numerical cost for every internally branching child. A finite
union over all parent lengths and shift lists is only taken for
this exponentially priced portion. -/

namespace Erdos1183.Tree.Address
open Finset Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {B n m k : ℕ} {F : Profile B} {v : Address}

noncomputable def reserve (F : Profile B) (v : Address) : ℝ :=
  if F.Large v.n then 1 / 2^(arity F v.n) else 0

theorem reserve_nn (F : Profile B) (v : Address) : 0 ≤ reserve F v := by
  unfold reserve
  split <;> positivity

theorem proposal_bill (hv : Valid F v) (hm : m ∈ sizes F v) :
    (∑ u ∈ proposals F v m, reserve F u) ≤ 1 / 2^(bits v.n+2) := by
  by_cases hl : F.Large m
  · have he : ∀ u ∈ proposals F v m, reserve F u = 1 / 2^(arity F m) := by
      intro u hu
      rw [reserve,length hu,ite_eq_left hl]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hc := proposals_bits hv.2 F m
    have hg := size_price hl (mem_sizes.mp hm).2.2
    exact_mod_cast two_mul hc (le_rfl : (2:ℕ)^(bits v.n+2) ≤ 2^(bits v.n+2)) |>.trans
      (two_mono hg)
  · have he : ∀ u ∈ proposals F v m, reserve F u = 0 := by
      intro u hu
      rw [reserve,length hu,ite_eq_right hl]
    rw [sum_eq_zero he]
    positivity

theorem full_bill (F : Profile B) (v : Address) :
    (∑ u ∈ children F v, reserve F u) ≤ 1/4 := by
  by_cases hv : Valid F v
  · rw [children,ite_eq_left hv]
    refine (Words.sum_biUnion_bound (reserve_nn F) _ _).trans ?_
    refine (sum_le_sum (s := sizes F v) (g := fun _ => 1/2^(bits v.n+2))
      (fun _ hm => proposal_bill hv hm)).trans ?_
    have hsize := (card_filter_le (range v.n) (fun m => 0 < m ∧ v.n ≤ m^F.c)).trans
      ((card_range _).le.trans (bits_upper v.n).le)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,pow_add]
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by norm_num)
  · simp [children,hv]

theorem root_bill (F : Profile B) (x n : ℕ) (hk : k ≤ F.c) :
    reserve F (root x n) * n^k ≤ 1 := by
  change (if F.Large n then 1/(2:ℝ)^(arity F n) else 0) * n^k ≤ 1
  split
  · rename_i hn
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    have h := Nat.pow_le_pow_left (bits_upper n).le k
    rw [← pow_mul] at h
    exact_mod_cast h.trans (two_mono (root_price hn hk))
  · simp

end Erdos1183.Tree.Address

