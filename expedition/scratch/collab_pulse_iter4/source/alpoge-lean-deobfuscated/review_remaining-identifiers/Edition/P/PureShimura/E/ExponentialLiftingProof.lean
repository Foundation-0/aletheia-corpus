/- Reading edition
Proves the exponential lifting statement, giving group exponentials of nilpotent ad
elements with valuation control, conjugation compatibility and containment of the
generated group.
-/

import P.PureShimura.N.NilpotentExponentialUnipotents
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section LocalBounds
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : LieLattice2 n)
variable [CharZero K]
end LocalBounds
section ValuationEstimates
variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]
variable {L K}
end ValuationEstimates
section Approximation7
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]
end Approximation7
theorem exponential_lifts_holds [PureShimuraBounds2.T.Sc] : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨hBLower, hf⟩ := withinBounds_factorial v L ok
  have hBNonneg : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact exp_ad_mem_G hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have hAdEquivariant : ad L K (k.1 *ᵥ y) = conjRingHom k (ad L K y) := hk.ad_mulVec_eq_conj k.mul_inv y
    refine ⟨by rw [hAdEquivariant]; exact hn.map (conjRingHom k), ?_⟩
    rw [hAdEquivariant, ← IsNilpotent.map_exp hn (conjRingHom k), ← hg]
    rfl
  · intro y hy
    refine ⟨expAdUnit hy, ⟨hy, rfl⟩, ⟨by rw [PureShimura2.L.ad_neg]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [PureShimura2.L.ad_neg]
    intro r hRelation hRAux hr
    have hA := matBound_ad v L hRelation hr
    show RationalPeriodMap v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (RationalPeriodMap v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg hBNonneg c) hRelation) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine matBound_mono5 (matBound_rat_smul hq hBNonneg (matBound_pow hRelation hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRelation hRAux i) hBNonneg) hRelation
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBLower hi') hRelation
end PureShimura2.PadicLevelBounds
