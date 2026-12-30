import PCurvature.KatzTheorems.RegularityFromGalochkin
import PCurvature.KatzTheorems.RationalEigenvalues
import PCurvature.Basic.ZeroCurvature
import PCurvature.Basic.GalochkinCondition

namespace PCurvatureTheory.Sys
open Polynomial Katz
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {S : Sys K ι}

theorem tame_iff : S.Tame ↔ S.q.Splits ∧ S.Locally Puiseux := by
  refine and_congr_right' (and_congr_left' ⟨fun h s _ => h s, fun h s => ?_⟩)
  by_cases hs : S.q.eval s = 0
  · exact h s hs
  let T := S.shift s (Ne.isUnit hs)
  refine ⟨T.fund, 0, ((Matrix.isUnit_iff_isUnit_det _).1 T.isUnit_fund).ne_zero, ?_⟩
  simp only [Pi.zero_apply, map_zero, Matrix.diagonal_zero, mul_zero, add_zero]
  rw [smul_comm]
  refine (congrArg _ T.solves_fund).trans ?_
  rw [← Matrix.smul_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => by simp [T, shift])

theorem IsG.regular (h : S.IsG) : S.Locally Regular :=
  have := regular_of_galochkin S.q_ne_zero h.1 (isG_iff.1 h).2
  ⟨fun s _ => this.1 s, this.2 _ S.natDegree_q_lt S.natDegree_A_lt⟩

theorem Flat.vanishes (h : S.Flat) : ∀ᶠ v in large K, Vanishes v S.q S.A (char v) := by
  obtain ⟨-, M, hM, h⟩ := h
  filter_upwards [eventually_natCast hM, eventually_prime] with v hv hp i j k
  obtain ⟨c, hc, e⟩ := h _ hp i j k
  have e := congrArg v.valuation e
  simp only [map_mul, map_pow, hv, one_pow, one_mul] at e
  exact e ▸ (mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 (mem_of_isIntegral hc v))).trans_lt (natCast_lt_one.2 dvd_rfl)

theorem Flat.tame (h : S.Flat) (hs : S.q.Splits) : S.Tame := by
  have ha : Arith S.q S.dual.A := h.dual.1
  have hv := h.dual.vanishes
  have hq := S.q_ne_zero
  refine tame_iff.2 ⟨hs, fun s hs => ?_, ha.puiseux (ε := -1) hq (by simpa) hv ?_⟩
  · have hs := ha.root hq hs
    refine (ha.taylor hs).puiseux (ε := 1) (by simpa) (by simpa) ((hv.and (eventually_mem hs)).mono fun _ h => h.1.taylor h.2) ?_
    exact .trans (congrArg _ (Matrix.ext fun i j => by simp [Sys.dual])) ratio_zero
  · exact .trans (congrArg _ (Matrix.ext fun i j => by simp [Sys.dual]))
      (ratio_infty S.natDegree_q_lt fun i j => by simpa [Sys.dual] using S.natDegree_A_lt j i)

end PCurvatureTheory.Sys
