import PCurvature.ZeroEstimate.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable {κ K ν : Type} [Field κ] [Field K] [Algebra κ K] [Fintype ν]

def Below (κ : Type) [Field κ] [Algebra κ K] (a : ν → K) (C : ℕ) (x : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c, algebraMap κ K c ∈ O) → ∀ θ ∈ O, (∀ i, θ * a i ∈ O) → θ ^ C * x ∈ O

namespace Roots

theorem isAlgebraic_of_mem {x : K} (h : ∀ O : ValuationSubring K, (∀ c, algebraMap κ K c ∈ O) → x ∈ O) : IsAlgebraic κ x := by
  by_contra hx
  have : IsIntegrallyClosedIn (integralClosure κ K).toSubring K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure κ K) K)
  obtain ⟨O, hO, hxO⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure κ K).toSubring) (x := x)
    fun h => hx (IsIntegral.isAlgebraic h)
  exact hxO (h O fun c => hO ((integralClosure κ K).algebraMap_mem c))

theorem leadingCoeff_mul_mem (O : ValuationSubring K) {P : K[X]} {b c : K} (hb : P.IsRoot b) (h : ∀ k, c * P.coeff k ∈ O) :
    c * P.leadingCoeff * b ∈ O := by
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap O K) (C c * P)).2 fun k => ⟨⟨_, h k⟩, by simp⟩)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul Q b (by simp [← eval_map_algebraMap, hQ, hb.eq_zero]))
  rw [Algebra.smul_def, ← leadingCoeff_map_of_injective Subtype.val_injective, hQ, leadingCoeff_mul, leadingCoeff_C] at hy
  exact hy ▸ y.2

end Roots

theorem isAlgebraic_of_roots (ν : Type) [Fintype ν] (C : ℕ) : ∃ M > 0, ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (a : ν → K),
    (∀ i, ∃ P : K[X], P ≠ 0 ∧ P.IsRoot (a i ^ M) ∧ ∀ k, Below κ a C (P.coeff k)) → ∀ i, IsAlgebraic κ (a i) := by
  classical
  refine ⟨C * Fintype.card ν + 1, by omega, fun κ K _ _ _ a h i => ?_⟩
  choose P hP root below using h
  set y := ∏ j, (P j).leadingCoeff with hy
  have y0 : y ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => leadingCoeff_ne_zero.2 (hP j)
  have key (O : ValuationSubring K) (hO : ∀ c, algebraMap κ K c ∈ O) : y ∈ O ∧ y * a i ∈ O := by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j => O.valuation (a j)) ⟨i, Finset.mem_univ i⟩
    by_cases mem : a j ∈ O
    · have ha (l) : a l ∈ O := O.mem_of_valuation_le_one _ ((hj l (by simp)).trans ((O.valuation_le_one_iff _).2 mem))
      have : y ∈ O := prod_mem fun l _ => by simpa using below l (P l).natDegree O hO 1 O.one_mem (by simpa)
      exact ⟨this, mul_mem this (ha i)⟩
    have a0 : a j ≠ 0 := fun h => mem (h ▸ O.zero_mem)
    have inv := (O.mem_or_inv_mem _).resolve_left mem
    have ha (l) : (a j)⁻¹ * a l ∈ O := by
      obtain ⟨u, hu⟩ := (O.valuation_le_iff _ _).1 (hj l (by simp))
      rw [← hu, mul_comm, mul_inv_cancel_right₀ a0]
      exact u.2
    have : ∏ l, (a j)⁻¹ ^ C * (P l).leadingCoeff * (if l = j then a l ^ (C * Fintype.card ν + 1) else 1) ∈ O := prod_mem fun l _ => by
      split_ifs
      · exact Roots.leadingCoeff_mul_mem O (root l) fun k => below l k O hO _ inv ha
      · exact mul_mem (below l _ O hO _ inv ha) O.one_mem
    have hyj : y * a j ∈ O := by
      convert this using 1
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', ← hy]
      simp only [Finset.prod_const, Finset.card_univ, Finset.mem_univ, ite_true, inv_pow, pow_succ, pow_mul]
      field_simp
    constructor
    · simpa [a0] using mul_mem hyj inv
    · simpa [mul_assoc, a0] using mul_mem hyj (ha i)
  simpa [y0] using (Roots.isAlgebraic_of_mem fun O hO => (key O hO).1).inv.mul (Roots.isAlgebraic_of_mem fun O hO => (key O hO).2)

end PCurvatureTheory.Zero
