/- Reading edition
Treats the one-variable case by extracting a monomial order and using stability to derive
a height bound for a polynomial.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem single_variable_height_case : PositivityReduction := by
  intro hO hS L Ω K _ _ _ _ _ t x ht hx B hB P hPMem hfP
  have := hx.closed
  obtain ⟨⟨o, -⟩, -⟩ := hO 1
  let e := Pi.basisFun K (Fin 1)
  let G : Finset (Fin 1 → K) := Finset.univ.biUnion fun i => (1 : Finset K).image (· • e i)
  have hch : IsLeadingDivisorBasis L Ω o G e (fun _ => finsetDivisor K (1 : Finset K)) :=
    isLeadingDivisorBasis_of_diagonal (L := L) (Ω := Ω) o e (fun _ => 1) (fun _ => hasNonzero_one)
  have hs1 : MutuallyComparable L Ω (finsetDivisor K (1 : Finset K)) 0 := fun V _ => by rw [budget_valClosure_one, budget_zero]
  have h1 : ∀ E, B (finsetDivisor K (1 : Finset K)) E = 0 := fun E => by
    rw [hB.symm, LinearlyEquivalent.right hB hs1.toMvPolynomial3 E, map_zero]
  set N := finsetDivisor K (1 : Finset K) + P with hN
  have hfN : B (eval2 K t) N = B (eval2 K t) P := by
    rw [hN, map_add, hB.symm (eval2 K t), h1, zero_add]
  have hNN : B N N = B P P := by
    rw [hN, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, hB.symm P, h1]; ring
  have hmono : ∀ m : ℕ, mono (fun _ : Fin 1 => N) (Finsupp.single 0 m) = (m : ℚ) • N := fun m => by
    simp [mono]
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB (Fin 1 → K) (Fin 1) o G e _ hch ⟨0⟩ P
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / B (eval2 K t) P + 2 * |C| / B P P + 1)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 ≤ |C| / B (eval2 K t) P := div_nonneg (abs_nonneg _) hfP.le
    have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) hPMem.le
    linarith
  have hCLt : |C| < m * B (eval2 K t) P := by
    have : |C| / B (eval2 K t) P < m := by
      have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) hPMem.le
      linarith
    rwa [div_lt_iff₀ hfP] at this
  have hTwoCLt : 2 * |C| < m * B P P := by
    have : 2 * |C| / B P P < m := by
      have : 0 ≤ |C| / B (eval2 K t) P := div_nonneg (abs_nonneg _) hfP.le
      linarith
    rwa [div_lt_iff₀ hPMem] at this
  have hSingle : VolumeUpperBound o m {Finsupp.single (0 : Fin 1) m} := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨by simp, fun β hβ _ => ?_⟩
    rw [Finset.mem_singleton]
    refine Finsupp.ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simpa [Fin.sum_univ_one] using hβ
  have hmo : ∀ α ∈ ({Finsupp.single (0 : Fin 1) m} : Finset (Fin 1 →₀ ℕ)),
      mono (fun i => finsetDivisor K (1 : Finset K) + P) α = (m : ℚ) • N := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    exact hmono m
  obtain ⟨φ, hφ, hsym⟩ := hC m _ hSingle (fun α hα => by
      rw [hmo α hα, map_smul, Rat.smul_def, hfN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C]) (by
      rw [Finset.sum_congr rfl fun α hα => by rw [hmo α hα], Finset.sum_singleton, Finset.card_singleton]
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def, hNN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C])
  have hG : (G : Set (Fin 1 → K)) = {e 0} := by
    ext w
    simp [G]
  have hImagePow : (toMvPolynomial3 e '' (G : Set (Fin 1 → K))) ^ m = {X 0 ^ m} := by
    rw [hG, Set.image_singleton, Set.singleton_pow]
    simp [toMvPolynomial3, e]
  have hMem := mem_span_of (hsym ⊤ over_top)
  rw [hImagePow, Submodule.mem_span_singleton] at hMem
  obtain ⟨a, ha⟩ := hMem
  have ha0 : a ≠ 0 := by rintro rfl; exact hφ (by rw [← ha, zero_smul])
  have hCoeffEq : φ.coeff (Finsupp.single 0 m) = a := by
    rw [← ha, coeff_smul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  have hE : Vojta L Ω ((m : ℚ) • P) := by
    refine effective_iff_exists_valuation_le.mpr ⟨a, ha0, fun V hV => ?_⟩
    have h2 := map_mem_of_mem (lcoeff K (Finsupp.single (0 : Fin 1) m)) (hsym V hV)
    rw [hImagePow, Set.image_singleton] at h2
    have h3 : lcoeff K (Finsupp.single (0 : Fin 1) m) (X 0 ^ m) = 1 := by
      rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    rw [h3] at h2
    have h4 := valuation_le_of_mem_closure (S := {1}) (γ' := 1) (fun s hs => by rw [Set.mem_singleton_iff.mp hs, map_one]) h2
    rwa [lcoeff_apply, hCoeffEq, mul_one] at h4
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.ne'
  have := effective_qsmul_of_nonneg (q := 1 / (m : ℚ)) (by positivity) hE
  rwa [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
