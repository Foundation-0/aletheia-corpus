/- Reading edition
Combines automorphism, system and lifting hypotheses into a single assembled statement
about level structures and prime valuations, with the precise conclusion depending on
undefined predicates.
-/

import P.Siegel.S.SymplecticCongruenceIterates
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace

theorem frobenius_main_assembly (theta_values_galois_transform : GaloisConjugationStatement) (isActiveSlot : orbitTransitivityUpToScale) (aut : F.domainAutomorphismProperties) (sys : AdaptedProfileScheme) : RamifiedDigitRelation := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, hFixed, rk⟩ n0 a p lp lt v1 hPiZeroIff hPiNeZero hValPi hEntrywise hLocalCondition la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have hLPos := lp.pos
  have : NeZero l := ⟨hLPos.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := theta_scheme_and_arithmetic sys hLPos hτ n0
  rw [← Nat.cast_mul] at v1
  have hValFactor := valuation_natCast_eq_one_of_dvd O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := valuation_natCast_eq_one_of_dvd O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π hLPos
  have t0 : t ≠ 0 := by rintro rfl; exact hPiNeZero (zero_pow hLPos.ne')
  have ta := (ValuationGaloisDescent.isAlgebraic_of_mem_base k hPiZeroIff).of_pow hLPos
  obtain ⟨q, q0, hQSpec⟩ := ValuationGaloisDescent.exists_nat_valuation_lt_one2 O (ValuationGaloisDescent.isAlgebraic_of_mem_base k hPiZeroIff) hPiNeZero hValPi
  rw [map_pow] at hValPi hEntrywise hLocalCondition
  have hValTLtOne : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' hLPos.ne').1 hValPi
  obtain ⟨σ, fx, hSigmaSpec, ne⟩ := ValuationGaloisDescent.exists_poly_derivation_extends k (ValuationGaloisDescent.isAut_of aut) O q0 hQSpec ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) hValTLtOne lp.one_lt).not_ge (e ▸ hEntrywise b hb (e ▸ hValTLtOne))
  have pr := isPrimitiveRoot_ex_inv hLPos
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ hPiZeroIff, div_self hPiNeZero])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, hUSpec, κ, hκ⟩ := theta_values_galois_transform g M lv σ c₀ τ hτ τ hτ n0 (fx _ hFixed) fun c => fx _ (rk c₀ c)
  have hThirtyTwoLSqPos : 0 < 32 * l ^ 2 := by positivity
  have hUThirtyTwoCongrOne : CongruentMod 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact matrix_congr_trans (mk.action_entry_compatible _ _ (by omega) this) (matrix_congr_of_dvd this hUSpec)
  have cm := centralizer_congr (mk.action_entry_compatible (2 * l * l) _ hThirtyTwoLSqPos ⟨16, by ring⟩) (isActiveSlot g σ τ u 𝔥 N₀ v mk
    (.inl (matrix_congr_trans (mk.action_entry_compatible 4 32 (by norm_num) (by norm_num)) (matrix_congr_of_dvd (by norm_num) hUThirtyTwoCongrOne))) a p _ (by positivity))
  replace hUThirtyTwoCongrOne := matrix_congr_trans (matrix_congr_symm (mk.action_entry_compatible _ _ hThirtyTwoLSqPos (Dvd.intro _ rfl))) hUThirtyTwoCongrOne
  have hUThirtyTwoLSq : depth4 (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ hThirtyTwoLSqPos
    have p1 := isPrimitiveRoot_ex_inv hThirtyTwoLSqPos
    rw [aut_fixes_root_of_unity_of_unit hSigmaSpec (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, hValFactor]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), ValuationGaloisDescent.ex_intCast] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (ex_ne_zero _), ← h1, mul_inv_cancel₀ (ex_ne_zero _)])
    exact matrix_congr_trans h2 (ValuationGaloisDescent.matrix_congr_iff_exists_smul.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ hThirtyTwoLSqPos dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, hReductionSpec⟩ := gather_invertible (K := l) (matrix_congr_of_dvd ⟨32 * l, by ring⟩ hUThirtyTwoLSq)
  obtain ⟨m, lm, hm⟩ := exists_pow_eq_one_mod_prime lp (by simp; omega) (IsUnit.of_mul_eq_one _ hReductionSpec)
  obtain ⟨N, hN⟩ := ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 (ValuationGaloisDescent.congr_mul_of_odd lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [matrix_congr_iff_exists_smul] at hUThirtyTwoCongrOne ⊢; rw [map_pow, hUThirtyTwoCongrOne, map_one, one_pow]) (matrix_congr_refl _ _)
    (by rw [matrix_congr_iff_exists_smul, map_pow, pow_mul, hm, one_pow, map_one]))
  have hHPowEq : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have hHModTwoLSq : depth4 (2 * l * l) h := matrix_congr_of_dvd ⟨16, by ring⟩ hUThirtyTwoLSq
  have it : ∀ n x, σ^[n] (modular_uniform_below_budget l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * modular_uniform_below_budget l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ hFixed, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have hExPowEqOne : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (isPrimitiveRoot_ex_inv (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    level_lift_condition hLPos (hHPowEq ▸ symplectic_pow hHModTwoLSq _) (hHPowEq ▸ centralizer_pow hHModTwoLSq cm _), fun b η D j ⟨hJCondition, hJBound⟩ => ?_⟩
  · have hLNotDvdM : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have hLNotDvdEight : ¬ l ∣ 8 := fun e => hLNotDvdM (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   hLNotDvdEight fun e => hLNotDvdM (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [hLocalCondition, ← pow_mul, ← pow_mul] at hJBound
    obtain ⟨c, s, hs, e⟩ := pairModel_property (q := toFamily2 (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) hSigmaSpec lp hValFactor t0 ta
      (algebraic_theta_values M0 d hLPos S (fun c => ValuationGaloisDescent.isAlgebraic_of_mem_base k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [hHPowEq, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', hExPowEqOne, one_pow, one_pow, one_mul, e1, ValuationGaloisDescent.apply_add_four_mul_smul S, ← ValuationGaloisDescent.intToComplex_eq_ex_pow hLPos.ne']
        congr 1
        refine ValuationGaloisDescent.char_eq_of_congr S (8 * toFamily2 (N *ᵥ b) η + 8 * toFamily2 (N *ᵥ η) b + 4 * l * toFamily2 (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, ValuationGaloisDescent.pairing_add_left4, ValuationGaloisDescent.pairing_add_right2, ValuationGaloisDescent.pairing_smul_left4, ValuationGaloisDescent.pairing_smul_right4]
        ring) hJCondition hJBound
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end Siegel2.FrobeniusInputs
