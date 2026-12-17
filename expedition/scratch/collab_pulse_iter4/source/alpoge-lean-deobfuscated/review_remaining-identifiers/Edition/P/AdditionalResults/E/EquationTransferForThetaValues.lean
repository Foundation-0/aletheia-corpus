/- Reading edition
Eliminates a variable from bounded integer polynomials with controlled growth, and uses
generic points of the Siegel space to transfer algebraic relations among theta ratios to
all admissible points.
-/

import P.AdditionalResults.B.BoundedDefiningEquationsStatement
import P.Siegel.A.AuxiliaryResultAssembly
import P.Siegel.I.IntegralHullHeightBounds

set_option autoImplicit false
namespace GrowthBounds.Q
open MvPolynomial Siegel2 Siegel2.FrobeniusProjectiveFiltration

theorem exists_dehomogenization (p1 : FrobeniusProjectiveFiltration.hMulBound6) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : HasPermutationExpansion P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ HasPermutationExpansion Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hAbsLe9 : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have hNormalizedEval := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((HasPermutationExpansion.C _).mul HasPermutationExpansion.one2).mono (Nat.zero_le _) hAbsLe9) fun i => ((HasPermutationExpansion.C _).mul (HasPermutationExpansion.X i)).mono le_rfl hAbsLe9)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at hNormalizedEval
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) hNormalizedEval.symm))

theorem gen (hBlockLie2 : BlockLieProducts) (a2' : SecondAuxIndex) (p2 : F.BinaryPolynomial2) (hMatrixHeight2 : DefiningMatrixHeightBound) (al : LieDomainAlgebraicityAndIrreducibility) (exists_theta_specialSet : ThetaSpecialSetSpecification) {g M : ℕ}
    {𝒯 : Finset (Finset (LayeredIndex g M))} (lv : GradingRep g M 𝒯) (g1 : NormalizedThetaGaloisAtLevel g M) {c₀ : LayeredIndex g M}
    {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (h0 : thetaConstantAtLevel M τ c₀ ≠ 0) : ∃ p ∈ siegelProof g, thetaConstantAtLevel M p c₀ ≠ 0 ∧
      (∃ j : AnalyticUniformization.archimedeanSum g → LayeredIndex g M, AlgebraicIndependent ℚ (valueRatio M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (LayeredIndex g M) F.AlgNumbers,
        aeval (valueRatio M c₀ p) Q = 0 → ∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 → aeval (valueRatio M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (exists_theta_specialSet g M _ lv g1).sub _ (exists_theta_specialSet g M _ lv g1).top
  obtain ⟨hFirstSpec, hSecondSpec⟩ := p2 _ _ _ _ _ (hMatrixHeight2 g M _ lv)
  obtain ⟨p, hp, ge⟩ := hFirstSpec _ F.AlgNumbers s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : thetaConstantAtLevel M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (thetaConstantAtLevel M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.AlgNumbers.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨hCZeroSpec, hCZeroBound⟩ := (hSecondSpec s2 F.AlgNumbers (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at hCZeroSpec hCZeroBound
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, IsAdmissibleExtension 𝔰 p ∧ domain2 𝔰 = siegelProof g ∧ hFinMod 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((hBlockLie2 g p).2.2.2 hp).2.2 | exact ((hBlockLie2 g p).2.2.2.2 hp).2.2
  obtain ⟨b1, b2, -⟩ := (hBlockLie2 g p).2.1 𝔰 a1
  have hAlgebraicRelation := ((al g M _ lv).1 𝔰 p b1).2
  rw [← b2, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at hAlgebraicRelation
  obtain ⟨j, hj⟩ := (hCZeroBound (Fintype.card (AnalyticUniformization.archimedeanSum g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) hAlgebraicRelation.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.AlgNumbers).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (hCZeroSpec.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem equation_transfer_proof (hBlockLie2 : BlockLieProducts) (a2' : SecondAuxIndex) (p2 : F.BinaryPolynomial2) (hMatrixHeight2 : DefiningMatrixHeightBound) (al : LieDomainAlgebraicityAndIrreducibility) (exists_theta_specialSet : ThetaSpecialSetSpecification) (p1 : FrobeniusProjectiveFiltration.hMulBound6) : ThetaRatioEquationsOfThetaAndDefiningEquations :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ HasPermutationExpansion.one2.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, hAbsLe9⟩ := gen hBlockLie2 a2' p2 hMatrixHeight2 al exists_theta_specialSet G.grading_rep G.is_galois_of_algebraic_alg_closed h1 h2
  obtain ⟨hTagBound, b1, b2⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.scaled_adjoint_product_nonneg; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.pairSub (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.of_nat2 (j := j) (R := b) h
  have n1 := le_E_one_of_Le G.hundred_le_lam (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have hFirstEstimate := le_E_one_of_Le G.hundred_le_lam (((l 2 8 (by norm_num)).mul ((Le.pairSub G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have hSecondEstimate := (le_E_one_of_Le G.hundred_le_lam ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have hEFiveCompLeEEight : E 5 (E 1 b) ≤ E 8 b := (E_comp 5 1 b).trans_le (E_mono_index (by norm_num) b)
  have hEOneLarge := G.hundred_le_lam.E 1
  have hGUpper := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (LayeredIndex g M)) _ (fun o => o.elim ζ (valueRatio M c₀ p)) (some ∘ j) R hEOneLarge (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((HasPermutationExpansion.X _).pow _).sub2 (HasPermutationExpansion.one2.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.vanishing_polynomial_linear_combination fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, hEvalEq⟩ := exists_dehomogenization p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast hSecondEstimate), (hEvalEq _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / thetaConstantAtLevel M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [valueRatio, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, hMapZEqZeta⟩ : ∃ z : F.AlgNumbers, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : LayeredIndex g M → ℂ) (P : MvPolynomial (Option (LayeredIndex g M)) ℤ), aeval (fun o : Option (LayeredIndex g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (LayeredIndex g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans hMapZEqZeta).symm fun i => (aeval_X (R := F.AlgNumbers) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.AlgNumbers) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono hEFiveCompLeEEight (pow_le_pow_right₀ one_le_two hEFiveCompLeEEight), fun τ a b P h => (e _ P).trans (hAbsLe9 _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => b2 x fun P h' => c2 _ h P (b1 p a1 a2 P h')⟩

end GrowthBounds.Q
