/- Reading edition
Defines the statement that Galois elements act on representations at special points
through cyclotomic eigenvalue formulas, proves eigenvalue and valuation bounds for
matrices, and combines several inputs to establish that statement.
-/

import P.PureShimura.C.CyclotomicCharacterScalarFamilies
import P.PureShimura.V.ValuationCongruencesForFrobeniusEigenvalues
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.G
open Matrix Complex Polynomial Finset PureShimura2.L PureShimura2.hasTranslationInvariantSize
open Transfer4 (RulePiece queryKey Eqv)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)
open normProduct (ratMatrixToComplex)
open Top (TriBits)

def cyclotomicActionAtSpecialPoints (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ 𝔱 x, isAdmissibleTorusPoint D 𝔱 x → ∃ (k : TriBits) (N : ℕ), FiniteDimensional ℚ k ∧ 0 < N ∧
  ∀ (p : ℕ) [Fact p.Prime] (u : Upper p), ¬ p ∣ N → One u.v k → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : SquareMatrix D.n ℤ_[p]), IsCyclotomicCharacter2 σ z →
    CombinedMaskIndex (S.C D) σ x x a → (cartan_form_lie_y a).map u.j = 1 + ((u.j z.1.1)⁻¹ - 1) • D.bracket2 x + (u.j z.1.1 - 1) • D.pm x

variable {n : ℕ} {δ : SquareMatrix n ℚ} {b : ℂ} {z : Vec2 n ℂ}
theorem cast_aeval_matrix (P : ℚ[X]) : ratMatrixToComplex (aeval δ P) = aeval (ratMatrixToComplex δ) (P.map (algebraMap ℚ ℂ)) :=
  ((aeval_map_algebraMap ℂ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)).symm
theorem ev (h : ratMatrixToComplex δ *ᵥ z = b • z) (P : ℚ[X]) : ratMatrixToComplex (aeval δ P) *ᵥ z = aeval b P • z := by rw [cast_aeval_matrix, aeval_mulVec_eigenvector4 h, eval_map_algebraMap]
theorem cast_zero5 : ratMatrixToComplex (0 : SquareMatrix n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem mem_roots_iff_eigenvalue : b ∈ minpolyRootSet δ ↔ ∃ z ≠ 0, ratMatrixToComplex δ *ᵥ z = b • z := ⟨fun h => by
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly (ratMatrixToComplex δ) b).symm.trans
    ((congrArg (Polynomial.eval b) (charpoly_map δ (algebraMap ℚ ℂ))).trans ((eval_map_algebraMap _ b).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly δ) (mem_rootSet.1 h).2))))
  exact ⟨z, z0, by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal]⟩,
  fun ⟨z, z0, e⟩ => mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ δ, (smul_eq_zero.1 ((ev e _).symm.trans (by
    rw [minpoly.aeval, cast_zero5, zero_mulVec]))).resolve_right z0⟩⟩
theorem valuation_mulVec_le {p : ℕ} {v : RulePiece p} {A : SquareMatrix n ℂ} {r s : ℝ} (h : ∀ i j, v.ν (A i j) ≤ r) (k : ∀ i, v.ν (z i) ≤ s) (i : Fin n) :
    v.ν ((A *ᵥ z) i) ≤ r * s :=
  have hNonneg := (v.ν.nonneg _).trans (h i i)
  sum_induction (s := univ) _ (fun x => v.ν x ≤ r * s) (fun _ _ a b => (v.add7 _ _).trans (max_le a b))
    (v.ν.map_zero.trans_le (mul_nonneg hNonneg ((v.ν.nonneg _).trans (k i)))) fun c _ =>
      (map_mul _ _ _).trans_le (mul_le_mul (h i c) (k c) (v.ν.nonneg _) hNonneg)

theorem cyclotomic_action_of_inputs (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (sep : TorsionReductionRigidity) (idealUnit : FixingEndomorphismProperties) (fin : ThetaTorsionAndClosedSubgroupBounds) (good : unipotentGrowth) (S : Scheme2) (ord : EigenDecomposition S) : cyclotomicActionAtSpecialPoints S :=
    fun D hDProp 𝔱 x mt => by
  obtain ⟨k₁, _, ord⟩ := ord D hDProp
  obtain ⟨δ, sp, hDelta, P, hP⟩ := sep D 𝔱 x mt
  obtain ⟨N, hNPos, ord⟩ := ord 𝔱 x δ mt sp
  have le : D.partner x ≤ 𝔱 := sInf_le mt.1.2
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 x ⟨mt.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (mt.2 b).1 (le hb) a (le ha))⟩
  have := h₀.2.1
  have := (roots_finite2 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := minpolyRootSet δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨k, _, hkC, l⟩ : ∃ k : TriBits, FiniteDimensional ℚ k ∧ (S.C D).Support2 k x ∧ k₁ ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ) ≤ k :=
    ⟨k₀ ⊔ _, inferInstance, ⟨h₀.1, inferInstance, le_sup_left (a := k₀) h₀.2.2.1, fun i j => le_sup_left (a := k₀) (h₀.2.2.2 i j)⟩,
      le_sup_right⟩
  choose! u mk using (zilber_pink_of_orthogonal_to_both D _ k x hkC).2.1
  have nm : ∀ ψ, isFixedTorusConjugate D 𝔱 ψ → ∀ b ∈ minpolyRootSet ψ, ‖b‖ = 1 := fun ψ h => (idealUnit D x mt.1.1 ψ h.1.1 h.2.1 (realSpan_le_iff (W := LinearMap.eqLocus
    (realMatrix ψ).mulVecLin LinearMap.id).2 (fun a m => (realMatrix_mulVec_cast ψ a).trans (congrArg countable_algebraicClosure_rat (h.2.2 a m))) mt.1.2.2)).2.2.1
  have eA : ∀ {z b}, ratMatrixToComplex δ *ᵥ z = b • z → D.complexAdjoint x *ᵥ z = P.eval b • z := fun h => hP ▸ aeval_mulVec_eigenvector4 h P
  have : ∀ b, ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ (b ∈ minpolyRootSet δ → P.eval b = -I * w) := fun b => by
    by_cases m : b ∈ minpolyRootSet δ; swap
    · exact ⟨0, .inl rfl, fun x => (m x).elim⟩
    obtain ⟨z, z0, e⟩ := mem_roots_iff_eigenvalue.1 m
    have c := congrArg (· *ᵥ z) (show D.complexAdjoint x ^ 3 = -D.complexAdjoint x from ad_complex_cube (PrimeFiltrationFamily.mem_period_points_of_mem_domain mt.1.1))
    simp only [pow_three, ← mulVec_mulVec, eA e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at c
    replace c := smul_left_injective ℂ z0 c
    rcases mul_eq_zero.1 (show P.eval b * ((P.eval b + I) * (P.eval b - I)) = 0 by
      linear_combination c - P.eval b * I_mul_I) with h | h
    · exact ⟨0, .inl rfl, fun _ => by simp [h]⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, .inr (.inl rfl), fun _ => by simp [eq_neg_of_add_eq_zero_left h]⟩
    · exact ⟨-1, .inr (.inr rfl), fun _ => by simp [sub_eq_zero.1 h]⟩
  choose wt hWeightCases hw using this
  have cg := fun M m => (fin D _ k x hkC M m).1
  have mu : ∀ M, 0 < M → ∀ σ σ', Invariant2 k σ → Invariant2 k σ' → sameValueAt M (u (σ * σ') M) (u σ M * u σ' M) := fun M m σ σ' h h' =>
    cg M m _ _ _ (mk _ ((fixingSubgroup k).mul_mem h h')) ((S.C D).mul _ _ _ _ _ _ _ (mk _ h') (mk _ h))
  obtain ⟨N', hNBound, H⟩ := frobenius_action_congr_mod_prime_pow (δ := δ) (wt := wt) (k := k) (u := u) hNPos (fun b m => ⟨l (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m, by
      obtain ⟨z, z0, e⟩ := mem_roots_iff_eigenvalue.1 m
      have st : ∀ (A : SquareMatrix D.n ℝ) (c : ℂ), A.map ofReal *ᵥ z = c • z → A.map ofReal *ᵥ star z = star c • star z := fun A c h => by
        rw [← star_smul, ← h]; exact _root_.funext fun i => by simp [mulVec, dotProduct]
      have e1 := (eA (st (realMatrix δ) b e)).symm.trans ((congrArg (· *ᵥ star z) (ad_complexify x)).trans (st _ _ ((congrArg (· *ᵥ z) (ad_complexify x)).symm.trans (eA e))))
      replace e1 := smul_left_injective ℂ (star_ne_zero.2 z0) e1
      rw [show star b = b⁻¹ from (Complex.inv_eq_conj (nm δ sp.1 b m)).symm, hw b m, hw _ (inv_mem_roots_and_star_aeval (P := 0) m (nm δ sp.1 b m)).1] at e1
      exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e1.trans (by simp)))⟩)
    (fun σ h => ((S.C D).wf _ _ _ _ (mk σ h)).2.2.1) (fun M m => ⟨mu M m, (fin D _ k x hkC M m).2.imp fun E h =>
      ⟨h.1, fun σ a b => h.2 σ _ b (mk σ a)⟩⟩) fun q w nd o => by
      obtain ⟨ψ, i, e, s⟩ := ord q w _ nd (o.mono l) (mk _ o.perm_apply_eq_of_fixes_torsion)
      obtain ⟨Q, rfl⟩ := hDelta ψ i
      refine ⟨Q, fun b m => ?_, e⟩
      obtain ⟨z, z0, h⟩ := mem_roots_iff_eigenvalue.1 m
      exact ⟨nm _ i _ (mem_roots_iff_eigenvalue.2 ⟨z, z0, ev h Q⟩), s z _ _ z0 (by
        rw [ad_smul, smul_mulVec, show ad D.L ℂ (permutationTags x) *ᵥ z = _ from eA h, hw b m, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) (ev h Q)⟩
  refine ⟨k, N', ‹_›, hNBound, fun p _ U nd o σ g ζ a ch ⟨w, hwProp, ha⟩ => ?_⟩
  obtain ⟨l, H⟩ := H p U.v nd o
  have hSigma2 : Invariant2 k σ := fun c m => A.eq_self_of_valuation_approx_rat U.v g.1 (o.2 c m)
  refine matrix_eq_of_eigenvector_agreement sp.2.2.1.map ((cast_aeval_matrix _).symm.trans (by rw [minpoly.aeval, cast_zero5])) fun b z h _ => ?_
  rcases eq_or_ne z 0 with rfl | z0
  · rw [mulVec_zero, mulVec_zero]
  have m := mem_roots_iff_eigenvalue.2 ⟨z, z0, h⟩
  refine Eq.trans (b := U.j ζ.1.1 ^ wt b • z) ?_ (by
    have e := eA h
    simp only [Datum2.bracket2, Datum2.pm, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul,
      hw b m, smul_smul]
    rcases hWeightCases b with t | t | t <;> simp only [t, zpow_zero, zpow_one, _root_.zpow_neg, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_neg, neg_mul, mul_one, mul_zero, neg_neg, I_mul_I] <;> module)
  obtain ⟨c, i, c1, hEq⟩ := exists_scalar_mul_integral_poly U.v z0
  refine smul_right_injective _ (left_ne_zero_of_mul_eq_one c1) ?_
  replace h : ratMatrixToComplex δ *ᵥ (c • z) = b • c • z := by rw [mulVec_smul, h, smul_comm]
  simp only [← mulVec_smul, smul_comm c]
  generalize c • z = z at h hEq
  refine _root_.funext fun i => sub_eq_zero.1 (U.v.ν.eq_zero.1 ((U.v.ν.nonneg _).eq_of_not_lt' fun t => ?_))
  obtain ⟨J, hPowLt⟩ := exists_pow_lt_of_lt_one t (nu_lt_one U.v)
  refine hPowLt.not_ge (le_trans ?_ (pow_le_pow_of_le_one (U.v.ν.nonneg _) (nu_lt_one U.v).le J.le_succ))
  have M0 := pow_pos U.v.hp.1.pos (J + 1)
  have r1 : U.v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (U.v.ν.nonneg _) (nu_lt_one _) J.succ_ne_zero
  let κ := U.j.comp PadicInt.Coe.ringHom
  have hNormDvd : ∀ {y : ℤ_[p]}, (p : ℤ_[p]) ^ (J + 1) ∣ y → U.v.ν (κ y) ≤ U.v.ν p ^ (J + 1) := by
    rintro _ ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((U.hj _).2.trans_le y.2)
  have hCongNorm : ∀ {A B : SquareMatrix D.n ℤ}, sameValueAt (p ^ (J + 1)) A B → ∀ i j, U.v.ν ((A.map Int.cast - B.map Int.cast : SquareMatrix D.n ℂ) i j) ≤ U.v.ν p ^ (J + 1) :=
    fun {A B} h i j => by simpa using hNormDvd (y := ((A - B) i j : ℤ)) (by simpa using map_dvd (Int.castRingHom ℤ_[p]) (h i j))
  have ap : ∀ y : ℤ_[p]ˣ, U.v.ν (κ y ^ wt b) = 1 ∧ U.v.ν ((y.1.appr (J + 1) : ℂ) ^ wt b / κ y ^ wt b - 1) ≤ U.v.ν p ^ (J + 1) := fun y => by
    have hUnitNorm : U.v.ν (κ y) = 1 := (U.hj _).2.trans (PadicInt.norm_units y)
    refine ⟨by rw [map_zpow₀, hUnitNorm, _root_.one_zpow], div_zpow _ (κ y) _ ▸ nu_zpow_sub_one_le r1 ?_ _⟩
    rw [div_sub_one (U.v.ν.ne_zero_iff.1 (hUnitNorm.trans_ne one_ne_zero)), map_div₀, hUnitNorm, div_one, U.v.ν.map_sub, ← map_natCast κ, ← map_sub]
    exact hNormDvd (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))
  obtain ⟨l1, H1⟩ := H U.v.σ J _ o.perm_apply_eq_of_fixes_torsion ⟨one_pos, fun y _ h => (pow_one p).symm ▸ (U.v.fr y).2 h⟩ (A.cyclotomic_character_spec _ _) b m
  obtain ⟨-, H2⟩ := H (σ * U.v.σ) J (ζ.1.appr (J + 1) * (A.ratIndicator p U.v.σ).1.appr (J + 1)) ((fixingSubgroup k).mul_mem hSigma2 o.perm_apply_eq_of_fixes_torsion)
    ⟨one_pos, fun y _ h => by
      obtain ⟨c, m, e⟩ := U.exists_poly_derivation_extends.2 _ ((U.v.fr y).1.trans_le h)
      have := Top.RealRootApproximation.add_lt_of_lt_of_lt U.v.add7 (Top.RealRootApproximation.sub_lt_of_lt_of_lt U.v.add7 ((g.1 _).trans_lt e) e) ((U.v.fr y).2 h)
      rwa [map_sub σ, g.2.1 c m, sub_sub_sub_cancel_right, sub_add_sub_cancel, ← congrArg (y ^ ·) (pow_one p)] at this⟩
    (fun y h => (congrArg σ (A.cyclotomic_character_spec _ _ y h)).trans (by rw [map_pow, ch _ y h, pow_mul])) b m
  obtain ⟨a1, a2⟩ := ap (A.ratIndicator p U.v.σ)
  obtain ⟨hFirstBound, hSecondBound⟩ := ap ζ
  replace a2 := Top.RealRootApproximation.one_add_eq_one U.v.add7 (a2.trans_lt r1)
  rw [add_sub_cancel, map_div₀, a1, div_one] at a2
  rw [div_sub_one (U.v.ν.ne_zero_iff.1 (hFirstBound.trans_ne one_ne_zero)), map_div₀, hFirstBound, div_one] at hSecondBound
  have un : ∀ y, U.v.ν (l b * ((A.ratIndicator p U.v.σ).1.appr (J + 1) : ℂ) ^ wt b * y) = U.v.ν y := fun y => by
    rw [map_mul, map_mul, l1, a2, one_mul, one_mul]
  have ad : ∀ {y y'}, U.v.ν y ≤ U.v.ν p ^ (J + 1) → U.v.ν y' ≤ U.v.ν p ^ (J + 1) → U.v.ν (y + y') ≤ U.v.ν p ^ (J + 1) :=
    fun a b => (U.v.add7 _ _).trans (max_le a b)
  have s1 := (un _).trans_le ((valuation_mulVec_le (A := (cartan_form_lie_y a).map U.j - (w _).map Int.cast) (fun i j => (congrArg U.v.ν ((map_sub κ _ _).trans
    (congrArg (_ - ·) (map_intCast κ _)))).symm.trans_le (hNormDvd (ha _ i j))) hEq i).trans_eq (mul_one _))
  have s2 := (un _).trans_le ((valuation_mulVec_le (hCongNorm (cg _ M0 _ _ _ hwProp (mk σ hSigma2))) hEq i).trans_eq (mul_one _))
  have hEntryLe := (valuation_mulVec_le (A := (u σ (p ^ (J + 1))).map Int.cast) (fun _ _ => Top.RealRootApproximation.int_le_one U.v.add7 _) (H1 z h hEq) i).trans_eq (one_mul _)
  have hEntryBound := (valuation_mulVec_le (hCongNorm (mu _ M0 _ _ hSigma2 o.perm_apply_eq_of_fixes_torsion)) hEq i).trans_eq (mul_one _)
  have hChain := (un _).trans_le (((map_mul _ _ (z i)).trans_le (mul_le_of_le_one_right (U.v.ν.nonneg _) (hEq i))).trans hSecondBound)
  refine (un _).symm.trans_le ((congrArg U.v.ν ?_).trans_le (ad (ad (Top.RealRootApproximation.sub_le3 U.v.add7 (Top.RealRootApproximation.sub_le3 U.v.add7 (ad s1 s2) hEntryLe) hEntryBound)
    (H2 z h hEq i)) hChain))
  rw [show (u σ _ * u U.v.σ _).map (Int.cast : ℤ → ℂ) = _ * _ from Matrix.map_mul (f := Int.castRingHom ℂ)]
  simp only [sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_zpow,
    Int.coe_castRingHom]
  change _ * (_ - κ ζ ^ wt b * _) = _
  ring

end PureShimura2.AdicBranch.G
