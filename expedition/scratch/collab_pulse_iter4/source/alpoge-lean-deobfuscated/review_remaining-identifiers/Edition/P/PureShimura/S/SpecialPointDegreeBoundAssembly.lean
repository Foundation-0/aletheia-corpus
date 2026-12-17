/- Reading edition
Combines Galois, inertia, height and Frobenius estimates with a semisimple stabilizer
hypothesis to prove that special points satisfy a level bound polynomial in the degree of
their field of definition.
-/

import P.PureShimura.F.FrobeniusFrameConstructionAtSpecialPoints
import P.PureShimura.S.SpecialPointLevelAndFinitenessReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open Matrix Module Complex PureShimura2.L PureShimura2.Top.U IntermediateField
open hasTranslationInvariantSize (IsIntegralAutomorph minpolyRootSet)
open Transfer4 (RulePiece)
open normProduct (IsBoundedIsogeny)
open Siegel2 (NonzeroScalarProportional)
open LinearGroup.CoordinateAgreement (add_le_pow_of_le_pows pow_le_pow_mul6)

def FrobeniusEigenvalueCompatibility (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : RulePiece p) x δ, c < p → PadicFrobeniusLift.tailComplementSum v → v.σ ζ = ζ →
  D.IsSpecialPoint x → IsAdmissibleFrobenius D v x δ → ∀ x' u, (S.C D).GaloisCompatibleData v.σ x x' u → ∃ α, (∃ j, IsBoundedIsogeny D D (p ^ j) α) ∧ normProduct.translateWitt α x = x' ∧
    ∀ d β, Nat.Coprime d p → IsBoundedIsogeny D D d β → normProduct.translateWitt β x' = x → ∀ (z : Vec2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • permutationTags x) *ᵥ z = (k : ℂ) • z → normProduct.ratMatrixToComplex (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def stabilizerSemisimpleUnitRoots : Prop := ∀ (D : Datum2), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → realMatrix δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ minpolyRootSet δ, ‖b‖ = 1

theorem IsFixedByInertia.isFixedByInertia_union {Y Y' M M' T} (h : IsFixedByInertia Y M) (h' : IsFixedByInertia Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : IsFixedByInertia (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem proportional_of_ratio_eq {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : IsIntegralAutomorph} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    NonzeroScalarProportional (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem exists_le_mul_log_add_two_pow (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 hN h1 h2 h3 => ?_⟩
  obtain ⟨l1, hL2⟩ := hLogThree2 hN
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 hN.ne')] at t
  have hLogLe := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have hDLe : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have theta_mem_projective_cone : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (pow_le_pow_mul6 (by positivity)
    (le_trans (by linarith) (add_le_pow_of_le_pows x0 (add_le_pow_of_le_pows x0 (natCast_le_pow_of_two_le x0 C₀) x1) hDLe)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (pow_le_pow_mul6 (by positivity)
    (pow_le_pow_mul6 (by positivity) ((mul_le_mul theta_mem_projective_cone x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (natCast_le_pow_of_two_le x0 C) (pow_le_pow_mul6 (by positivity) y2 2) (by positivity) (by positivity))
theorem valuation_mul_le_one3 {p : ℕ} (v : RulePiece p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (hasTranslationInvariantSize.nu_lt_one v).le (by have := abs_le.1 h; omega)
theorem translateWitt_mul3 {D : Datum2} (α β : SquareMatrix D.n ℚ) (x) : normProduct.translateWitt (α * β) x = normProduct.translateWitt α (normProduct.translateWitt β x) :=
  (congrArg (· *ᵥ x) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec _ _ _).symm
theorem translateWitt_inv_cancel {D : Datum2} {α β : SquareMatrix D.n ℚ} (h : α * β = 1) (x) : normProduct.translateWitt α (normProduct.translateWitt β x) = x :=
  (translateWitt_mul3 α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) realMatrix_one).trans (one_mulVec x))

theorem degree_bound_of_framework_inputs (a2 : Siegel2.F.GaloisTransitivity) (dyadic_theta_dependence2 : Siegel2.ThetaAndLieBounds.ValuationBoundStatement) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (hFieldBound7 : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (hInertiaBound : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (ch : E.BoundedFrobeniusPrime) (pl : PadicFrobeniusLift.CoordinateDenominatorBound)
    (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (idealUnit : stabilizerSemisimpleUnitRoots) (S : Scheme2) (fr : FrobeniusEigenvalueCompatibility S) {D : Datum2} (hTop14 : Top.IsVariableOrZero D) : SpecialPointLevelBound S D := by
  classical
  obtain ⟨c₀, ζ, hNeZero52, fr⟩ := fr D hTop14
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, hfNeZero, hIRoot, hZetaRoot, hZeta3Root⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro hNeZero52 a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := exists_fixedByInertia (f.rootSet_finite ℂ) (fun σ _ => hasTranslationInvariantSize.mem_rootSet_of_galois σ) fun a m => ⟨f, hfNeZero, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := eq_zero_of_zsmul_eq_zero dyadic_theta_dependence2 f1 hFieldBound7 hInertiaBound ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (killingMatrix2 D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (killingMatrix_det_ne_zero2 D); positivity
  obtain ⟨a, nm⟩ := exists_le_mul_log_add_two_pow (D.n.factorial * (D.n + 1) ^ D.n * (killingMatrix2 D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := dyadic_theta_dependence2.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (overflow_le_bucket_capacity D _ x (compatible_of_admissible (admissible_minimal_subspace cm.1))).1
  have hFindSpec := Nat.find_spec ex
  have hFindMin := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at hFindSpec hFindMin
  refine ⟨N, ⟨_, admissible_minimal_subspace cm.1, (admissible_minimal_subspace cm.1).2.1, hFindSpec⟩, g _ _ ?_⟩
  have hSetEq : {a | ∃ σ i, logHeight2 x σ i = a} = (fun q : Vec2 D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (logHeight2 x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have hFinite := (logHeight_range_finite_card_le cm).1.prod (Set.finite_univ (α := Fin D.n))
  have hDvd : (2 * D.n).factorial * (N * (killingMatrix2 D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (killingMatrix2 D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (hSetEq.symm ▸ hFinite.image _ : {a | ∃ σ i, logHeight2 x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard hSetEq).trans_le ((Set.ncard_image_le hFinite).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (logHeight_range_finite_card_le cm).2 (by simp))))) _))
    (fun σ a m => m.imp (hasTranslationInvariantSize.mem_rootSet_of_galois σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.isFixedByInertia_union (conjugates_fixed_off_level cm hFindSpec) (((dvd_mul_right _ _).mul_right _).mul_right N) hDvd (mul_pos C0 hFindSpec.1))
  have hSubset := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, logHeight2 x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, logHeight2 x σ i = a}) = K at *
  have hXMem : ∀ i, permutationTags x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (hSubset (.inl hIRoot))) (hSubset (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : RulePiece p) (h : ¬ p ∣ _ * N ∧ hasTranslationInvariantSize.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.perm_apply_eq_of_fixes_torsion _ (hSubset (.inl hZeta3Root)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.perm_apply_eq_of_fixes_torsion _ (hSubset (.inl hZetaRoot))) cm
        (reg2 cm hFindSpec v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans hDvd)) K
          (hSubset (.inl hIRoot)) hXMem h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, hStepP, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, hStepAlt, α', ⟨j', hα'⟩, rfl, hStepSpec3⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ hStepP.2.1 _ hStepAlt.2.1).1 (orthogonal_trans2 (orthogonal_trans2 (orthogonal_symm3 hStepP.2.2)
    (proportional_of_ratio_eq (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) hStepAlt.2.2)
  replace eγ : normProduct.translateWitt α' x = normProduct.translateWitt (castMap2 γ) (normProduct.translateWitt α x) := eγ.trans (congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) _).symm
  obtain ⟨β, hβ, hBetaSpec⟩ := exists_inverse_height hα
  obtain ⟨β', hβ', hBetaPrimeSpec⟩ := exists_inverse_height hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : normProduct.translateWitt (β' * castMap2 γ) (normProduct.translateWitt α x) = x := by rw [translateWitt_mul3, ← eγ, translateWitt_inv_cancel hBetaPrimeSpec]
  have hInvMul : castMap2 γ⁻¹ * castMap2 γ = 1 := (cast_integral_matrix_inv_products γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (absoluteProjectiveHeight_mul hβ' (congruence_mem_projective_height_one lv hγ)) e1
  replace hStepSpec3 := hStepSpec3 _ _ (by simpa using co.pow_left j) (absoluteProjectiveHeight_mul hβ (congruence_mem_projective_height_one lv (inv_mem hγ)))
    (by rw [translateWitt_mul3, eγ, translateWitt_inv_cancel hInvMul, translateWitt_inv_cancel hBetaSpec])
  have hη := absoluteProjectiveHeight_mul (absoluteProjectiveHeight_mul hβ' (congruence_mem_projective_height_one lv hγ)) hα
  have hProdOne : β * castMap2 γ⁻¹ * α' * (β' * castMap2 γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 hBetaPrimeSpec, one_mul, mul_assoc, ← mul_assoc _ (castMap2 γ), hInvMul, one_mul, hBetaSpec]
  rw [← translateWitt_mul3] at e1
  generalize β' * castMap2 γ * α = η, β * castMap2 γ⁻¹ * α' = η' at *
  obtain ⟨s, hS⟩ := idealUnit D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse hProdOne).ne_zero e1
  have hAux := ad_commute_of_fixed hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ minpolyRootSet η) => (mem_minpoly_rootSet_iff_eigenvalue.1 m).elim fun z w => exists_eigenvector_small_eigenvalue (ad_cube_eq_self cm.1 _) (eigenspace_invariant_of_commute hAux a) w.2 w.1
  obtain ⟨A, hA⟩ := mem_all_valuation_iff_integral.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, hEFirst, hESecond, E2⟩ := additional_joint_input_proof a2 s hS v v' (fun a m => let ⟨u, u1, u0, k, k1_2, k2⟩ := ev a m; valuation_mul_le_one3 v k1_2 (fα u k a u0 k2 u1))
    (fun a m => by
      obtain ⟨u, u1 : hqMem3 ℂ η *ᵥ u = a • u, u0, k, k1_2, k2⟩ := ev a m
      have t := congrArg (hqMem3 ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← castMatrix_mul6, hProdOne, castMatrix_one4, one_mulVec, mulVec_smul] at t
      have := hStepSpec3 u k a⁻¹ u0 k2 ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((hS a m).trans_ne one_ne_zero))).2 t.symm)
      exact valuation_mul_le_one3 v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (ad_cube_eq_self cm.1 (.refl ℂ)) hAux
      fun u k u0 _ u1 hPowEq => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (hasTranslationInvariantSize.nu_lt_one v).ne
        ((fα u k a u0 hPowEq u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 hPowEq u1⟩))
  obtain ⟨N', n1, hNSpec⟩ := den cm hFindSpec (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) hEFirst (by rw [iSmulAd, ← ad_smul]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos hFindSpec.1 ((hFindMin N' hNSpec).trans n1) hESecond le

theorem exists_integralSize_of_supported {D : Datum2} (C : D.ThetaFamilyData) {k y} (h : C.Support2 k y) : ∃ η, C.HasIntegralHeightBound k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := exists_common_denominator40 (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem degree_bound_of_top_case (en : Top.boundedAffineSubspaceLift) (dg : Top.HeightTransfer4) (cd : Top.kernelBoundTransfer) (S : Scheme2) (h : ∀ D, Top.IsVariableOrZero D → SpecialPointLevelBound S D) (D : Datum2) : SpecialPointLevelBound S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := exists_integralSize_of_supported _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, shiftDerivation_eq_bot_iff.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← functional_comp_ad_mulVec, ← realMatrix_mulVec_cast, mulVec_mulVec, l.lieCenter.1, zero_mulVec, comp_zero_vec]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (realMatrix α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← functional_comp_realMatrix_mulVec]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, ad_add, add_mulVec, mulVec_add, mulVec_add, c, ← IsAdjointIntertwiner.monoElt l.lie, shiftDerivation_eq_bot_iff.1 cm.2, shiftDerivation_eq_bot_iff.1 l.lieCenter.2, ad_mul_vec_antisymm, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have theta_mem_projective_cone : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (natCast_le_pow_of_two_le x0 b) (le_add_of_nonneg_right zero_le_two) hFinrankNonneg (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows x0 theta_mem_projective_cone x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows x0 y2 x1) c)
end PureShimura2.ZilberPinkStatement2
