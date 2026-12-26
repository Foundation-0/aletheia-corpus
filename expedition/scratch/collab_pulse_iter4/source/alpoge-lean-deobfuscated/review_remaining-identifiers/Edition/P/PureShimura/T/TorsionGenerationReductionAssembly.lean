/- Reading edition
Combines atypical framework bounds, theta matrix arithmetic, Lie domain properties,
auxiliary generator inputs, and finiteness hypotheses to establish the torsion generation
reduction property.
-/

import P.PureShimura.P.PadicLogarithmLimitsAndLieSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.BoundedRepresentation
open Matrix Complex PureShimura2.L PureShimura2.HasPermutationExpansion W Ab PadicInt IntermediateField
open AdicBranch.M hiding ad_map_ringHom comp_mulVec_map
open AdicBranch (IsIntegralAutomorph CombinedMaskIndex cartan_form_lie_y)
open E (ComplexSubfield)

theorem gen (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (base : Siegel2.ThetaBaseExistence) (a1 : Siegel2.NormalizedThetaGaloisExistence) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (overflow_le_bucket_capacity : F.SpecialLieStructure)
    (minLie : F.MinimalLieDomainProperties) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hk : LinearGroup.ProjectiveHeightLaws) (hOrderAux : LinearGroup.HasPermutationExpansion) (sk : LinearGroup.GaloisConjugationStatement) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (S : Scheme2) : TorsionGenerationReduction S := by
  intro _ _ fx dim pl plAux re sp _ s0 ht rk aeval_mul_of_eigen hMollify D y k l hl P i U 𝔢 d
  have hFixedRational : ∀ c : ℂ, (∀ σ : IsIntegralAutomorph, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (plAux D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, aeval_mul_of_eigen⟩ := aeval_mul_of_eigen D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, aeval_mul_of_eigen⟩ := aeval_mul_of_eigen y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (overflow_le_bucket_capacity D U y d.2.1.1).1.choose_spec
  refine exists_pow_eval_lower_bound fx hFixedRational d m (kl _ _ d).1 (kl _ _ d).2.1 h (hMollify D y k l P i).2.1 (hMollify D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (ringHom_comp_cast_eq P.j x).symm (exists_lift_embedding P dim (rk D y k 𝔢 i d.1 l x p))) (exists_unipotent_conjugation P dim pl fin ht i)
    (fun N B n1 hISupEqMax sampleDegrees hPeriod hPeriodAlt => ?_) _ rfl
  have mk : ∀ σ ∈ hgLe2 k₁, ∃ (a : SquareMatrix D.n ℤ_[l]), ∃ u v, CombinedMaskIndex (S.C D) σ y y a ∧ (S.C D).GaloisCompatibleData σ y y u ∧ Siegel2.GaloisCompatibleData σ τ τ v ∧
      Siegel2.CongruentMod 3 (v 3) 1 ∧ CongruenceCompatible U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := exists_padic_rep_of_fixed_field (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := aeval_mul_of_eigen σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have hZetaMem : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, hK3Le, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := exists_adic_lift_intertwining P s (C := S.C D') hk hOrderAux sk (p _ hZetaMem) v1 v2 (exists_padic_matrix_of_reductions v1).choose_spec
      exact (map_div₀ σ _ _).trans (LinearGroup.CoordinateAgreement.ratio_eq_of_proportional2 (((S.C D').ex 3 σ three_pos dvd_rfl (p _ hZetaMem)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').Support2 k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, hK3Le hZetaMem, fun a b => r₃ (a, b)⟩
  obtain ⟨E, hESpec, dp⟩ := deep l fin i
  obtain ⟨E', hEPrimeSpec, hDiffOn⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := exists_field_trivial_level l1 routing_lower_bound base a1 hThetaAux24 c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (blockProjectionMatrix (p := l) (j := 2))
  have hChartAnti : ∀ {k k' : ComplexSubfield}, k ≤ k' → hgLe2 k' ≤ hgLe2 k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (imageLieSubalgebra h.re) ⟨inferInstance, fun σ p =>
    (op σ (hChartAnti (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (endoRange_isFlat l1 h.re) (endoRange_le_partner overflow_le_bucket_capacity h ((minLie D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := height_bound_of_growth_and_placement P l1 routing_lower_bound (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := hChartAnti (le_sup_left.trans le_sup_left) p
    have p₁ := hChartAnti (le_sup_left.trans hK3Le) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (hChartAnti (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := exists_padic_matrix_of_reductions (l := l) v1
    obtain ⟨e, he⟩ := exists_factor_of_reduction_eq ((hb 2).trans ((Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (dim l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨hScaledNOneLe, -, hNOneLeCapacity⟩ := (dim l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, hDomainMul, mu, hWidthBound, hTwoMulDistLe, hAlgebraicCoord⟩ := mk σ p₁
    obtain ⟨x, x1, -, hXSpec⟩ := exists_log_generator P dim hDomainMul (hChartAnti le p₁) (dp σ (hChartAnti (le_sup_left.trans le_sup_right) p) a hDomainMul)
    obtain ⟨a', ma', hAPrimeSpec⟩ := exists_adic_lift_intertwining P s (C := S.C D') hk hOrderAux sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', hXPrimeMem, -, y2⟩ := exists_log_generator P dim ma' p₃ (hDiffOn σ (hChartAnti (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, map_mem_adjoin (B := B) (s := {Λ}) P.j (fun _ e => e ▸ hPeriodAlt _ (mem_lie_closed_of_derivation s hFixedRational v1.src n1 hISupEqMax sampleDegrees hPeriod ((hMollify D' _ k₃ l P i').1.1 y2)
      (log_limit_commutator P hXPrimeMem hNOneLeCapacity fun z _ => ⟨mem_rationalSpan_iff_forall_functional.2 fun _ => trivial, hAPrimeSpec z⟩)) _ hXSpec (log_limit_commutator P x1 hNOneLeCapacity fun z q => ⟨restrictedStabilizer P hAuxInput13 d.2.1 hDomainMul q,
        intertwines_on_degreeBlock P hAuxInput13 d.2.1 c.factorial_ne_zero int hDomainMul mu (blockStatement_reduction_eq l1 routing_lower_bound ⟨v, v1, v2, hb⟩ hWidthBound hTwoMulDistLe) hAlgebraicCoord z q⟩))
      (hScaledNOneLe ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (complexSpan_le_iff (W := B.toSubmodule.comap (guardedPhi ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := complexSpan_le_iff.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← ratCast_intVector_eq, complexify_ratCast2, linearExtension_ratCast]
    exact Set.mem_of_eq_of_mem (by simpa [Siegel2.intToRat] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end PureShimura2.BinaryPolynomial2.BoundedRepresentation
