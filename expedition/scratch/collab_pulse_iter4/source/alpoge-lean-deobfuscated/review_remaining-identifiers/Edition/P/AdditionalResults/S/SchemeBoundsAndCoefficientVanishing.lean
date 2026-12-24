/- Reading edition
Bounds valuations of products built from Jacobians and embeddings at places, then produces
heights and coefficient vanishing certificates that assemble into the target statement.
-/

import P.AdditionalResults.J.JacobianHeightValuationBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.JacobianHeightBounds
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem weighted_sum_mem_valuationSubring (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (pow : UniformBounds2.GenericCompositumExists) (diag : UniformBounds2.ValuationExtensionToProducts) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (hFirstHomog : TranscendenceBasisWithDualDerivations t D₀) (hSecondHomog : TranscendenceBasisWithDualDerivations y D) (hFiniteClosure4 : FinitenessOverClosure Ω R) (gt : GeneralType2 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (hTransU : IsTranscendenceBasis k u) (hTransW : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : IsIndependentCompositum ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : Good k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ IsValuationUniformizer O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (map_log_jacobian_det D₀ u) * map_log_jacobian_det D w ^ (n + 1)) ^ m) ∈ O := by
  have := charZero_of_algebra k Ω
  obtain ⟨firstSurvivor, hFirstSurvives⟩ := exists_homogeneousCoefficients hDualDerivations hFirstHomog.fg hTransU
  obtain ⟨secondSurvivor, hSecondSurvives⟩ := exists_homogeneousCoefficients hDualDerivations hSecondHomog.fg hTransW
  have hFirstNe := (logJacobian_eq_mul hDualDerivations hFirstHomog hFirstSurvives).1
  have hSecondNe := (logJacobian_eq_mul hDualDerivations hSecondHomog hSecondSurvives).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R hSecondHomog.fg hFiniteClosure4 L _ ι P
  have hFg := FinitelyGeneratedExtension.trans hFirstHomog.fg fL
  obtain ⟨E, hE⟩ := exists_homogeneousCoefficients hDualDerivations fL (tb κ y hSecondHomog.tb)
  obtain ⟨survivorField, hSurvives⟩ := exists_homogeneousCoefficients hDualDerivations hFg (isTranscendenceBasis_sum_elim hFirstHomog.tb hE.tb)
  obtain ⟨D₁, f₁⟩ := exists_homogeneousCoefficients hDualDerivations hFg (isTranscendenceBasis_sum_elim hTransU (tb κ w hTransW))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w secondSurvivor hFirstHomog.fg hTransU hSecondSurvives hFiniteClosure4 gt O i₀ hd n L ι P
  have e := mul_prod_mem_pow (fun _ => AlgHom.id Ω R) a φ p β (map_log_jacobian_det D₀ u) (map_log_jacobian_det D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' hO => ?_
  obtain ⟨hOValid2, -, -, -, le, -⟩ := hAdaptedBasisProps k L hFg _ O' _ _ hO.1
  obtain ⟨x, hx, q⟩ := good survivorField hSurvives O' hOValid2
  have hb := height_map_le_of_comap_eq (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← hO.2 0]
    simp) hβ
  have hBetaNe8 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((height_pos _ _).trans_le hb)
  have hx1 : O'.valuation (map_log_jacobian_det D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact jacobian_val_le_of_perm_bound x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' hO D₁ f₁ _ _ trivial (hx _))
  rw [(logJacobian_eq_mul hDualDerivations hSurvives f₁).2 x, det_eq_block_det rel hFirstHomog hE hSurvives, scale2 hSecondHomog ι hE] at q
  rw [mul_prod_mem_pow, div_mem_iff_valuation_le4 _ (mul_ne_zero (pow_ne_zero _ hBetaNe8) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hFirstNe)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 hSecondNe)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem exists_ne_zero_taggedIndex_inv_height_pow (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (pow : UniformBounds2.GenericCompositumExists) (split_coordinate_weight : UniformBounds2.adaptedBasisOverFieldTower) (diag : UniformBounds2.ValuationExtensionToProducts)
    (wp : ExistsGrowthSections k) (hFirstHomog : TranscendenceBasisWithDualDerivations t D₀) (hSecondHomog : TranscendenceBasisWithDualDerivations y D) (hFiniteClosure4 : FinitenessOverClosure Ω R) (gt : GeneralType2 Ω R) (g₀ : GeneralType2 k Ω)
    (f' : TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, TaggedIndex D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := charZero_of_algebra k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D hFirstHomog.fg hFirstHomog.tb hSecondHomog hFiniteClosure4 gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (hundred_le_lam k Ω hFirstHomog.fg τ t D₀ hFirstHomog _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R hSecondHomog.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O hOValid2 => ?_⟩
  obtain ⟨β, -, hBetaNe8, eβ⟩ := exists_mem_valuation_eq_height (Sum.elim b b') (O.comap (algebraMap Ω R))
  have hBetaMapNe : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 hBetaNe8
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    height_map_le_of_comap_eq _ rfl ((ht_mono_of_range_subset (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine height_bound_inv_of_mul_valuation (β := algebraMap Ω R β ^ N) ?_ (pow_pos (height_pos _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases hJacobianOrBasis k R f'.fg _ _ D' f' O hOValid2 with h | ⟨v, i, hWitness, -⟩
  · exact height_bound_pow_of_unit_bounds h (by positivity) _
  rcases split_coordinate_weight k Ω R f'.fg τ κ t v O i hFirstHomog.tb hWitness with o | ⟨u, w, i₀, hd, hd₀, hWeight24, hTransW⟩
  · have hRightPair : IsDiscreteValuationRingOver Ω O := ⟨hOValid2.1, o⟩
    refine ((extended_coefficients_agree rel hSecondHomog f').2 O hRightPair _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ boundedSubmodule2 D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show HasLogJacobianValuationBound D O _ _ 1 by
      simpa using heightConductorBound_prod Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O hRightPair)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (HasLogJacobianValuationBound.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨firstSurvivor, hFirstSurvives⟩ := exists_homogeneousCoefficients hDualDerivations hFirstHomog.fg hd₀.1
  obtain ⟨secondSurvivor, hSecondSurvives⟩ := exists_homogeneousCoefficients hDualDerivations hSecondHomog.fg hTransW
  have hFirstNe := (logJacobian_eq_mul hDualDerivations hFirstHomog hFirstSurvives).1
  have hDetMapNe : algebraMap Ω R (map_log_jacobian_det D₀ u) ≠ 0 := (map_ne_zero _).2 hFirstNe
  have hSecondNe := (logJacobian_eq_mul hDualDerivations hSecondHomog hSecondSurvives).1
  have hSpecFirst := (hAdaptedBasisProps k Ω hFirstHomog.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (map_log_jacobian_det D₀ u) ^ m₁ ∈ O := by
    have := ((hLocalJacobian k Ω hFirstHomog.fg τ t D₀ hFirstHomog _ hSpecFirst).2.1 u i₀ m₁ s _ hd₀ hWeight24).1 (hs _ hSpecFirst)
    rw [le_inv_mul_iff₀ (height_pos _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, div_mem_iff_valuation_le4 _ (pow_ne_zero m₁ hDetMapNe)] using valuation_map_le_of_comap2 (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (div_mem_iff_valuation_le4 _ hBetaMapNe).2 ((map_one _).trans_le ((one_le_height7 _ _).trans hb))
  have h1 := fun p => weighted_sum_mem_valuationSubring hDualDerivations hAdaptedBasisProps rel pow diag hFirstHomog hSecondHomog hFiniteClosure4 gt hd hd₀.1 hTransW P good (β := β) (p := p)
    ((ht_mono_of_range_subset (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := det_eq_block_det rel hFirstHomog hSecondHomog f' u w
  by_cases un : IsValuationUniformizer O (algebraMap Ω R (u i₀))
  · have hProdNe := mul_ne_zero hDetMapNe hSecondNe
    refine heightConductorBound_of_div_mem (hAdaptedBasisProps k R f'.fg _ O _ _ hd).2.1 (e ▸ hProdNe) (sum_option_split O hBetaMapNe (by simp) hDetMapNe hSecondNe (e ▸ hProdNe) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ hProdNe)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := exists_better_jacobian hDualDerivations hAdaptedBasisProps f' hd un n
    exact heightConductorBound_of_div_mem p q (sum_option_split O hBetaMapNe (hd.1.1.ne_zero (.inl i₀)) hDetMapNe hSecondNe q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem one2 (model : UniformBounds2.GeneralTypeHasCertificate) (init : UniformBounds2.SubFamilyProductsHaveGrowth) (hFirstHomog : TranscendenceBasisWithDualDerivations t D₀) (hSecondHomog : TranscendenceBasisWithDualDerivations y D) (hFiniteClosure4 : FinitenessOverClosure Ω R) (gt : GeneralType2 Ω R)
    (f' : TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), TaggedIndex D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := charZero_of_algebra k Ω
  obtain ⟨M, x, θ, e, N, hModel⟩ := model Ω R hSecondHomog.fg κ y D hSecondHomog gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D hFirstHomog.fg hFirstHomog.tb hSecondHomog hFiniteClosure4 gt M x θ e N hModel 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : IsIndependentCompositum fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ toFamily2 Ω g by
    rw [hg, SubFamily, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have hZCompat : TranscendenceBasisWithDualDerivations (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert homogeneous_coefficients_comp_equiv f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, hModel.pos, hModel.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O hOValid2 => ?_⟩
  obtain ⟨j, rfl⟩ := hModel.mem hf
  rw [← ha]
  refine sum_mem (S := boundedSubmodule2 D' e _ k hOValid2.2) fun i _ => ?_
  have h := height_bound_of_comp_equiv ε (hc R _ P (fun _ => i) _ hZCompat O hOValid2)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (ht_mono_of_range_subset ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact valuation_le_inv_height (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem main_of_components7 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (pow : UniformBounds2.GenericCompositumExists) (split_coordinate_weight : UniformBounds2.adaptedBasisOverFieldTower)
    (model : UniformBounds2.GeneralTypeHasCertificate) (init : UniformBounds2.SubFamilyProductsHaveGrowth) (diag : UniformBounds2.ValuationExtensionToProducts) : UniformBounds2.GeneralTypeTransitivityFromCriterion := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb hSecondHomog hFiniteClosure4 gt g₀
  obtain ⟨D₀, hFirstHomog⟩ := exists_homogeneousCoefficients hDualDerivations fg tb
  obtain ⟨D', f'⟩ := exists_homogeneousCoefficients hDualDerivations (FinitelyGeneratedExtension.trans fg hSecondHomog.fg) (isTranscendenceBasis_sum_elim tb hSecondHomog.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := one2 model init hFirstHomog hSecondHomog hFiniteClosure4 gt f'
  obtain ⟨M, G, hM, hG⟩ := exists_ne_zero_taggedIndex_inv_height_pow hDualDerivations hAdaptedBasisProps hJacobianOrBasis hLocalJacobian rel hundred_le_lam pow split_coordinate_weight diag wp hFirstHomog hSecondHomog hFiniteClosure4 gt g₀ f' b' (c + 1)
  refine (hundred_le_lam k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero hM t0) fun O hOValid2 => ?_
  obtain ⟨β, mem, -, eβ⟩ := exists_mem_valuation_eq_height (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine height_bound_inv_of_mul_valuation ?_ (height_pos _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), HasLogJacobianValuationBound D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O hOValid2).mul (hθ f q O hOValid2)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (height_pos _ _) _).ne']
  have o := (map_one O.valuation).trans_le (one_le_height7 (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (valuation_le_inv_height _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end UniformBounds2.JacobianHeightBounds
