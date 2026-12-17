/- Reading edition
Bounds l-power iterates of matrices near the identity and combines kernel limits with
prior inputs to find a prime and Galois element giving the transfer property.
-/

import P.PureShimura.P.PadicProjectionsAndRootFields

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
variable {n l : ℕ} [Fact l.Prime] {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {R : CompatibleLAdicSystem C k y} {σ : hgLe2 k}

theorem norm_pow_prime_pow_sub_one_le {g : SquareMatrix n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖) (j : ℕ) : ‖g ^ l ^ j - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p := ih.trans (pow_le_of_le_one hrZeroCond.le trace_duality_and_real_span.le j.succ_ne_zero)
    obtain ⟨c, d, e⟩ := one_add_pow_eq (p.trans trace_duality_and_real_span.le) l
    rw [add_sub_cancel] at e
    rw [pow_succ l, pow_mul, e, add_assoc, add_sub_cancel_left, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ_[l]]
    exact norm_add_le_of_le4 ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left ih hrZeroCond.le))
      ((norm_mul_le _ _).trans (mul_le_mul (d.trans p) ih (norm_nonneg _) hrZeroCond.le))
theorem pow_mem_congruence_of_dvd {P N j : ℕ} (h : σ ∈ B.K R P) (o : 0 < N) (d : N ∣ P ^ j) : σ ^ N ∈ B.K R N := fun l _ => by
  obtain ⟨i, m, a, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.ne' l (Fact.out : l.Prime).ne_one
  rw [map_one, Nat.cast_mul, norm_mul, norm_natCast_eq_one_of_not_dvd4 a, mul_one, Nat.cast_pow, norm_pow, hNBoundReal (by positivity)]
  rcases i with _ | i
  · exact norm_sub_le_of_le_of_le (norm_and_inv_le_one (B.haAux7 R l _)).1 quintic_arith_bound
  · have := (norm_pow_prime_pow_sub_one_le (((hNBoundReal (norm_nonneg _)).1 (map_one (R.ϱ l) ▸ h l)).trans (norm_natCast_anti_dvd ((Fact.out : l.Prime).dvd_of_dvd_pow
      (((dvd_pow_self l i.succ_ne_zero).mul_right _).trans d)))) (i + 1)).trans (pow_le_pow_of_le_one hrZeroCond.le trace_duality_and_real_span.le (Nat.le_succ _))
    rw [map_pow, pow_mul]
    exact (norm_pow_sub_one_le2 (this.trans (pow_le_one₀ hrZeroCond.le trace_duality_and_real_span.le)) m).trans this
theorem eq_of_taggedMatrixLimit {u} {g : SquareMatrix D.n ℚ_[l]} (m : C.GaloisCompatibleData σ.1 y y u) (h : HasTaggedMatrixLimit u g) : g = R.ϱ l σ :=
  tendsto_nhds_unique h (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [norm_sub_rev, show (u (l ^ j)).map Int.cast = toPadicSquareMatrix (queryKey (u (l ^ j))) from (ratCast_intCast_matrix _).symm]
    exact ((hNBoundReal (norm_nonneg _)).1 ((R.lim σ u m l).2 _ (pow_pos (Fact.out : l.Prime).pos j))).trans (norm_le_of_prime_pow_dvd dvd_rfl)) mem_roots_map_of_eval_eq_zero))
theorem exists_scaled_trace_projection {V : centralizerSet n ℚ_[l]} {A : SquareMatrix n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := Submodule.map_le_iff_le_comap.2 s
  obtain ⟨E, hE⟩ : ∃ E : V.map A.mulVecLin ≃ₗ[ℚ_[l]] V.map A.mulVecLin, ∀ x, (E x).1 = A *ᵥ x.1 := ⟨.ofInjectiveEndo
    (A.mulVecLin.restrict fun x m => ⟨x, le m, rfl⟩) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, x, m, rfl⟩ e; exact Subtype.ext (h x m (congrArg Subtype.val e)))), fun _ => rfl⟩
  let Z := (E.symm.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ A.mulVecLin.restrict (p := V) fun x m => ⟨x, m, rfl⟩).toContinuousLinearMap
  refine ⟨max 1 ‖Z‖, le_max_left _ _, fun x m => ⟨Z ⟨x, m⟩, le (Subtype.mem _), (Z.le_opNorm ⟨x, m⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩⟩
  rw [mulVec_sub, ← hE, ← hE, sub_eq_zero]
  exact (congrArg Subtype.val ((congrArg E (E.apply_symm_apply _)).trans (E.apply_symm_apply ⟨_, x, m, rfl⟩))).symm
variable (R) in
def GaloisRealizationCondition (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (e : SquareMatrix D.n ℂ) (K : ComplexSubfield) (𝔰 : centralizerSet D.n ℂ) (N : ℕ) (s : hgLe2 k) (ω : SquareMatrix D.n ℂ) : Prop :=
  ∀ p (v : RulePiece p) (σ : hgLe2 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ → logT p M → N ∣ M →
    boundFn D.L e (hMem8 (queryKey (w M).1))⁻¹ ∧ ∃ τ ∈ hgLe2 K, ∃ g ∈ neatCompatibleMonoid D.L e, isTwistedConj D.L e 𝔰 (intervalProjection2 e 𝔱) τ ω ((hMem8 (queryKey (w M).1))⁻¹ * g * 1)
theorem one2 (slotDegree : LocalGaloisTwistExistence) (ap : LocalIntegrality2) (hDiagInput : CentralizerConjugacyUnderPerturbation) (unipotentCriterion_holds : UnipotentCriterion) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (ta : FixesCombinedOffsets) (sl : BoundedSymplecticDiagonalization) {U t B₀ e 𝔰 ω} {K K' : ComplexSubfield}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, indexMap2 x ∈ lAdicLieSpan l C k y) (G : FrameworkConditions D y U t B₀) (realSquareMatrix : IsConjugateAtLevel D (toFamily2 D U)) (F : IsEquivariantEmbedding D U e) (hFrobenius3 : eligible D.L e 𝔰)
    (m : ω ∈ goodSet4 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (levelStepCount : K ≤ K') (eK : ∀ i j, e i j ∈ K') (baseChangeSubmodule : ∀ ν ∈ exists_lattice_matrix_factorization D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (hRPos17 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (hgLe2 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, GaloisRealizationCondition R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨scaleChain, -, -, sc, hSc, -⟩ := (st D U y G.map9.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, admissibleSet, hModLoc, hTau, hChoiceProp, m₀, z₀, g₀, i₀, t₀⟩ := (slotDegree D.n).choose_spec D.L e 𝔰 (killing_det_ne_zero D.mem) scaleChain hFrobenius3 ω m K' r fd hRPos17 eK baseChangeSubmodule
  obtain ⟨a, hNormLe, m₁, z₁⟩ : ∃ a : Vec2 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ admissibleSet ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ admissibleSet := by
    obtain ⟨j, hj⟩ := (eventually_norm_pow_mul_lt (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, comp_smul5 (κ := ν.κ) _ a₀ ▸ admissibleSet.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [comp_smul5, ad_smul, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ relativeMass))
  choose e' he using fun i j => hTau _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, hVMem⟩ : ∃ V : centralizerSet D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← comp_mulVec]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have hPiMem : ∀ b, π *ᵥ b ∈ V := fun b => by rw [hVMem, comp_mulVec, mulVec_mulVec, scaleChain.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [hVMem, Lie.monoElt, comp_ad_mulVec2, mulVec_mulVec, ← scaleChain.2.2.1 _ ((hVMem a).1 p), ← mulVec_mulVec, (hVMem b).1 q]
  have A₀ := boundFn_of_mem_closure i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have hAMem : a ∈ V := by rw [hVMem, ← e₀]; exact idempotent_fixes_image A₀ ((hFrobenius3.1 _).1 p₀).1
  have hInf : ∀ b ∈ V ⊓ tensor2 D.L a, ν.κ ∘ b ∈ admissibleSet := fun b q => z₁ _ ((hVMem b).1 q.1) ((comp_ad_mulVec2 _ _).symm.trans (hK6.2 q.2))
  obtain ⟨β, hBeta, hβ⟩ := exists_scaled_trace_projection (sV a hAMem) fun x p q => by
    have i := boundFn_inv A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, idempotent_fixes_image i ((hVMem x).1 p), comp_ad_mulVec2, ad_equivariant i ((hVMem a).1 hAMem) ((hVMem x).1 p), j]
    have := mulVec_eq_zero_of_sq_separable (hFrobenius3.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a hAMem x p), hK6.2 q, mulVec_zero])
    exact hK6.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, hXZero, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, BoxInputIndex D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.mem_of_algebraMap_mem_span (B := ℂ) (intervalProjection_le (U := U) (fun b q => ?_) (hSc.ge ⟨_, (hVMem a).1 hAMem⟩))
    rw [← comp_ratCast_eq (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (comp_mem_of_span _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, hAlg13, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, comp_mulVec, B.padic_cast_map_eq_complex, mulVec_mulVec, hz, smul_mulVec, ← comp_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, mem_fixing_subgroup_iff2.2 f⟩,
      eq_of_taggedMatrixLimit (R := R) (σ := ⟨ρ, mem_fixing_subgroup_iff2.2 f⟩) mk lm ▸ hAlg13⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, hModLoc, fun G₀ finiteIndex => ?_⟩
  have := hrZeroCond (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.haAux7 R l) finiteIndex x₀ hXZero (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, hFirst, hTwoLe⟩ := ((eventually_norm_pow_mul_lt (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M hM cn h lv hNoPrimeFactor => ?_⟩
  obtain ⟨W, -, hWProps, -, hW, hExistsPoint⟩ := exists_ladic_alignment_matrix hIgnore st hNormSmul R G realSquareMatrix F hM h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans hNoPrimeFactor) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.map9.1.1 F T le
  obtain ⟨a', c, hAlg13, c0, hC⟩ := hs _ (B.haAux7 R l σ) fun i i' => ((B.congr_iff_mem_kernel.2 cn l i i').trans (norm_le_of_prime_pow_dvd dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := hDiagInput _ D.L l ⟨_, D.mem⟩ V β a hAMem _ (hPiMem a') sV hBeta hNormLe (fun b q b' q' => hK6.1 (by
    obtain ⟨u, u1, hLeMul3⟩ := t₀.1.ge (hInf b q)
    obtain ⟨u', hMemCover2, u4⟩ := t₀.1.ge (hInf b' q')
    refine (comp_ad_mulVec2 (κ := ν.κ) _ _).trans ?_
    rw [← hLeMul3, ← u4]
    exact (ad_equivariant A₀ ((hFrobenius3.1 _).1 u1).1 ((hFrobenius3.1 _).1 hMemCover2).1).symm.trans (by rw [((hFrobenius3.1 _).1 hMemCover2).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at hC
    nlinarith [mul_le_mul_of_nonneg_left (A.norm_mulVec_le2 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have hCommute := fun g (g1 : IsCongruenceAdjointElement D.L V g) => commuting_of_small (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    ad_map_ringHom ν.κ b ▸ scaleChain.2.2.1 _ ((hVMem b).1 q)
  obtain ⟨x1, hx1Spec⟩ := hExistsPoint M lv
  have hFromW := mul_inv_and_inv_mul_of_isUnit hWProps.1.1.1
  rw [← B.padic_cast_map_eq_complex ν.κ]
  refine ⟨boundFn_inv x1.boundedNormalizedHeight, τ, mem_fixing_subgroup_iff2.2 fun b q => let ⟨c, u⟩ := hTau b (levelStepCount q); u ▸ hChoiceProp c, _, mul_mem (mul_mem (x1.inner_frame_apply_eq_matrix_sum unipotentCriterion_holds hWProps (norm_sub_rev W _ ▸
    hx1Spec ((pow_dvd_pow _ hTwoLe).trans hNoPrimeFactor))) ((hCommute g g1).inner_frame_apply_eq_matrix_sum unipotentCriterion_holds (hCommute 1 A.one_mem7) (A.norm_sub_one_le_sq g1))) i₀, ?_⟩
  convert transfer_after_mul hChoiceProp hFrobenius3 ca' A₀ t₀ (hWProps.inv2.mul (hCommute g g1)) (intervalProjection_le fun b q => ?_) using 1
  · rw [← map_inv_of_isUnit2 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (mul_inv_and_inv_mul_of_isUnit x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, hFromW.1, one_mulVec]⟩
  have u1 : a'' ∈ hsCompat l 𝔱 := (mulBound T).le (mem_tensor_iff2.2 (by
    have := ad_mulVec_eq_zero_of_fixed3 hAlg13 (hW _ ((T.ker _).1.2 (ad_mulVec_self _)))
    rw [ad_smul, smul_mulVec, smul_eq_zero_iff_right c0, ← harm.monoElt hWProps.1.1.2] at this
    rw [ad_mul_vec_antisymm, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 hWProps.1.1.1).ne_zero this, neg_zero]))
  have hLeMul3 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [comp_mulVec, comp_mulVec, mulVec_mulVec, mulVec_mulVec, hWProps.boundedNormalizedHeight.2.1]
  have hMemCover2 := fun b (q : b ∈ hsCompat l 𝔱) => (ca'.1 _).1 ⟨_, comp_mem_complexify (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨hPiMem (W *ᵥ indexMap2 b), hK6.1 ((comp_ad_mulVec2 (κ := ν.κ) _ _).trans (by
    rw [hLeMul3, hLeMul3]
    exact (ad_equivariant hWProps.boundedNormalizedHeight (hMemCover2 _ u1).1 (hMemCover2 _ (cast_mem_padicSpan q)).1).symm.trans ((congrArg _ ((hMemCover2 _ (cast_mem_padicSpan q)).2 _ ⟨_, comp_mem_complexify u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, hInf c' i, ?_⟩
  rw [mulVecLin_apply, ← comp_mulVec, ← mulVec_mulVec, show g *ᵥ c' = _ from j', comp_mulVec, hLeMul3, mulVec_mulVec, map_inv_of_isUnit2 hWProps.1.1.1, (mul_inv_and_inv_mul_of_isUnit hWProps.boundedNormalizedHeight.1).2,
    one_mulVec, comp_ratCast_eq]

theorem main_of_inputs5 (slotDegree : BoundedFrobeniusPrime → LocalGaloisTwistExistence) (ap : LocalIntegrality2) (hDiagInput : CentralizerConjugacyUnderPerturbation) (unipotentCriterion_holds : UnipotentCriterion) (hPrimeBound11 : GaloisTwistNormalization) (wf : WellFormed) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (ta : FixesCombinedOffsets) (sl : BoundedSymplecticDiagonalization)
    (S : Scheme2) : ZetaZerosReduction S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ hBZero G e K G₀ F fd finiteIndex => ?_⟩
  by_cases h : ∃ p, ∃ v : RulePiece p, ∃ E x w 𝔱 δ₀, HasPrimeLocalData (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, hFrobenius3, -, -, hSl, sF⟩ := sl D U y e 𝔱 _ z f d G.map9.1.1 F T le
  have scaleChain := ((st D U y G.map9.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, hOmega, hOmegaAux⟩, -⟩ := (wf D.n).choose_spec D.L e _ (killing_det_ne_zero D.mem) scaleChain hFrobenius3
  haveI := (kerFixedField T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (hgLe2 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, GaloisRealizationCondition R U t e K (intervalProjection2 e 𝔱) N s ω := by
    clear hOmegaAux
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r hrZeroCond
      obtain ⟨l, lp, hModLoc, a⟩ := one2 (R := R) (slotDegree ch) ap hDiagInput unipotentCriterion_holds hIgnore hNormSmul st ta sl (rk D y k U hBZero G.map9.1) G (ty D U y G.map9.1).1 F hFrobenius3 (hOmega (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (hSl i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) hrZeroCond
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => hOmega (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos hrZeroCond lp.pos)
      have hPos := Nat.mul_pos lp.pos P0
      refine ⟨l * P, hPos, (lp.coprime_iff_not_dvd.2 hModLoc).mul_left cp.coprime_mul_right_right, fun G₀ finiteIndex => ?_⟩
      obtain ⟨j, g, hJ, hg⟩ := a _ (Subgroup.index_inf_ne_zero finiteIndex (B.kernel_index_le R hPos).1)
      obtain ⟨N, i, diagScale, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero finiteIndex (B.kernel_index_le R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left diagScale)
      have p1 := zpow_mem (pow_mem_congruence_of_dvd hJ.2 (Nat.pos_of_dvd_of_pos diagScale (pow_pos P0 i)) (diagScale.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (pow_mem_congruence_of_dvd hJ.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have hGDecomp : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (diagScale.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem hJ.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv hNoPrimeFactor => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans hNoPrimeFactor)
        rw [hGDecomp]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.congruenceSubgroup_le_of_dvd (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans hNoPrimeFactor)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, diagScale, s, ms, hs⟩ := a G₀ finiteIndex
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos diagScale (pow_pos P0 j), fun p v σ E x w hwSpec δ₀ q n c h => fin hPrimeBound11 scaleChain hFrobenius3 hOmegaAux fun ω m =>
    ⟨boundFn_one, hs ω m p v σ E x w hwSpec δ₀ _ q (B.congr_iff_mem_kernel.1 c) h (logT_three_mul v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
