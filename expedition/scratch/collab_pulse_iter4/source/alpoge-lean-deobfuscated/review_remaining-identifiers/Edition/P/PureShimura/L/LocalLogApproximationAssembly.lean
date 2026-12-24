/- Reading edition
Relates selected coordinate images of Lie subspaces under an embedding to weight
filtrations, deriving invariance and centralizer facts, then combines component bounds and
ideal inputs to obtain a local logarithmic approximation and separation statement.
-/

import P.PureShimura.W.WeightSpansAndTorusAlgebras

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module NumberField
open PureShimura2.LinearGroup (weights5 CorrespondenceCommutesWithCentralizer)
open PureShimura2.LT.A.K (FrameworkConditions mem_weightSum_of_eigen weightSum_le_of_eigen weightSum_mono mem_fullWeight_iff mem_adjoin_trans)
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : Datum2} {l : ℕ} [Fact l.Prime] {ι : SymplecticGrowth D₀ D} {ω : F →+* SquareMatrix D.n ℚ} {e : SquareMatrix D₀.n F}
  {P : weights5 D₀.n D.n F} {i : F →+* isPrimrecApproximation l} {ε T : SquareMatrix D.n ℚ_[l]} {T₀ : SquareMatrix D₀.n (isPrimrecApproximation l)} {𝔩 : centralizerSet D₀.n ℚ_[l]} (h : pairConsistencyIndicator ι ω e P) (t : FieldInequalityAt P i ε)
include h t
theorem pairConsistencyIndicator.cast_val_of_dvd (u : IsUnit T) (u' : T ∈ linearCombo D.L ℚ_[l]) (q : ∀ b, selectByKeyOrder P i (T *ᵥ b) = T₀ *ᵥ selectByKeyOrder P i b)
    (k : ∀ v ∈ matrixImageSpan (e.map i) 𝔩, T₀ *ᵥ v ∈ matrixImageSpan (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ lieNormalizer D₀.L (matrixImageSpan (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.boundedIntegralGeneratorData D, ∃ a ∈ 𝔩, b = ε *ᵥ toPadicSquareMatrix ω *ᵥ toPadicMatrix ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ lieNormalizer D.L 𝔥 := by
  have ind : ∀ V : centralizerSet D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ hqMem3 _ (ω f) *ᵥ hqMem3 _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.lieCenter.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ hqMem3 _ (ω f) *ᵥ hqMem3 _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, mem_centralizer_iff3.1 (h.mem_centralizer f), a, m, rfl⟩)
  have sp : Submodule.span (isPrimrecApproximation l) (selectByKeyOrder P i '' (𝔥 : Set _)) = matrixImageSpan (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((matrixImageSpan (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (selectByKeyOrder P i)) fun f a m => by
      rw [Submodule.mem_comap, t.perm_apply_eq_of_fixes_torsion, h.select_mulVec_eq_smul, h.stack]
      exact (matrixImageSpan (e.map i) 𝔩).smul_mem _ (mem_scalarSpan_of_mem m)))) (scalarSpan_le_of_mem fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.perm_apply_eq_of_fixes_torsion, h.select_mulVec_eq_smul, h.stack, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (lieNormalizer D₀.L (matrixImageSpan (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.change_support_weight_bound (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (hqMem3 _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, adCentralizer_mul_comm D.mem (ratCastMatrix_mem_adCentralizer (h.mem_centralizer f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (hqMem3 _ (ω f)), ← castMatrix_mul6, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← mem_filtration_iff2.1 u' ε t.c, ← mulVec_mulVec, (mem_range_idempotent_iff t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.hProd5 (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem pairConsistencyIndicator.exists_scaled_trace_projection {a b : Vec2 D.n ℚ_[l]} {hPrime7 hBasePointSpec} (u : ε *ᵥ b = b) (m : selectByKeyOrder P i b ∈ hPrime7 ⊔ ⨆ j > 0, wt D₀.L (selectByKeyOrder P i a) j)
    (p : hPrime7 ≤ wt D₀.L (selectByKeyOrder P i a) 0) (q : hPrime7 ≤ lieNormalizer D₀.L hBasePointSpec) : b ∈ wt D.L a 0 ⊓ lieNormalizer D.L (LinearMap.range ε.mulVecLin ⊓
      (hBasePointSpec.restrictScalars ℚ_[l]).comap (selectByKeyOrder P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', hnMem, r'⟩ := Submodule.mem_sup.1 (weightSum_le_of_eigen (wt D.L a 0 ⊔ FrameworkConditions D.L a (· > 0)) (fun j hjLe v z => hjLe.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (mem_weightSum_of_eigen s z))
    (h.mem_weightSpan_of_projection (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.mem_of_ad_kernel le_rfl (mem_weightSpace_zero_iff.1 (p c1))) (weightSum_mono (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : selectByKeyOrder P i c' - c = 0 := eq_zero_of_zero_and_positive_weight (sub_mem (mem_weightSpace_zero_iff.2 (by rw [← h.monoElt, mem_weightSpace_zero_iff.1 c2, map_zero])) (p c1)) (by
    rw [show selectByKeyOrder P i c' - c = n - selectByKeyOrder P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.projection_mem_weightSpan hnMem))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, compat_iff.2 fun v w => ⟨(mem_range_idempotent_iff t.id).2 (by rw [mulVec_ad_comm t.c, (mem_range_idempotent_iff t.id).1 w.1]), ?_⟩⟩, n', hnMem, r'⟩
  show selectByKeyOrder P i _ ∈ hBasePointSpec
  rw [h.monoElt, sub_eq_zero.1 z]
  exact compat_iff.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem local_log_approximation_and_separation (ul : CongruenceElementsCommuteWithEndos) (hTransfer45 : IdempotentEndoIsIntegral) (hCoordinateInput : IdealsHaveRegularSpanningSet) (hComponentInput : IdealsHaveFiniteOrderTwist) (component_bounds_assembly : ComponentBoundsAssembly) (re : NormalizerConjugation) (kerFixedField : boundedPrimitiveElementStatement) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (S : Scheme2) : LocalLogApproximationAndSeparation S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ subspace a h₀ hPrime7 pr targetSpace I ⟨a0, a1⟩ nz ne relativeMass n0 hl ⟨x₀, ⟨hPowMem, xa⟩, hIterBound, hBasePointSpec, s1, s2, Z₀, hTraceOrth, hTopGram, hThreeTermRatio⟩
  classical
  have c := mem_centralizer_iff3.2 pr.2.1
  have kw := affine_system_integralAut st
  have lw := uniformizationHoms_iff_mem.1 (affine_system_uniformization eq_zero_of_posDef_conj st)
  have hEmbed := isAutomorphismMatrix_map (padicAlgebraMap l) kw.1
  obtain ⟨hOneLeITwo, hAlphaLePowITwo, hLocalFactor⟩ := isAutomorphismMatrix_inv hEmbed
  obtain ⟨hYAux, -, hHorizontal, hHeightOffdiag⟩ := st.pt
  obtain ⟨T, T1, hAlgSize, hTFinOrder, hTFix, T5⟩ := hComponentInput _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ hPowMem hl.tor.1 xa hIterBound
  obtain ⟨h₁, g1, g2, s, hComp, hCompAux⟩ := hCoordinateInput _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := ad_mem_torusAlgebra (inv_mem_span_of_torus c hHeightOffdiag kw.1 a1)
  have hWMap := map_mem_centralizer2 (padicAlgebraMap l) lw
  generalize hW : W.map (padicAlgebraMap l) = rightFactor at hEmbed hOneLeITwo hAlphaLePowITwo hLocalFactor a2 hWMap
  generalize rightFactor⁻¹ = leftFactor at hOneLeITwo hAlphaLePowITwo hLocalFactor a2
  have hConjMem : ∀ M ∈ adjoin (isPrimrecApproximation l) {ad D₀.L _ a}, leftFactor * M * rightFactor ∈ adjoinAdImage (isPrimrecApproximation l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (harm.ad_mulVec_eq_conj hLocalFactor.2 hAlphaLePowITwo a ▸ a2)) (conj_mem_adjoin hAlphaLePowITwo m)
  have hTFixKer : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => hTFix v (mem_fullWeight_iff.2 (LT.A.K.mem_of_ad_kernel trivial z))
  obtain ⟨N, hNPos, hTPowN⟩ := isOfFinOrder_iff_pow_eq_one.1 hTFinOrder
  have hConjPow : (leftFactor * T * rightFactor) ^ N = 1 := by rw [TorsionApproximation.conj_pow3 hAlphaLePowITwo hOneLeITwo, hTPowN, mul_one, hAlphaLePowITwo]
  have ta : Lie.isAutomorphismMatrix D₀.L (leftFactor * T * rightFactor) := (autSubmonoid D₀.L).mul_mem ((autSubmonoid D₀.L).mul_mem hLocalFactor hAlgSize) hEmbed
  have hConjMemLin : leftFactor * T * rightFactor ∈ linearCombo D₀.L (isPrimrecApproximation l) :=
    mul_mem (mul_mem (inv_mem_centralizer hWMap hOneLeITwo) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (ad_mem_centralizer x₀)) T1)) hWMap
  have hConjFix : ∀ b ∈ 𝔱, (leftFactor * T * rightFactor) *ᵥ padicVal _ b = padicVal _ b := fun b m => by
    have z : ad D₀.L _ (leftFactor *ᵥ x₀) *ᵥ padicVal _ b = 0 := eq_zero_of_ad_eq_zero D₀.mem (by
      rw [ad_bracket_eq_commutator, harm.ad_mulVec_eq_conj hLocalFactor.2 hAlphaLePowITwo, (torusAlgebra_commute hHeightOffdiag (hConjMem _ xa) (ad_mem_torusAlgebra (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, hTFixKer, mulVec_mulVec, hAlphaLePowITwo, one_mulVec]
    rw [← one_mulVec x₀, ← hOneLeITwo, ← mulVec_mulVec, ← harm.monoElt hEmbed.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := component_bounds_assembly l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({leftFactor * T * rightFactor, ε₀} : Finset (SquareMatrix _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact torusAlgebra_entries_real re hHorizontal hHeightOffdiag (hConjMem _ (mem_adjoin_trans xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hNPos, hConjPow⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ idempotent_endo_entries_real re c pr.1 τ _ _
  obtain ⟨F, _, ignoreExtra, j', j'', tr, hEmbedProp, sp, hDown, sub⟩ := kerFixedField l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have hDescend : ∀ M ∈ ({leftFactor * T * rightFactor, ε₀} : Finset (SquareMatrix _ _)), ∃ M' : SquareMatrix D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion ignoreExtra (f a b), Matrix.ext fun a b => (hEmbedProp _).1.trans (q a b),
      Matrix.ext fun a b => (hEmbedProp _).2.trans (q a b)⟩
  obtain ⟨descMat, t1, t2⟩ := hDescend _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := hDescend ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : SquareMatrix D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, pairConsistencyIndicator (D := D) ι ω e P := exists_idempotent_splitting (isIrreducibleDatum_of_adicLift st.chartData2.2.1) (mem_centralizer_iff3.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, ad_map_ringHom, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := idempotent_endo_scalar D₀.mem c pr.1 pr.2.2 (map_mem_centralizer j' q)
    rw [adCentralizer_mul_comm D₀.mem c (map_mem_centralizer j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, hEps⟩ := h.exists_heightConductorBound j'
  obtain ⟨ε', hEpsPrime⟩ := h.exists_heightConductorBound j''
  have pl := h.bracket2 hTransfer45 hEps pr.2.2
  obtain ⟨X, quarterMin⟩ := h.quarterMin
  obtain ⟨hWitness⟩ := nonempty_extensionData_of_span quarterMin h.height_bound_of_growth_and_placement
  obtain ⟨t, q, hConj, hHom, hFinOrder, hFix⟩ : ∃ t, P * hqMem3 F t = descMat * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ linearCombo D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.activeTorusProduct (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, mem_filtration_iff2.1 hConjMemLin _ c])) (LinearGroup.SpecialPointFixing.isHom_intMatrixToReal j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hNPos, inj (((map_pow j'.mapMatrix descMat N).trans ((congrArg (· ^ N) t1).trans hConjPow)).trans
        (map_one j'.mapMatrix).symm)⟩) hHorizontal fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [mapMatrix_mulVec, t1, map_ratVec, hConjFix b m])
  have hGuarded := hWitness.ex_integral_automorphism lw kw
  obtain ⟨hOneLe, -, hConjugationSpec⟩ := isAutomorphismMatrix_inv hGuarded.1
  have hConjMem2 : hWitness.ex _ W * toPadicSquareMatrix t * (hWitness.ex _ W)⁻¹ ∈ linearCombo D.L ℚ_[l] := mul_mem (mul_mem (hWitness.ex_mem_centralizer lw) (ratCast_mem_centralizer hFinOrder)) (inv_mem_centralizer (hWitness.ex_mem_centralizer lw) hOneLe)
  have hSelectConj : ∀ i : F →+* isPrimrecApproximation l, descMat.map i = leftFactor * T * rightFactor → ∀ b, selectByKeyOrder P i ((hWitness.ex _ W * toPadicSquareMatrix t * (hWitness.ex _ W)⁻¹) *ᵥ b) = T *ᵥ selectByKeyOrder P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.select_ex_mulVec hWitness lw, show toPadicSquareMatrix t = hqMem3 _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← coordMap_apply2, r,
        ← mulVec_mulVec, ← hW, ← h.select_ex_mulVec hWitness lw, hW, mulVec_mulVec b, hOneLe, one_mulVec, mulVec_mulVec, ← mul_assoc, hOneLeITwo, one_mul]
  have ignoreExtra : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ selectByKeyOrder P j' b = w := fun w m u =>
    h.lift hEps (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((mem_range_idempotent_iff pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := ignoreExtra h₀ (by simp) hl.inducedMap.1
  obtain ⟨Z, hZ, rfl⟩ := ignoreExtra Z₀ (by simp) (s1 hTraceOrth).1
  refine ⟨D, ι, ε, t, hWitness.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (hBasePointSpec.restrictScalars ℚ_[l]).comap (selectByKeyOrder P j'), h', Z,
    ⟨⟨h.scaleChain, h.quarterMin, pl, h.height_bound_of_growth_and_placement⟩, ⟨hConj, hHom, uniformizationHoms_iff_mem.2 (ratCast_mem_centralizer hFinOrder), hFix, hGuarded, uniformizationHoms_iff_mem.2 (hWitness.ex_mem_centralizer lw), hWitness.ex_mul_embedding_eq lw⟩, ⟨⟨ε', h.bracket2 hTransfer45 hEpsPrime
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.ext_fixes_invariant hEps h1 hl.inducedMap.2.1, ?_, ⟨⟨Z, hZ⟩, hTraceOrth⟩, fun z => hTopGram (by rw [z, map_zero]), h.empty2 hEps hZ hThreeTermRatio,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [adCentralizer_mul_comm D.mem hEps.c hEpsPrime.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((hEpsPrime.ker _).1 (h.trace_zero_on_real_span hEps hDown b)).trans (zero_mulVec b).symm)
  · refine h.cast_val_of_dvd hEpsPrime ((hGuarded.1.1.mul (hHom.isUnit.map (TorsionApproximation.ratMatrixCastHom ℚ_[l]))).mul hConjugationSpec.1) hConjMem2 (hSelectConj _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.diagonal_equalizer_stable (mem_adjoin_trans xa T1) (compat_iff.1 (n0 a0))
    · refine fun z => ne (eq_range_of_le c pr.1 pr.2.2 nz (scalarSpan_le_of_mem fun _ _ => ⟨_, rfl⟩) fun v => T5 _ idealizer_isLieSubalgebra (fun v => ?_) ⟨v, rfl⟩)
      have := hTFixKer (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← ad_endo_mulVec_comm c, (mem_range_idempotent_iff pr.1).1 hPowMem, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ selectByKeyOrder P j' b = selectByKeyOrder P j' b → (hWitness.ex _ W * toPadicSquareMatrix t * (hWitness.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      hEps.inj (by rw [mulVec_mulVec, ← mem_filtration_iff2.1 hConjMem2 _ hEps.c, ← mulVec_mulVec, u]) u ((hSelectConj _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (hTFixKer _ (LT.A.K.ad_swap_eq_zero (mem_weightSpace_zero_iff.1 (hl.inducedMap.2.2.1 ((hl.tor.2.1 x₀).1 ⟨hPowMem, xa⟩).1).2)))⟩
    · exact ⟨(mem_range_idempotent_iff hEps.id).1 m.1, f _ ((mem_range_idempotent_iff hEps.id).1 m.1) (hTFix _ (s1 m.2).2)⟩
  · refine h.exists_scaled_trace_projection hEps (by rw [mulVec_mulVec, hEps.id]) ?_ (hl.inducedMap.2.2.1.trans inf_le_right) s2
    rw [hEps.perm_apply_eq_of_fixes_torsion, show toPadicMatrix ι = hqMem3 _ ι from rfl, h.stack]
    exact hl.le.1 (relativeMass (mem_scalarSpan_of_mem m))
  · exact h.exists_iterated_contraction hEps g2 (fun w m => ignoreExtra w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (hComp w m).1)) (fun a m => (hComp a m).2) hCompAux
  · obtain ⟨g, rfl⟩ := LAdicBoundedSubgroup.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [reindexRat_mul]
    exact LAdicBoundedSubgroup.generalPosition_smul g (h.gen ul hEps pl sub hYAux.1 (st.chartData2.2.2.1 ▸ st.chartData2.1.1) m m')
end PureShimura2.E7
