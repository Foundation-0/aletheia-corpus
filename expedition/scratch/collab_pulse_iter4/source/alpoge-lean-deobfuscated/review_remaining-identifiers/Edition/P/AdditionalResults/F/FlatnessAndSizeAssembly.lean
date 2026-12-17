/- Reading edition
Shows derivations killing transcendence basis images kill whole subfields, bounds sizes of
coefficients in compositum expansions, and assembles the main statement from a valuation
extension hypothesis.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.C.ConstantFieldDescentAndCompositum
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity
import P.AdditionalResults.T.TaylorPowerSeriesEmbedding

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds2.JacobianHeightBounds
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem derivation_eq_zero_of_basis2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hFinGen2 : FinitelyGeneratedExtension k K) (hTranscBasis2 : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := exists_homogeneousCoefficients hDualDerivations hFinGen2 hTranscBasis2
  have := f.sector_and_auxiliary_inputs
  simp [chain_of_normal f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def UniformTaggedBound : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, ForAllIndependentEmbeddings k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ derivs2, TranscendenceBasisWithDualDerivations (k := k) (Z t (φ ∘ z) j) derivs2 →
  TaggedIndex derivs2 m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • commutator3 x j)
variable (left_supplement_of_base : UniformBounds2.DualDerivationsAndJacobianChange) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (valuation_div_eq_one_iff : UniformBounds2.jacobianBoundOrAdaptedBasis) (hOrderBound9 : UniformBounds2.localJacobianBoundProperties) (pow : UniformBounds2.GenericCompositumExists) (gauss_norm_mul : UniformBounds2.gaussLemmaStatement) (f₀ : TranscendenceBasisWithDualDerivations t D₀) (hHomogCoeffs2 : TranscendenceBasisWithDualDerivations (φ ∘ z) D) (interp : FinitenessOverClosure F L)
  (hFinGen2 : FinitelyGeneratedExtension k K) (hFiniteClosure2 : FinitenessOverClosure k K) (hGridBoundary4 : GridBoundary F φ) (hTranscBasis2 : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : UniformTaggedBound z φ t m c b x)
include left_supplement_of_base dvr_of_transcendence_center valuation_div_eq_one_iff hOrderBound9 pow gauss_norm_mul f₀ hHomogCoeffs2 interp hFinGen2 hFiniteClosure2 hGridBoundary4 hTranscBasis2 m0 sz
theorem exists_tagged_bound_coeffs [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : IsIndependentCompositum j) [Fintype ι] {p : ι → F} {κ : ι → compositumField φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (compositumField φ j).val (κ a) = commutator3 x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → TaggedIndex D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := charZero_of_algebra k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L hHomogCoeffs2.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨hFinite47, -, -, tb, -⟩ := pow.2 F L hHomogCoeffs2.fg interp M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L hHomogCoeffs2.fg interp M _ j P
  have t1 := tb _ _ hHomogCoeffs2.tb
  obtain ⟨fK', hKSpec6, hFactor5, hFactBound2⟩ := compositum_finiteType_and_basis pow hFinGen2 hFiniteClosure2 hGridBoundary4 P' hTranscBasis2 t1.1
  obtain ⟨derivs2, hHomogDerivs⟩ := exists_homogeneousCoefficients left_supplement_of_base (FinitelyGeneratedExtension.trans f₀.fg hFinite47) (isTranscendenceBasis_sum_elim f₀.tb t1)
  obtain ⟨g, hGNeZero8, e, H⟩ := sz (Fin N)
  refine ⟨g, hGNeZero8, fun a a' i i' hi valSub hValEq => ?_⟩
  rcases valuation_div_eq_one_iff k F f₀.fg τ t D₀ f₀ valSub hValEq with h | ⟨u, i₀, hd₀, hIZeroSpec⟩
  · exact (height_bound_pow_of_unit_bounds h m0 _).mono (one_le_pow₀ (one_le_height7 _ _))
  obtain ⟨O, cp, hd, un, hSpec⟩ := gauss_norm_mul k F M' _ _ fK' f₀.fg hKSpec6 hFactor5 τ _ valSub u i₀ _ hd₀ hIZeroSpec hFactBound2
  obtain ⟨hRight14, mem, -⟩ := dvr_of_transcendence_center k M' hHomogDerivs.fg _ O _ _ hd
  have q := ((hOrderBound9 k M' hHomogDerivs.fg _ _ derivs2 hHomogDerivs O hRight14).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' derivs2 hHomogDerivs O hRight14)
  rw [jacobian_sum_elim_split f₀ hHomogDerivs, jacobianDet_eq_one (D := derivs2 ∘ .inr) (dual_inr_apply hHomogDerivs), mul_one] at q
  have v : O.valuation (commutator3 x j') = maxValuation2 O (algebraMap F M' ∘ p) ^ N := by
    rw [commutator3, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : compositumField φ j ≤ (compositumField φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ compositumField φ j' from (hα s _).symm ▸ embed_mem_compositum φ j' _ y
    let ρ : compositumField φ j →ₐ[k] compositumField φ j' := ((α.restrictScalars k).comp (compositumField φ j).val).codRestrict (compositumField φ j').toSubalgebra fun y => le y.2
    rw [← hSpec ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (commutator3 x j) = _ := map_monoElt2 (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, commutator3, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, hBeta, eβ⟩ := exists_mem_valuation_eq_height b valSub
  obtain ⟨hSurvives, hSurviveEq⟩ := exists_homogeneousCoefficients left_supplement_of_base f₀.fg hd₀.1
  refine ⟨u, (dvr_of_transcendence_center k F f₀.fg τ valSub u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine valuation_le_of_map_le _ cp (mul_ne_zero (pow_ne_zero _ hBeta) (pow_ne_zero _ (logJacobian_eq_mul left_supplement_of_base f₀ hSurviveEq).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (valuation_le_maxValuation O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (valuation_le_maxValuation O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (ht_le_of_forall_valuation_le le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (height_map_le_of_comap_eq _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : UniformBounds2.BoundedSeminormKernelGenerators) (fin : UniformBounds2.TaggedSpanBound) (den : UniformBounds2.TaggedElementsDescend) (hFinOverClosure : FinitenessOverClosure k F) (li : LinearIndependent F x) {derivs4 : τ ⊕ σ → Derivation k L L}
    (fL : TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) derivs4) (i : τ) (a : Fin r) : derivs4 (.inl i) (x a) ∈ span F (range x) := by
  have := charZero_of_algebra k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L hHomogCoeffs2.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨hFinite47, -, -, tb, ind, -⟩ := pow.2 F L hHomogCoeffs2.fg interp M _ j P
  have t1 := tb _ _ hHomogCoeffs2.tb
  obtain ⟨fK', hKSpec6, hFactor5, hFactBound2⟩ := compositum_finiteType_and_basis pow hFinGen2 hFiniteClosure2 hGridBoundary4 P hTranscBasis2 t1.1
  obtain ⟨E, hHomogEDerivs⟩ := exists_homogeneousCoefficients left_supplement_of_base hFinite47 t1
  obtain ⟨derivs2, hHomogDerivs⟩ := exists_homogeneousCoefficients left_supplement_of_base (FinitelyGeneratedExtension.trans f₀.fg hFinite47) (isTranscendenceBasis_sum_elim f₀.tb t1)
  obtain ⟨g, hGNeZero8, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, hKappa, p0, eq⟩ := exists_linearIndependent_repr _ ((smul_mem_iff _ hGNeZero8).1 (den k F M _ _ hKSpec6 hFactor5 _ _ (fun p : (Unit × Fin r) × σ => ⟨_, embed_mem_compositum φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, embed_mem_compositum φ j p.1 (z p.2)⟩) m e _ fK' hHomogEDerivs fun O hRight14 => ((extended_coefficients_agree rel hHomogEDerivs hHomogDerivs).2 O hRight14 _ _ _).1 ((H M j P derivs2 hHomogDerivs O hRight14.dropUnit).mono
      (mul_le_of_le_one_left' (pow_le_one' (ht_le_of_forall_valuation_le le_rfl fun i => (O.valuation_le_one_iff _).2 (hRight14.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', hG, h⟩ := exists_tagged_bound_coeffs left_supplement_of_base dvr_of_transcendence_center valuation_div_eq_one_iff hOrderBound9 pow gauss_norm_mul f₀ hHomogCoeffs2 interp hFinGen2 hFiniteClosure2 hGridBoundary4 hTranscBasis2 m0 sz P hKappa eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * toFamily2 k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (hFinOverClosure (p a / p a') (isAlgebraic_of_pow_mul_mem_fg (((fg_span ((finite_range t).insert 1)).pow _).mul (span_range_fg ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero hG (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * toFamily2 k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, derivs2 (.inl i) (j s (φ (z y))) = 0 := fun s y => (hHomogDerivs.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine derivation_mem_span_of_det (j := fun a => j ((), a)) (θ := derivs2 (.inl i)) (μ := μ) (fun f => (exists_dual_tensor_prod ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.sector_and_auxiliary_inputs
    have d2 : ∀ y, derivs2 (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (hHomogDerivs.dual (.inl i) (.inl y)).trans (by simp)
    exact (chain_of_normal fL.dual ((j ((), s)).restrictScalars k) (derivs2 (.inl i)) y).trans (by simp [d1, d2])
  · rw [commutator3, Fintype.prod_unique] at eq
    refine (congrArg (derivs2 (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, derivation_eq_zero_of_basis2 (φ := (compositumField φ j).val) left_supplement_of_base fK' hFactBound2 (derivs2 (.inl i)) (fun s => d1 s.1 s.2), (f₀.base_proof hHomogDerivs _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end UniformBounds2.JacobianHeightBounds

open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set UniformBounds2 in
theorem UniformBounds2.JacobianHeightBounds.main_of_valuation_extension (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) : UniformBounds2.SubfieldDescentFGStep := by
  intro left_supplement_of_base valuation_div_eq_one_iff hOrderBound9 rel hFormRel pow fin den gauss_norm_mul wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ hEmbed hAlgebraic hFinOverClosure hFinGen2 hFiniteClosure2 hGridBoundary4 W gt
  classical
  have := charZero_of_algebra k F
  have := charZero_of_algebra k K
  obtain ⟨interp, -⟩ := hFormRel.1 k F L K φ hFinGen2 hFiniteClosure2 hGridBoundary4
  obtain ⟨τ, _, t, tt⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg hAlgebraic
  obtain ⟨κ, _, y, ty⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg gt.1
  obtain ⟨σ, _, z, hTranscBasis2⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg hFinGen2
  have t' := (FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq φ hTranscBasis2 hGridBoundary4.1 hGridBoundary4.2).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases φ hTranscBasis2 hGridBoundary4.1)
  have := FieldTensorLift.curve_valuation_ratio_cases (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, hTransBasis⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((isTranscendenceBasis_sum_elim ty hTransBasis).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : FinitelyGeneratedExtension F L := by
    obtain ⟨T, e⟩ := hFinGen2
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (hGridBoundary4.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => CommonExtensionBounds.map_mem_adjoin_image3 φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have hBot : FinitenessOverClosure F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (interp a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := exists_homogeneousCoefficients left_supplement_of_base hAlgebraic tt
  obtain ⟨hSurvives2, hSurviveEq2⟩ := exists_homogeneousCoefficients left_supplement_of_base gt.1 ty
  obtain ⟨D, hHomogCoeffs2⟩ := exists_homogeneousCoefficients left_supplement_of_base fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := exists_homogeneousCoefficients left_supplement_of_base fL (isTranscendenceBasis_sum_elim ty hTransBasis)
  obtain ⟨derivs4, hHomogDerivs⟩ := exists_homogeneousCoefficients left_supplement_of_base (FinitelyGeneratedExtension.trans hAlgebraic fL) (isTranscendenceBasis_sum_elim tt hHomogCoeffs2.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := bounded_field_representations left_supplement_of_base rel wp hEmbed F W τ κ t y hSurvives2 hAlgebraic tt hSurviveEq2 hBot gt
  have hPowNe := pow_ne_zero m (logJacobian_eq_mul left_supplement_of_base hHomogCoeffs2 f').1
  have hW := fun i => derivation_mem_of_span (derivs4 (.inl i)) (fun c => ((f₀.base_proof hHomogDerivs c).1 i).symm ▸ W.algebraMap_mem _) hPowNe top (flat (b := b) (c := c) left_supplement_of_base hAdaptedBasisProps valuation_div_eq_one_iff hOrderBound9 pow gauss_norm_mul f₀ hHomogCoeffs2 interp hFinGen2 hFiniteClosure2 hGridBoundary4 (hTranscBasis2.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P derivs2 f O hRight14 => size f₀ left_supplement_of_base rel pow gt.1 hBot interp ty hTransBasis hHomogCoeffs2 (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f hRight14 fun _ _ => TowerTransitivityReduction.integral_or_comap_isDVR O hRight14.1⟩) rel fin den hFinOverClosure
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hPowNe))) hHomogDerivs i)
  have hDualZero : ∀ i a, derivs4 (.inl i) (φ a) = 0 := fun i => derivation_eq_zero_of_basis2 left_supplement_of_base hFinGen2 (hTranscBasis2.comp_equiv ε) _ fun a => (hHomogDerivs.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := CommonExtensionBounds.rep φ hGridBoundary4.1 w
  refine mem_constants_of_ratio hW hDualZero le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have hAdjoinTop : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (hGridBoundary4.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have hTransBasis2 : IsTranscendenceBasis K (algebraMap F L ∘ t) := (FieldTensorLift.algebraicIndependent_baseChange hTranscBasis2 t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases (IsScalarTower.toAlgHom k F L) tt hAdjoinTop)
  obtain ⟨E, hHomogEDerivs⟩ := exists_homogeneousCoefficients left_supplement_of_base (FinitelyGeneratedExtension.top K hHomogDerivs.fg) hTransBasis2
  have rr := (rel k K L _ τ _ derivs4 E Function.Embedding.inl hHomogDerivs hHomogEDerivs (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((hFormRel.1 k K L F _ hAlgebraic hFinOverClosure ⟨hAdjoinTop, hTransBasis2.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (AnalyticRelationPropagationProof.isAlgebraic_of_derivations_zero2 hHomogEDerivs fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
