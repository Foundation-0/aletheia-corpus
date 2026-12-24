/- Reading edition
Extends the ℓ-adic Galois Lie algebra scalars to an algebraically closed field and shows
the span stays stable under the image, endomorphisms, and lies in its own idealizer.
-/

import P.PureShimura.L.LevelTransportAndProjectionLemmas
import P.PureShimura.U.UniformPeriodWitnessAssembly
import P.PureShimura.C.CentralizersAndComplexifiedSubspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup PureShimura2.GeometricPointStabilizers.R
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
variable {l : ℕ} [Fact l.Prime] {S : Scheme2} {D D₁ : Datum2} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {C : D.ThetaFamilyData}
variable (l C k y) in
def hIgnore : centralizerSet D.n (isPrimrecApproximation l) := Submodule.span (isPrimrecApproximation l) ((algebraMap ℚ_[l] (isPrimrecApproximation l) ∘ ·) '' (lAdicLieSpan l C k y : Set _))
theorem mem_extendedLieAlgebra {a} (h : a ∈ lAdicLieSpan l C k y) : padicAlgebraMap l ∘ a ∈ hIgnore l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem extendedLieAlgebra_image_stable {g : SquareMatrix D.n ℚ_[l]} (h : ∀ a ∈ lAdicLieSpan l C k y, g *ᵥ a ∈ lAdicLieSpan l C k y) : ∀ v ∈ hIgnore l k y C, g.map (padicAlgebraMap l) *ᵥ v ∈ hIgnore l k y C :=
  (Submodule.span_le (p := (hIgnore l k y C).comap (g.map (padicAlgebraMap l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ mapMatrix_mulVec (padicAlgebraMap l) g a⟩
theorem extendedLieAlgebra_endo_stable {X} (c : X ∈ adCentralizer D.L (isPrimrecApproximation l)) : ∀ v ∈ hIgnore l k y C, X *ᵥ v ∈ hIgnore l k y C :=
  endo_preserves_of_rat_generators (fun ω w => map_ratCastMatrix (padicAlgebraMap l) ω ▸ extendedLieAlgebra_image_stable (galoisLieAlgebra_endo_stable (mem_centralizer_iff3.1 w))) c
theorem extendedLieAlgebra_le_idealizer (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) : hIgnore l k y C ≤ lieNormalizer D.L (hIgnore l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.compat_iff.2 fun v w => by
  have := extendedLieAlgebra_image_stable (E7.compat_iff.1 (galoisLieAlgebra_le_idealizer eq_zero_of_posDef_conj u)) v w
  rwa [ad_map_ringHom, show padicAlgebraMap l ∘ a = _ from e] at this
theorem reduction_step2 (hModLoc : PrimitiveProjectionPairStatement) (shifted_power_root_bound : LieSpanFullOrReducible S) (selectionMatrix : Top.boundedSubspaceWithPrime D U) (cr : SubdataAndModularForms.hasBoundedRepresentationData D) (mt : D.partner y = U) (minorDet3 : IsMinimalFlat2 D y U) (hSupported13 : (S.C D).Support2 k y)
    (hNormHeight2 : ¬ ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) (a) : a ∈ lAdicLieSpan l (S.C D) k y :=
  mem_of_algebraMap_mem_span (B := isPrimrecApproximation l) ((eq_top_of_idempotent_ranges D.mem (V := hIgnore l k y (S.C D)) fun ε c i d x => scalarSpan_le_of_mem (fun _ u => extendedLieAlgebra_endo_stable c _ (mem_extendedLieAlgebra u))
    (((shifted_power_root_bound D U y k l ε selectionMatrix cr mt minorDet3 hSupported13 ⟨i, mem_centralizer_iff3.1 c, d⟩).resolve_right fun ⟨subspace, a, h, hSubspaceCondition, _, _, a0, ht, hl, hContradiction⟩ => hContradiction (hModLoc D l ε subspace a
      (scalarSpan_le_of_mem (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h hSubspaceCondition y hSupported13.1 (isIrreducibleDatum_of_adicLift cr) hNormHeight2 ⟨i, mem_centralizer_iff3.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem exists_left_inverse_of_injective2 {α : SymplecticGrowth D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : weights5 D₁.n D.n K, ψ * hqMem3 K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨hqMem3 K (LinearMap.toMatrix' f), (castMatrix_mul6 _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans castMatrix_one4)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem prod_mul_pow_eq_prod_updates (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (hGaloisTransport2 : GaloisTransportOfHomomorphisms) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (hModLoc : PrimitiveProjectionPairStatement) (shifted_power_root_bound : LieSpanFullOrReducible S) (main_reduction_of_inputs : GeometricPointStabilizers.boundedAffineSubspaceLift) (hm : FieldOfDefinitionTransfer S) (size2 : LogarithmExistence) (scaleChain : isIrreducibleDatum D)
    (t : D.IsMinimalLie ⊤ y) (mt : D.partner y = ⊤) (hSupported13 : (S.C D).Support2 k y) (exists_bezout_on_zero_locus : ¬ HasSymplecticRepresentation D ⊤ y) (a) : a ∈ lAdicLieSpan l (S.C D) k y := by
  obtain ⟨D₂, ι, X, selectionMatrix, cr, hEmbeddingCondition⟩ := main_reduction_of_inputs D scaleChain fun ⟨_, _, ⟨c⟩⟩ => exists_bezout_on_zero_locus (boundedWeightRep_top_of_hermitian on c hSupported13.1)
  have hι : D.Hom D₂ ι := ⟨hEmbeddingCondition.2.2.1, hEmbeddingCondition.2.2.2.1⟩
  have ad_intertwine : Top.U.IsAdjointIntertwiner D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from hEmbeddingCondition.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := exists_integralSize hSupported13
  obtain ⟨k', k1_2, -, hKPrimeCondition, -⟩ := (hm D D₂ ι hι).choose_spec y k η hSupported13 hη
  have one_le_I_two := E7.supported_on_mono hSupported13 k1_2 hKPrimeCondition.2.1
  have hSubspaceEqRange : D₂.partner (reindexRat ι y) = LinearMap.range ι.mulVecLin := le_antisymm (partner_le2 ⟨hKPrimeCondition.1, selectionMatrix.1.1, by
    rw [← Submodule.map_top, map_real_span_mem]; exact ⟨y, mem_realSpan_top, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact partner_map_le_of_hom hι hSupported13.1)
  have minorDet3 : IsMinimalFlat2 D₂ (reindexRat ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (compatible_of_hom hι hSupported13.1).hConv2 t, fun z => scaleChain.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((scaleChain.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [ad_intertwine.monoElt]
      exact mem_commutatorPreimage_iff.1 (partner_le2 (commutatorPreimage_admissible v.1.1) (hSubspaceEqRange.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := exists_left_inverse_of_injective2 inj ℚ_[l]
  have e : hj3 ι ℚ_[l] *ᵥ ((killingMatrix2 D₂.L ℚ_[l])⁻¹ * ψᵀ * killingMatrix2 D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, hj3, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (killingMatrix2 D₂.L _), mul_nonsing_inv _ (killing_det_ne_zero D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine galoisLieAlgebra_le_of_generators (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (reduction_step2 hModLoc shifted_power_root_bound selectionMatrix cr hSubspaceEqRange minorDet3 hKPrimeCondition (fun ⟨_, _, ⟨c⟩⟩ => exists_bezout_on_zero_locus ((compatible_of_hom hι hSupported13.1).sum_inclusion_projection
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (boundedWeightRep_top_of_hermitian on c hKPrimeCondition.1))) _)
  obtain ⟨u, p⟩ := (zilber_pink_of_orthogonal_to_both D _ k' y one_le_I_two).2.1 σ f
  obtain ⟨g, tg⟩ := exists_padic_limit_of_galois_action (l := l) p
  have m : g ∈ hImageMem4 l (S.C D) k y := mono40 k1_2 ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, b1, hBetaCondition, hBetaRelation⟩ := exists_hom_of_galois_transport hGaloisTransport2 hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => mulVec_eq_of_reindex_eq ad_intertwine b1.1 hBetaCondition x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := exists_boxInput_transport D.mem i (padicGaloisImage_preserves_bracket m) hBetaRelation s
  obtain rfl : b = hqMem3 _ ι *ᵥ a₁ := ad_injective D₂.mem (ext_iff_mulVec.2 (mem_of_basis_mem2 (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (hqMem3 _ ι *ᵥ a₁)).mulVecLin) fun v => span_mem_of_forall (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (hqMem3 _ ι *ᵥ a₁) *ᵥ _
      rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, ← mulVec_ad_comm (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 c)), ← mulVec_ad_comm (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 c)), ← (ad_intertwine.splitting_map _).monoElt, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (hEmbeddingCondition.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact endo_preserves_of_rat_generators (fun ω w => galoisLieAlgebra_endo_stable (mem_centralizer_iff3.1 w)) (killingAdjoint_conj_mem_endo ad_intertwine (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem exists_lift_embedding (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (hGaloisTransport2 : GaloisTransportOfHomomorphisms) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (hModLoc : PrimitiveProjectionPairStatement) (shifted_power_root_bound : LieSpanFullOrReducible S) (X : GeometricPointStabilizers.Ext S) (size2 : LogarithmExistence) (ex : IsMinimalFlat D U y) (minorDet3 : IsMinimalFlat2 D y U)
    (hSupported13 : (S.C D).Support2 k y) : ∃ (D₁ : Datum2) (φ : SymplecticGrowth D₁ D), Top.U.IsAdjointIntertwiner D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : centralizerSet D₁.n ℚ_[l], (∀ ω ∈ adCentralizer D₁.L ℚ, ∀ g ∈ hImageMem4 l (S.C D) k y, ∀ a a₁, BoxInputIndex D.L g a →
        ad D.L ℚ_[l] a * hqMem3 ℚ_[l] φ = hqMem3 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → hqMem3 _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, scaleChain, em, hx, hy, hk⟩ := X.selectionMatrix.2.2.1 D U y minorDet3
  obtain ⟨k', k1_2, one_le_I_two, hk⟩ := hk k hSupported13
  have ad_intertwine : Top.U.IsAdjointIntertwiner D₁.L D.L (LinearGroup.queryKey φ) := lieHom_map (Int.castRingHom ℚ) em.2
  have hRangeEqU : LinearMap.range (LinearGroup.queryKey φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := exists_common_denominator_vec x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← int_cast_mulVec_rat]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := exists_common_denominator_vec x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨matrixCentralizer B, (int_cast_mulVec_rat φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, LinearGroup.queryKey φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((scaleChain.2 (LinearMap.ker (LinearGroup.queryKey φ).mulVecLin) fun x z u =>
    (ad_intertwine.monoElt x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => minorDet3.1.2 (by
      rw [← hRangeEqU, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.graphPoint φ = realMatrix (LinearGroup.queryKey φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : IsIntertwiner D₁ D ⊤ (LinearGroup.queryKey φ) D₁.y₀ y := ⟨hSupported13.1, fun x _ => ⟨fun x' _ => ad_intertwine.monoElt x x', by
    rw [ad_sub, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← realMatrix_mulVec_cast, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((ad_intertwine.splitting_map ℝ).monoElt D₁.y₀ (countable_algebraicClosure_rat x)).symm⟩⟩
  obtain ⟨β, b1, r2⟩ := r1.symm ⟨one_le_I_two.1, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩ fun a _ => inj a
  rw [Submodule.map_top, hRangeEqU] at r2
  have mt : D₁.partner D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.lieCenter U, ad D.L ℚ (LinearGroup.queryKey φ *ᵥ b) *ᵥ c = 0 := fun b c u => mem_centralizer_iff2.1 u _ (hRangeEqU.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (partner_le2 (V := (D₁.partner D₁.y₀).map (LinearGroup.queryKey φ).mulVecLin ⊔ D.lieCenter U) ⟨hSupported13.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [ad_add, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', ad_mul_vec_antisymm c, cs b' c v, neg_zero,
          add_zero, zero_add, ← ad_intertwine.monoElt]
        exact Submodule.add_mem_sup ⟨_, (admissible_minimal_subspace one_le_I_two.1).2.1 b u b' u', rfl⟩ (mem_centralizer_iff2.2 fun x w => by
          rw [base_scale_input, mem_centralizer_iff2.1 v x w, mem_centralizer_iff2.1 v' x w, ad_zero, zero_mulVec, mulVec_zero, add_zero]), by
        rw [realSpan_sup, map_real_span_mem, ← add_sub_cancel (realMatrix (LinearGroup.queryKey φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (admissible_minimal_subspace one_le_I_two.1).2.2, rfl⟩ (mem_realSpan_centralizer_iff.2 fun x w => ?_)
        rw [← hRangeEqU, ← Submodule.map_top, map_real_span_mem] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [ad_mul_vec_antisymm, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (hRangeEqU.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (eq_zero_of_ad_eq_zero D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [ad_intertwine.monoElt, ad_mul_vec_antisymm, show LinearGroup.queryKey φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have hMapUEqTop : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, hRangeEqU.le ⟨a, rfl⟩, b1 a trivial⟩
  obtain ⟨ψ, i⟩ := exists_left_inverse_of_injective2 inj ℚ_[l]
  refine ⟨D₁, _, ad_intertwine, hRangeEqU, fun V h b => galoisLieAlgebra_le_of_generators (fun ω w g₁ m a₁ s => ?_) (prod_mul_pow_eq_prod_updates on hGaloisTransport2 zilber_pink_of_orthogonal_to_both hModLoc shifted_power_root_bound X.selectionMatrix.1 X.selectionMatrix.2.1 size2 scaleChain (hMapUEqTop ▸ r2.hConv2 ex.1) mt one_le_I_two
    (fun s => (diagonalIntertwinerBounds_iff.1 ex).2.2 U le_rfl minorDet3.1.2 ex.1 (r2.sum_inclusion_projection (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (zilber_pink_of_orthogonal_to_both D _ k y hSupported13).2.1 σ fun a v => f a (k1_2 v)
    obtain ⟨g, t⟩ := exists_padic_limit_of_galois_action (l := l) p
    have m' : g ∈ hImageMem4 l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (k1_2 v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (size2 _ D.L l g ⟨_, D.mem⟩ (padicGaloisImage_integral_automorphism m')).1
    obtain ⟨a', s₁, r⟩ := exists_boxInput_transport D₁.mem i (padicGaloisImage_preserves_bracket m) (by
      rw [ratCast_intMap_eq_padicCast]; exact (HasAdicLimit.mul t (.const φ)).eq ((HasAdicLimit.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (integerLogHeight j)) s'
    obtain ⟨c, -, rfl⟩ := ((size2 _ D₁.L l _ ⟨_, D₁.mem⟩ (padicGaloisImage_integral_automorphism m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (mem_centralizer_iff3.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := hRangeEqU.ge u
    rw [(b1 a trivial).symm.trans z, map_zero]
end PureShimura2.E7
