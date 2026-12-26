/- Reading edition
Shows Lie embeddings agreeing on a subspace and compatible with endomorphisms coincide,
builds centralizer projections, and descends coordinate data to proper subfields under
suitable pairing hypotheses.
-/

import P.PureShimura.E.EmbeddedCoordinateMapDescent
import P.PureShimura.L.LAdicCongruenceLevelBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module NumberField
open PureShimura2.LinearGroup (weights5 intCastVec_injective int_cast_mulVec_rat)
open scoped PureShimura2.E.TorsionApproximation
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
variable {F : Type} [Field F] [NumberField F] {D₀ D : Datum2} {α β : SymplecticGrowth D₀ D} {y : Vec2 D₀.n ℝ} {U : RationalSubspace D.n}
theorem mulVec_eq_of_reindex_eq (a : IsAdjointIntertwiner D₀.L D.L α) (b : IsAdjointIntertwiner D₀.L D.L β) (e : reindexRat α y = reindexRat β y) : ∀ x ∈ D₀.partner y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ project2 U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.monoElt, b.monoElt, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    mem_real_span_iff_rho_add_central.2 fun φ => (functional_comp_realMatrix_mulVec φ α y).symm.trans ((congrArg _ e).trans (functional_comp_realMatrix_mulVec φ β y))⟩
theorem eq_top_of_centralizer_maps (f : Top.CoordDual D U) {V : RationalSubspace D.n} (h : ∀ ω ∈ adCentralizer D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : Vec2 D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (mem_centralizer_iff3.2 w) x u)) trivial
theorem eq_of_eq_on_subspace {U₀ : RationalSubspace D₀.n} (f : Top.CoordDual D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.boundedIntegralGeneratorData D₀, ∃ ω' : SquareMatrix D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (eq_top_of_centralizer_maps f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (mem_centralizer_iff3.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem exists_left_inverse_map (f : Top.CoordDual D U) (K : Type) [Field K] [CharZero K] : ∃ (A : SquareMatrix D.n ℚ) (G : SquareMatrix D.n K →ₗ[K] SquareMatrix D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ linearCombo D.L K, G (g * hqMem3 K A) = g := by
  obtain ⟨A, A1, A2⟩ := pieceRange U
  choose φ h using fun j => mem_of_basis_mem2 (V := gatherAt D.L (hqMem3 K A)) (fun v => span_mem_of_forall (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec]
    exact mul_mulVec_mem_orbitSpan (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (mem_filtration_iff2.1 q)) p).trans (by simp)⟩
theorem exists_centralizer_extension (coordForm : Top.CoordDual D U) (f : Vec2 D.n ℚ → Vec2 D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ adCentralizer D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using eq_top_of_centralizer_maps coordForm (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [ad_add, ad_add, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [ad_zero]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [ad_smul, ad_smul, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [ad_mulVec_of_mem w, ad_mulVec_of_mem w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => ad_injective D.mem (ext_iff_mulVec.2
    (eq_top_of_centralizer_maps coordForm (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (mulVec_ad_comm c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (mulVec_ad_comm c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [ad_add, ad_add, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [ad_smul, ad_smul, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, mem_centralizer_iff3.2 (eq_top_of_centralizer_maps coordForm (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ adLinear D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ adLinear D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [ad_mulVec_of_mem w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [ad_mulVec_of_mem w, ad_bracket_eq_commutator, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (coordForm.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : SymplecticGrowth D₀ D} {ω : F →+* SquareMatrix D.n ℚ} {e : SquareMatrix D₀.n F} {P : weights5 D₀.n D.n F} {j : F →+* isPrimrecApproximation l}
  {ε : SquareMatrix D.n ℚ_[l]}
theorem pairConsistencyIndicator.bounded_subdatum_basis (h : pairConsistencyIndicator ι ω e P) (coordForm : Top.CoordDual D U) {z} (n : D.TorsionMatrixCompatibility U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* isPrimrecApproximation l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : SquareMatrix D₀.n (isPrimrecApproximation l), ∀ u ∈ U, selectByKeyOrder P j (indexMap2 u) = Θ *ᵥ selectByKeyOrder P i (indexMap2 u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have hRhoEquivariant : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ padicVal F _ = b • P *ᵥ padicVal F x by
    rw [← ratCastMatrix_mulVec, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using exists_killing_orthogonal_projection U fun w u => PrimeFiltrationFamily.trace_form_nondegenerate n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (PrimeFiltrationFamily.trace_form_nondegenerate n
      (sub_mem (p1 _) (coordForm.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, mulVec_ad_comm (h.mem_centralizer b), killing_ad_mulVec_left, killing_ad_mulVec_left, ← p2 _ _ (coordForm.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := exists_centralizer_extension coordForm (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [ad_mul_vec_antisymm, ← q z v, ← q x u]
      exact sub_eq_zero.1 (PrimeFiltrationFamily.trace_form_nondegenerate n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, ad_mul_vec_antisymm x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.lieCenter.ge (mem_centralizer_iff3.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (Vec2 D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ hRhoEquivariant b u⟩⟩
  let B := finBasis E M
  choose u u1 hLeMul3 using fun k => (B k).2
  let N : weights5 D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have hMulVecBasisSum : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun hBkNeZero => by
    have hOmegaSumZero : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, hRhoEquivariant, hLeMul3, mul_smul, ← Finset.smul_sum, ← hMulVecBasisSum]
      exact (congrArg _ z).trans (smul_zero _))
    have hOmegaCoeffSumZero : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := PrimeFiltrationFamily.trace_form_nondegenerate n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, hOmegaSumZero, zero_dotProduct]
    have hCoeffsZero := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ hOmegaCoeffSumZero
      simp only [map_sum, hRhoEquivariant, hLeMul3, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ hBkNeZero] at hCoeffsZero
    refine B.ne_zero k (Subtype.ext ((hLeMul3 k).symm.trans ((congrArg ρ (PrimeFiltrationFamily.trace_form_nondegenerate n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, hCoeffsZero, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (eq_top_of_centralizer_maps coordForm fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.lieCenter.ge (mem_centralizer_iff3.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [hMulVecBasisSum]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* isPrimrecApproximation l, selectByKeyOrder P i (indexMap2 x) = i ∘ ρ x := fun i =>
      (congrArg _ ((map_ratVec (padicAlgebraMap l) x).trans (map_ratVec i x).symm)).trans (mapMatrix_mulVec i P _).symm
    rw [p, p, ← mulVec_mulVec, ← mapMatrix_mulVec, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, mapMatrix_mulVec]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem coordDual_of_compatible (s : isIrreducibleDatum D) (t : CentralizerExtensionData ι) (coordForm : Top.CoordDual D₀ (D₀.partner y)) (n : D.TorsionMatrixCompatibility U (reindexRat ι y)) (z : U ≠ ⊥) : Top.CoordDual D U := by
  have k : D₀.partner y ≤ (lieNormalizer D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.ad_intertwine.monoElt]; exact idealizer_isLieSubalgebra _ u _ v, mem_real_span_iff_rho_add_central.2 fun φ => compat_iff.2 fun b v => by
      rw [mulVecLin_apply, ← functional_comp_realMatrix_mulVec, ← functional_comp_ad_mulVec]; exact mem_real_span_iff_rho_add_central.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ adCentralizer D.L ℚ, ∀ a ∈ lieNormalizer D.L U, X *ᵥ a ∈ lieNormalizer D.L (toFamily2 D U) := fun X c a u => compat_iff.2 ((Submodule.span_le
    (p := (toFamily2 D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, mem_centralizer_iff3.1 (mul_mem c
      (mem_centralizer_iff3.2 c')), _, compat_iff.1 u b v, by rw [q, mulVecLin_apply, ad_mulVec_of_mem c, ← mulVec_mulVec, ← mulVec_ad_comm (mem_centralizer_iff3.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (toFamily2 D U) fun x => compat_iff.1 (t.top (K := ℚ) (fun X c => eq_top_of_centralizer_maps coordForm (V := (lieNormalizer D.L (toFamily2 D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ lieNormalizer D.L (toFamily2 D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, mem_centralizer_iff3.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.lieCenter (mem_centralizer_iff3.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (mem_centralizer_iff3.2 c'')) _ (k u)
theorem pairConsistencyIndicator.gen (ul : CongruenceElementsCommuteWithEndos) (h : pairConsistencyIndicator ι ω e P) (t : FieldInequalityAt P j ε) (pl : Place2 D ε)
    (kerFixedField : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* isPrimrecApproximation l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (coordForm : Top.CoordDual D₀ (D₀.partner y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : GeneralPosition2 D M ε (reindexRat ι y) := by
  obtain ⟨X, quarterMin⟩ := h.quarterMin
  obtain ⟨x⟩ := nonempty_extensionData_of_span quarterMin h.height_bound_of_growth_and_placement
  have assemble_mixed_locus_properties : ∀ α ∈ UniformResiduesBelowDepth D l M, α ∈ linearCombo D.L ℚ := fun α u => mem_rat_centralizer_iff.2 (ul D l M Fact.out m c α u)
  refine ⟨quarterMin.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z hZCondition => ?_⟩
  · rw [x.eq_of_mul_eq (K := ℚ) (assemble_mixed_locus_properties α u.1.1) (one_mem _) ((eq_of_eq_on_subspace coordForm (mulVec_eq_of_reindex_eq (x.ad_intertwine.mul u.1.1.1.1) x.ad_intertwine ((reindexRat_mul _ _ _).trans u.2)) fun ω w =>
      (x.lieCenter w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, mem_rat_centralizer_iff.1 (assemble_mixed_locus_properties α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [Transfer4.queryKey], by simp [Transfer4.queryKey]⟩
  · have hAuxInput := coordDual_of_compatible h.scaleChain x coordForm n.1 z
    obtain ⟨F₄, f, q⟩ := h.bounded_subdatum_basis (l := l) hAuxInput n.1 hZCondition
    obtain ⟨i, d, s⟩ := kerFixedField F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (indexMap2 '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (selectByKeyOrder P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          selectByKeyOrder P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ selectByKeyOrder P i b.1 = 0 from ?_)))
        rw [z, h.trace_zero_on_real_span t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := exists_left_inverse_map hAuxInput ℚ_[l]
    obtain ⟨R, hRPos, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), hqMem3 _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (LAdicBoundedSubgroup.one_lt_prime_real2 (l := l))
    have hNormBound : ∀ g ∈ UniformResiduesBelowDepth D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * TorsionApproximation.ratMatrixCastHom ℚ_[l] g‖ ≤ 1 → ‖TorsionApproximation.ratMatrixCastHom ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (ratCast_mem_centralizer (assemble_mixed_locus_properties g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right hRPos.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← ratVecCast_single_one]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ratCastMatrix_mulVec]
      rw [show TorsionApproximation.ratMatrixCastHom ℚ_[l] g *ᵥ _ = _ from ratCastMatrix_mulVec g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, hLeMul3, hUCondition⟩ := (LAdicBoundedSubgroup.mem_boundedSet_iff pl).1 u.1
    refine (LAdicBoundedSubgroup.lower_iff_norm_le u1).2 ⟨hNormBound α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) hLeMul3, hNormBound _ (LAdicBoundedSubgroup.inv_mem_uniform u1) (fun a v => ?_) hUCondition⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end PureShimura2.E7
