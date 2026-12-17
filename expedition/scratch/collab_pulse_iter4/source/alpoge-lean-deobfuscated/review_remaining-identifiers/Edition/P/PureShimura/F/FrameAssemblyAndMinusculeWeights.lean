/- Reading edition
Shows frame weights are minuscule at special points, transfers a complex trace-Killing
identity to real vectors, and combines the listed ingredient statements to prove the
overall assembly proposition.
-/

import P.PureShimura.H.HodgeRepresentationAssemblyStatements
import P.PureShimura.S.SignClosedWeightSetTransfer
import P.PureShimura.S.ShiftMatrixRootCalculus
import P.PureShimura.G.GaloisCompatibleLieRepresentations
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction
import P.PureShimura.W.WeightRelocationAndAffineLift

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Complex Finset Lie
open W (reindexRat realSquareMatrix isIrreducibleDatum)
open SubdataAndModularForms (hMem8 complexRho Intertwining2 FixedLocusEmbedding HasNonscalarAdjointCommutant hasBoundedFullSymmetricFrame)
open LT.A (IsIntegralAutomorph weights_eq_of_agree weights_neg_of_conj)
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ}

theorem weight_isMinuscule_of_special (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) : isMinuscule A (P.μ σ) := by
  rintro _ ⟨i, m, o, rfl⟩
  have progression2 := (LT.M.EndomorphismLevelData.progression2 P cm σ).2
  have k : ∀ (w : LT.M.G L) (c : ℂ), ad L ℂ (permutationTags J) *ᵥ w = (I * c) • w ↔ ⁅show LT.M.G L from (2 : ℂ) • permutationTags J, w⁆ = (c * (2 * I)) • w :=
    fun w c => (smul_right_injective (Vec2 n ℂ) (two_ne_zero' ℂ)).eq_iff.symm.trans (Eq.congr
      ((smul_mulVec _ _ _).symm.trans (congrArg (· *ᵥ w) (PureShimura2.L.ad_smul _ _).symm)) ((smul_smul _ _ _).trans (congrArg (· • w) (by ring))))
  obtain ⟨w, z, -, e⟩ : LT.M.HasShiftedWeightVector (LT.M.G L) (show LT.M.G L from (2 : ℂ) • permutationTags J) (P.μ σ i * (2 * I)) A (fun i => σ ∘ P.e i)
      (fun i => σ ∘ P.f i) (P.μ σ) (A i) m := by
    induction o with
    | z => exact ⟨_, Top.U.EndomorphismLevelData.discriminant_ne_zero_of_adjoint P σ i, fun j => (progression2.he i j).trans (by rw [zero_vecMul, sub_zero]; exact (Int.cast_smul_eq_zsmul ℂ (A i j) (σ ∘ P.e i)).symm),
        ((k _ _).1 (P.third_joint_of_generation_and_bounds σ i)).trans (by simp)⟩
    | s m j _ ih => exact ih.s progression2 P.isActiveSlot.1.two (Top.U.EndomorphismLevelData.discriminant_ne_zero_of_adjoint P σ) (fun i => ⟨(k _ _).1 (P.third_joint_of_generation_and_bounds σ i),
        neg_mul (P.μ σ i : ℂ) _ ▸ (k _ _).1 (mul_neg I (P.μ σ i : ℂ) ▸ LT.M.EndomorphismLevelData.basisThreePointLimit P cm σ i)⟩) j
  rw [← sub_mul, ← k, ← Int.cast_sub] at e
  rw [sub_dotProduct, single_dotProduct, one_mul]
  generalize P.μ σ i - m ⬝ᵥ P.μ σ = t at e
  change Vec2 n ℂ at w
  replace e : ad L ℂ (permutationTags J) *ᵥ w = (I * t) • w := e
  have b := congrArg (· *ᵥ w) (PureShimura2.L.ad_complex_cube hIndexJ)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at b
  have d : ((t * ((t - 1) * (t + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ z b - ((t : ℂ) ^ 3 * (I * I - 1) + t) * I_mul_I
  simp only [Int.cast_eq_zero, mul_eq_zero] at d
  exact abs_le.2 (by omega)
theorem cellsFromWires (cm : IsSpecialPoint E) : ∃ p : IsIntegralAutomorph → Prop, ∀ σ τ : IsIntegralAutomorph, ((∀ x ∈ E, τ x = σ x) → (p τ ↔ p σ)) ∧
    ((∀ x ∈ E, τ x = star (σ x)) → (p τ ↔ ¬ p σ)) := by
  obtain ⟨a, m, z⟩ := cm.2.1
  refine ⟨fun σ => 0 < (σ a).im, fun σ τ => ⟨fun h => by simp only [h a m], fun h => ?_⟩⟩
  have : (σ a).im ≠ 0 := fun e => z (conj_eq_iff_im.1 (σ.injective ((cm.2.2 σ a m).2.trans (conj_eq_iff_im.2 e))))
  simp [h a m, this.le_iff_lt]
def reindex10 (P : RationalSlTwoFrame L J E A ⊤) (e : Fin r ≃ Fin r) : RationalSlTwoFrame L J E (A.submatrix e e) ⊤ :=
  ⟨P.e ∘ e, P.f ∘ e, P.c ∘ e, fun σ => P.μ σ ∘ e, ⟨⟨fun i => P.isActiveSlot.1.two _, fun i j h => P.isActiveSlot.1.neg _ _ (e.injective.ne h),
    let ⟨d, a, b⟩ := P.isActiveSlot.1.pos; ⟨d ∘ e, fun i => a _, (congrArg PosDef (Matrix.ext fun i j => by simp)).mp (b.submatrix e.injective)⟩,
    fun S a b => Set.eq_univ_of_forall fun i => e.injective.mem_set_image.1 ((P.isActiveSlot.1.con (e '' S) (a.image e)
      (Set.forall_mem_image.2 fun i m => e.surjective.forall.2 fun j z => ⟨j, b i m j z, rfl⟩)).ge trivial)⟩, P.isActiveSlot.2⟩,
    fun i => P.mem _, fun i j => (P.rel _ _).imp_right fun h k => h (e.injective.ne k), fun σ i => P.third_joint_of_generation_and_bounds σ _,
    fun σ i j => P.tor σ _ _, ⟨⟨P.gen.1.1, fun σ i => P.gen.1.2 σ _⟩, fun _ h => P.gen.2 ⟨h.1, fun σ =>
      e.surjective.forall.2 (h.2 σ)⟩⟩, fun W a b σ i j => P.defectIdeal W a (e.surjective.forall.2 b) σ _ _⟩
theorem exists_special_full_realization (mv : boundedWeightRealization) (tb : MinusculeSetsNormalize) {D : Datum2} (a : isIrreducibleDatum D) (b : hasBoundedFullSymmetricFrame D) : ∃ J ∈ D.X, ∃ (E : TriBits) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (P : RationalSlTwoFrame D.L J E A ⊤), IsSpecialPoint E ∧ P.IsGaloisCompatible2 ∧ HasRootRealization A (Set.range P.μ) := by
  classical
  obtain ⟨J, x, E, r, A, P, cm, F, hRadiusCondition, r2⟩ := b
  have x' := connectedComponentIn_subset _ _ x
  have hXEqComponent : D.X = hermitianDomain2 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := cellsFromWires cm
  have hNegMuMemImage : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.powAct, ((hp σ _).2 fun _ _ => rfl).2 h, weights_neg_of_conj P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.exists_weight_coord_ne_zero P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.cayley_param_bijection _ _ J x').2.2.2.2.2.1 _ (hXEqComponent.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.isActiveSlot.1 hRadiusCondition r2 (Set.forall_mem_image.2 fun σ _ => weight_isMinuscule_of_special P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, hNegMuMemImage σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m⟩ := mv _ _ J x' E r _ (reindex10 P e) cm (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (wronskianDet2 _ · _) (neg_neg _)).mp (Top.U.blockIndex_neg (h _ (hNegMuMemImage σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, weights_neg_of_conj P k]
  refine ⟨J', hXEqComponent.ge y, E, r, _, P', cm, F', m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, hNegMuMemImage σ k, (neg_neg _).symm⟩]
theorem trace_sq_real_eq_killing {D : Datum2} {m : ℕ} {ϱ : Fin D.n → SquareMatrix m ℚ} {q : ℚ} (h : ∀ x, (complexRho ϱ x * complexRho ϱ x).trace = q * (x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ x))
    (v : Vec2 D.n ℝ) : ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := ofReal_injective (by
  rw [ofReal_mul, LT.A.killing_real_cast, ofReal_ratCast, ← h]
  simp [sq, trace, mul_apply, complexRho, hMem8, realSquareMatrix, permutationTags, Matrix.sum_apply])

theorem assembly_of_ingredients : AssemblyOfIngredients := by
  intro mv tb lv hLift psi bounded_term_model_exists cut sub derive_bound_from_cut derive_paired_subspace_bound gen hWeightConstruction D hDBound hSubspaceCondition hSizeBound
  classical
  obtain ⟨J, hIndexJ, E, r, A, P, cm, F, ϖ, s, col, I', β₀, π, t⟩ := exists_special_full_realization mv tb hDBound hSizeBound
  obtain ⟨p, hp⟩ := cellsFromWires cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, hNSpec⟩ : ∃ n : IsIntegralAutomorph → ℤ, (∀ σ τ : IsIntegralAutomorph, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ Upper s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, weights_eq_of_agree P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, weights_neg_of_conj P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.powAct, weights_neg_of_conj P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  obtain ⟨η, hη, ρ, m, β, ϱ, ψ, a, z, M⟩ := bounded_term_model_exists D J E r A P ϖ s col n hIndexJ cm F t.ws n1
  have hMuCondition := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, hLevelSpec⟩ := lv r A ϖ s col E η P.μ t.ws hη hMuCondition
  replace hLift := hLift r A ϖ s col E η P.μ t.ws hη hMuCondition
  replace psi := psi r A ϖ s col E η P.μ t.ws hη hMuCondition
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : weights5 s), termModel J E h ν (mul_supported A ϖ s col univ) ρ β ϱ ψ a z n →
      IsAdmissibleConjugator E h ν (mul_supported A ϖ s col univ) K K' → ∀ i, termModel J E h ν (mul_supported A ϖ s col univ) (![ρ, powAct ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (derive_bound_from_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', k1_2, -, hLower8, hUpper⟩ := hLift univ I' β₀ π t.height_bound_of_offdiag
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.hControl5.1).2 _ _ K K' (fun i => (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).1) (k1_2 _ subset_rfl) hLower8 hDBound hSubspaceCondition hSizeBound
  have hTwo := two ρ β K K' M (k1_2 _ subset_rfl)
  have ad : ∀ i, firstCoordsSubmodule (![ρ, powAct ρ K K'] i) (totalVariationDistance (Upper s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (derive_bound_from_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hTwo i)).2.1 (blockProjectionMatrix (Upper s (I' i) (π i))) fun p q => by
    rw [blockProjectionMatrix, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  obtain ⟨o, N₀, hNZeroSpec, ho⟩ := t.pr
  have p1 := fun i => derive_paired_subspace_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hTwo i) _ _ _ _ N₀ _ (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (hNSpec i) ((ho i).2 ▸ (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).2 o (ho i).1)
  obtain ⟨-, -, hMBound, hMCompat, hMRel, hMMap, hMSpec⟩ := derive_bound_from_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (k1_2 _ subset_rfl) (hUpper col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.killingMatrix2
  have hWtOneCardPos : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.exists_mem_wt_apply_eq_one o).imp fun _ => mem_filter.2)
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 hWtOneCardPos
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, reindexRat (τ i) y = y → ∀ v ∈ D.pp y, reindexRat (τ i) v = v →
      ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2 * realSquareMatrix (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 hLeMul3 v hv u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 hLeMul3).2 v hv u4), trace_sq_real_eq_killing hq]
    push_cast
    ring⟩
  refine ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨c, ⟨⟨hMBound, hMCompat, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, hIndexJ, fun i => (c.inv i).2.2.2, c.tr⟩, hMRel⟩, hMMap,
    fun i => (p1 i).2.1, g2, fun i => ?_⟩, hMSpec, _, pr⟩
  have lv := (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2, hSubspaceSpec, hFrame, R⟩ := sub _ _ _ _ _ _ _ _ (hTwo i).hControl5.1 _ _ _ lv (ad i) (c.inv i).1 (c.inv i).2.2.2 hSubspaceCondition
  obtain ⟨k, g, β', t1, t2⟩ := t.inner_frame_apply_eq_matrix_sum i
  obtain ⟨G, G', k1_2, hPairCondition, hLower8, -⟩ := hLift _ _ β' 0 t1
  obtain ⟨u1, hLeMul3⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', hTauSpec, hCombinedBound⟩ := hLeMul3 _ _ G G' (fun j => (hLevelSpec _ _ _ t1 j 0).1) (k1_2 _ subset_rfl) hLower8 s1.hom.1 hSubspaceSpec hFrame
  obtain ⟨U', un⟩ := psi _ _ _ g t2 (t1.sub 0).2
  have M' := two _ _ G G' (hTwo i) (k1_2 _ (subset_univ _))
  have hAtIndex := he i
  generalize ![ρ, powAct ρ K K'] i = ρ at M' R u1 hTauSpec hCombinedBound
  generalize ![β, K' * β] i = β at M' hAtIndex
  have all : ∀ j, IsRootOfBoundedPoly H J' E h ν (mul_supported A ϖ s col (I' i)) (![ρ, powAct ρ G G'] j ∘ₗ (hMem8 φ).mulVecLin) ∧ firstCoordsSubmodule (![ρ, powAct ρ G G'] j ∘ₗ
      (hMem8 φ).mulVecLin) (totalVariationDistance (Upper s (univ.image g) 0)) (τ' j) ∧ Intertwines (![β, G' * β] j) (blockProjectionMatrix (Upper s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, hTauSpec, hAtIndex⟩, u1 G G' (k1_2 _ subset_rfl), hCombinedBound, ?_⟩
    have hInv := (k1_2 _ subset_rfl).inv.1
    show G' * β * hMem8 (e i) = blockProjectionMatrix (Upper s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * hMem8 (e i) = _ from hAtIndex, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← hInv, ← mul_assoc, mul_assoc G', hPairCondition _ lv.scaleChain.2.2, ← mul_assoc,
      mul_eq_one_comm.1 hInv, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1, c', fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, indexFamily, v1, -, -, -, R''⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ (hLevelSpec _ _ _ t1 j 0).1 b (c'.inv j).1 (c'.inv j).2.2.2 hSubspaceSpec
  obtain ⟨e', hWidthBound, hWeightCondition, hWeightSpec⟩ := hWeightConstruction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) H H' φ (φ * φ') J' indexFamily _ _ _ U' (e i) R' (by
    rwa [show hMem8 (φ * φ') = hMem8 φ * hMem8 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1, hWidthBound, hWeightCondition, s2.symm ▸ hWeightSpec⟩

end PureShimura2.LieFrameReduction
