/- Reading edition
Constructs representations sending sl2 generators to prescribed matrices, bounds the
images of basis vectors through iterated growth functions, and derives bounded term models
under dominance.
-/

import P.SpecialPoints.T.TorsionRigidityHeightTransfer
import P.PureShimura.B.BoundedTermModelFromCanonicalHeights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.LieFrameReduction.S
open Matrix Complex PureShimura2.L PureShimura2.LT.M
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2)
open LT.A (IsIntegralAutomorph Place2)
open Top.U (padicVal hqMem3)
open PureShimuraBounds2.LatticeExpressionJoinBound (DominatesIterates BoundedLinearSystemSolutions BoundedNumberFieldAndConjugates frameCoordinateAndSubspaceBounds BoundedFrameMatrixExists self_le_ground exists_model_with_given_periods large_growth_iterate up b2 height_bound_one height_bound_map bound_of_injective_map height_bound_mul height_bound_sub height_bound_neg height_bound_prod height_bound_sum_mul matrix_height_bound_mul matrix_height_bound_sum matrix_height_bound_ad bounded_datum_iff_lattice_and_point bounded_datum_mono)
open PureShimuraBounds2.LatticeExpressionJoinBound.TorsionRigidity
open PureShimuraBounds2.AlgebraicHeight (alg_bound_mono bounded_zero3 of_int_cast_abs_le bounded_inv permutation_expansion_mono)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : TriBits} {𝔉 𝔊 : ℕ → ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem exists_representation_with_sl2_images {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.RationalSlTwoFrame D.L J E A ⊤) {ϖ s col} (hIndexJ : J ∈ D.X) (cm : Lie.IsSpecialPoint E) (hFull5 : P.IsGaloisCompatible2)
    (w : WeightStringData A ϖ s col) : ∃ ρ, IsRootOfBoundedPoly D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (mul_supported A ϖ s col Finset.univ) ρ ∧
      ((∀ i, ρ (P.e i) = IsRelated s i ∧ ρ (P.f i) = (IsRelated s i)ᵀ) ∧ ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) ∧
      (∀ σ, ∃ q : ℚ, bracket2 ρ σ (permutationTags J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (bracket2 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * bracket2 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (Place2 E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hIndexJ
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.isKilling_of_period D.L ℂ pt
  have d := det_ne_zero_of_cartan P.isActiveSlot.1
  have r' := raising_satisfies_relations w.two w.neg w.hStepMem w.rowSchedule
  have top := EndomorphismLevelData.top P pt cm
  obtain ⟨sf, progression2⟩ : _ ∧ IsTranslationBound (L := G D.L) A P.e P.f := EndomorphismLevelData.progression2 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', hRhoSpec, val', z'⟩ := progression2.exists_matrix_rep d w.two ne r' raising_conjTranspose_eq_transpose top
  have hSingleBasisMatrixEq : ∀ i, translationSum A ϖ s col (Pi.single i 1) = IsRelated s i := fun i => Matrix.ext w.shift_single_apply
  have sk := fiberPerm (starConj D.L) degree_closure_realization starConj_starConj (fun i => (P.mem i).2.2) top hRhoSpec val' z' sf
  have hCoordTransform := fun x => nsmul_eq_zero_of_mem_kernel (x := x) top hRhoSpec val' progression2 r' d w.two ne fun i => hSingleBasisMatrixEq i ▸ w.shift_single_ne_zero i
  have dq := fun σ : IsIntegralAutomorph => exists_rat_diagonal_rep (L := G D.L) (x := σ.symm ∘ permutationTags J) hRhoSpec val' z' progression2 d (raising_bracket_self_diagonal w.two w.hStepMem w.rowSchedule) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(symm_eigenvector_of_eigenvector (P.third_joint_of_generation_and_bounds σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (symm_eigenvector_of_eigenvector (EndomorphismLevelData.basisThreePointLimit P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have hEmbeddingOrRhoZero : ∀ σ : IsIntegralAutomorph, Place2 E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (hFull5 σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (EndomorphismLevelData.isFormula_set_eq P cm σ i).symm).trans (z' _ (star_mem_centralizer (starConj D.L) degree_closure_realization
      starConj_starConj (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((EndomorphismLevelData.progression2 P cm σ).1 i).1⟩
  have l := w.exists_local_minimal_denominator (I := Finset.univ)
  have ran := all top ((mul_supported A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := hRhoSpec
  have val : ∀ i, ρ (P.e i) = IsRelated s i ∧ ρ (P.f i) = (IsRelated s i)ᵀ := val'
  replace hEmbeddingOrRhoZero : ∀ σ : IsIntegralAutomorph, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := hEmbeddingOrRhoZero
  replace dq : ∀ σ : IsIntegralAutomorph, ∃ q : ℚ, ρ (σ.symm ∘ permutationTags J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ mul_supported A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ mul_supported A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← hSingleBasisMatrixEq]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ mul_supported A ϖ s col Finset.univ → ρ x ∈ mul_supported A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ mul_supported A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have hBasisEntriesMemE : ∀ i p q, IsRelated s i p q ∈ E := fun i p q => by rw [IsRelated, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (Vec2 D.n ℂ) := ⨅ (σ : IsIntegralAutomorph) (_ : ¬ Place2 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, Place2 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨hIndexJ, cm, w.scaleChain w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (EndomorphismLevelData.hCompat7 P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, exists_rep_of_generator_data ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact hBasisEntriesMemE i, by rw [(val i).2]; exact fun p q => hBasisEntriesMemE i q p⟩) z' top, sk, fun x b => eq_zero_of_ad_eq_zero pt (ext_of_mulVec_single
    fun l => (EndomorphismLevelData.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (hEmbeddingOrRhoZero σ).imp_right fun y =>
    (y i).1, (val i).1.trans (hSingleBasisMatrixEq i).symm⟩, _, (hV _).2 fun σ => (hEmbeddingOrRhoZero σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (hSingleBasisMatrixEq i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, ⟨val, fun x u => z' x u⟩, fun σ => (dq σ).imp fun q e => by simp [bracket2, e, galoisMatrix_diagonal], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.monoElt, base_scale_input, u, v, ad_zero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : Vec2 D.n ℂ) := congrArg (fun w : Vec2 D.n ℂ => σ ∘ w) (hCoordTransform _ (b σ.symm) i).1
    rwa [comp_ad_mulVec, comp_symm_comp, comp_zero2] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [comp_ad_mulVec, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, degree4, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.exists_mem_wt_apply_eq_one i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact raising_bracket_self_diagonal w.two w.hStepMem w.rowSchedule i
  have hPairDefinedOverE : LT.A.Support2 E (LT.A.B D.L (P.e i) (P.f i)) := .monoElt (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [bracket2, ← map_mul, galoisMatrix_trace]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.eq_zero_of_zsmul_eq_zero cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from hPairDefinedOverE.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (hPairDefinedOverE.conj y).trans ((LT.A.degree_blockSum_ge P).shift2 i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [comp_ad_mulVec, lie, ((hEmbeddingOrRhoZero _).resolve_left u i).1]; simp
theorem rep_basis_bounded {r N₀ : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.RationalSlTwoFrame D.L J E A ⊤) {s : Finset (IntVector r)} (hIndexJ : J ∈ D.X) (cm : Lie.IsSpecialPoint E)
    (g₀ : PureShimuraBounds2.MonotoneWithAckermannLowerBound 𝔉) (ln : BoundedLinearSystemSolutions 𝔉) (sl : PureShimuraBounds2.LatticeExpressionJoinBound.BoxRow N₀ D.L) (sp : PureShimuraBounds2.LatticeExpressionJoinBound.SubFamily N₀ P) (ci : Fintype.card s ≤ N₀) {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 s}
    (lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (directionVector2 : (∀ i, ρ (P.e i) = IsRelated s i ∧ ρ (P.f i) = (IsRelated s i)ᵀ) ∧
      ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) (k) : PureShimuraBounds2.LatticeExpressionJoinBound.Condition (𝔉^[7] N₀) (ρ (Pi.single k 1)) := by
  have l := PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 0 2
  have B := large_growth_iterate g₀ sl.1 2
  have e : ∀ i, PureShimuraBounds2.LatticeExpressionJoinBound.Condition (𝔉^[2] N₀) (IsRelated s i) := fun i p q => by
    rw [IsRelated, of_apply]; split_ifs; exacts [height_bound_one B, bounded_zero3 (b2 B)]
  refine rho2 g₀ ln (ci.trans l) (sl.mono l) lie (fun W u => ?_) k
  have u1 := fun i => u _ ((sp.2 i).1.mono l) ((directionVector2.1 i).1.symm ▸ e i)
  have hLeMul3 := fun i => u _ ((sp.2 i).2.mono l) (by rw [(directionVector2.1 i).2]; exact fun p q => e i q p)
  have v : ∀ x : Vec2 D.n ℂ, (of fun (i : (Fin r ⊕ Fin r) × Fin D.n) j => ad D.L ℂ (i.1.elim P.e P.f) i.2 j) *ᵥ x = 0 ↔
      ∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0 := fun x => by
    have a : ∀ y, ad D.L ℂ x *ᵥ y = 0 ↔ ad D.L ℂ y *ᵥ x = 0 := fun y => by rw [ad_mul_vec_antisymm, neg_eq_zero]
    simp only [a]
    exact ⟨fun h i => ⟨funext fun j => congrFun h (.inl i, j), funext fun j => congrFun h (.inr i, j)⟩, fun h => funext fun ⟨i, j⟩ => by
      cases i; exacts [congrFun (h _).1 j, congrFun (h _).2 j]⟩
  have z : ∀ x : Vec2 D.n ℂ, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → x ∈ W := fun x y => Submodule.span_le.2
    (fun y p => (u y p.2.1 (by rw [directionVector2.2 y ((v y).1 p.1)]; exact fun _ _ => bounded_zero3 (b2 B))).1)
    (((ln _ _ _ _ 0 ⊤ (exists_model_with_given_periods g₀ sl.1) ((Fintype.card_fin _).trans_le (sl.2.1.trans (self_le_ground g₀ N₀))) (fun ⟨i, j⟩ k => by
      cases i; exacts [matrix_height_bound_ad g₀ sl (sp.2 _).1 j k, matrix_height_bound_ad g₀ sl (sp.2 _).2 j k]) fun _ => bounded_zero3 (b2 (exists_model_with_given_periods g₀ sl.1))).1 fun _ =>
      ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).1 x ((v x).2 y))
  exact all (L := G D.L) (EndomorphismLevelData.top P (connectedComponentIn_subset _ _ hIndexJ) cm) W z (fun i => ⟨(u1 i).1, (hLeMul3 i).1⟩)
    fun i x y => ⟨(u1 i).2 x y, (hLeMul3 i).2 x y⟩
theorem boundedTermModel_of_dominance (hg : DominatesIterates 𝔉 𝔊) (ln : BoundedLinearSystemSolutions 𝔉) (exists_galois_basis : BoundedNumberFieldAndConjugates 𝔉) (fix_advice : frameCoordinateAndSubspaceBounds 𝔉) (fs : BoundedFrameMatrixExists) (lv : CanonicalHeights2) : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedTermModelExists 𝔊 :=
    fun D N₀ J E r A P ϖ s col n sd sp hSlopeAux lw hWeightAux hIndexJ cm hFull5 w hn => by
  classical
  have pt : J ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hIndexJ
  have := cm.1
  have cr : ∀ (σ : IsIntegralAutomorph) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((EndomorphismLevelData.progression2 P cm σ).1 i).2.1]
  obtain ⟨ρ, R, directionVector2, dq, hRhoAux⟩ := exists_representation_with_sl2_images P hIndexJ cm hFull5 w
  choose q dq using dq
  have g₀ := hg.1
  have B := large_growth_iterate g₀ sd.1
  have l := fun k => PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 0 k k.zero_le
  have ci : Fintype.card s ≤ N₀ := (Fintype.card_coe s).trans_le hSlopeAux
  obtain ⟨-, -, ⟨K, hFieldSpec, hFieldAux, hDefinedOverBoundedField⟩, -, hMulLe⟩ := exists_galois_basis N₀ E sd.1 sp.1
  obtain ⟨m, lm, β, γ, f, sβ⟩ : ∃ m ≤ 𝔉^[2] N₀, ∃ β : Matrix s (Fin m) ℂ, ∃ γ, LT.M.Frame2 β γ K ∧ PureShimuraBounds2.LatticeExpressionJoinBound.Condition (𝔉^[1] N₀) β :=
    let ⟨β, γ, f, u, _⟩ := fs _ E K s (B 1) hFieldAux hDefinedOverBoundedField
    ⟨_, (Fintype.card_prod _ _).trans_le (mul_le_growth g₀ (B 1) (ci.trans (l 1)) ((Fintype.card_fin _).trans_le hFieldSpec)), β, γ, f, u⟩
  have st := fun a => LT.A.star_mem_of_cm cm (a := a)
  obtain ⟨α, a1, sα, a2, a3⟩ := (hMulLe cm).2.1
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K'⟩ := closureToolkit_nonempty F
  have re : ∀ σ : IsIntegralAutomorph, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, hXBound, hXAux⟩ := (exists_galois_basis _ F (B 1) ((hMulLe cm).1 F hF)).2.2.2.1 K' (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) (fun t => re _)
    fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (postcomposeConjugation _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have hXMemF := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.exists_rat_galois_trace (mul_mem_of_entries_mem2 (mul_mem_of_entries_mem2 (M := βᴴ) (fun p q => st _ (f.leftMem q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 hXMemF.1) (hE p), zero_mem _]) f.leftMem)
  obtain ⟨a, ha⟩ := f.exists_rat_matrix_intertwining (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ hDomain10 using fun k => f.exists_rat_matrix_intertwining (R.partitionEntropy k)
  have hPhaseAux := intertwines_galoisTwist hDomain10
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * bracket2 ρ σ (permutationTags J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, hZSpec⟩ := f.exists_real_descent (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.matrixBlock (hPhaseAux _) σ, f.matrixBlock (hPhaseAux _) τ, map_eq_of_agree_on_field f.leftMem e, map_eq_of_agree_on_field f.rightMem e]) fun σ => by
    rw [d0, d0, (hn σ (postcomposeConjugation σ)).2 fun _ _ => rfl, f.real_ceiling_bound (show Q β (fun σ => bracket2 ρ σ (permutationTags J)) (local_rules (∑ k, J k • realSquareMatrix (ϱ k))) by
      rw [localRules_sum_eq_complexRho]; exact hPhaseAux _) σ, star_map_smul_one]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have hInvNegReMemE : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (EndomorphismLevelData.hCompat7 P cm i)))
  obtain ⟨scaleFactor, sc, -, hScaleAux⟩ := fix_advice D N₀ J E r A ⊤ P (bounded_datum_iff_lattice_and_point.1 sd).1 hIndexJ cm sp
  replace hScaleAux := hScaleAux mem_realSpan_top
  have hLieAux := rep_basis_bounded P hIndexJ cm g₀ ln (bounded_datum_iff_lattice_and_point.1 sd).1 sp ci R.lie directionVector2
  have sh : PureShimuraBounds2.LatticeExpressionJoinBound.IsIrreducibleClosed (𝔉^[4] N₀) fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i := fun p => height_bound_prod (F := 𝔉) g₀ (B 3)
    ((Finset.card_fin r).trans_le ((scaleFactor.trans sd.2.1.1).trans (l 3))) fun i _ =>
      weight_zpow (F := 𝔉) g₀ (B 2) (bounded_inv (height_bound_neg (F := 𝔉) g₀ (B 1) (sc i))) ((lw _ p.2 i).trans (Int.ofNat_le.2 (l 2)))
  have hPsiMapBound : PureShimuraBounds2.LatticeExpressionJoinBound.Condition (𝔉^[8] N₀) (ψ.map (Rat.cast : ℚ → ℂ)) := by
    rw [hψ]
    exact matrix_height_bound_sum (F := 𝔉) g₀ (B 7) ((Finset.card_fin _).trans_le (hFieldSpec.trans (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 7))) fun t _ => bounded_map_automorph _ (matrix_height_bound_mul (F := 𝔉) g₀ (B 6) (ci.trans (l 6))
      (matrix_height_bound_mul (F := 𝔉) g₀ (B 5) (ci.trans (l 5)) (fun i j => alg_bound_mono (height_bound_map (starRingEnd ℂ) (sβ j i)) (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 5)) (matrix_bound_diagonal (B 5) fun p =>
        height_bound_mul (F := 𝔉) g₀ (B 4) (alg_bound_mono (height_bound_mul (F := 𝔉) g₀ (B 2) (alg_bound_mono sα (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 2)) hXBound) (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 3 4)) (sh p))) (sβ.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 6)))
  have hScalarBound := reduced_of_conj_bounded g₀ (B 2) ln (ci.trans (l 2)) f lm (sβ.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 2)) (X := α • 1) (by
    rw [smul_one_eq_diagonal]; exact matrix_bound_diagonal (B 2) fun _ => alg_bound_mono sα (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 2)) ha
  have sz := bounded_of_galois_conj_bounded g₀ (B 10) ln (ci.trans (l 10)) f (lm.trans (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 2 10)) (sβ.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 10)) hZSpec fun σ => by
    have u : |2 * n σ + 1| ≤ (𝔉^[8] N₀ : ℕ) := by
      have := (mul_le_growth g₀ sd.1 (b2 sd.1 (k := 3)) le_rfl).trans (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 8)
      have := b2 sd.1 (k := 1)
      have := abs_le.1 (hWeightAux σ)
      exact abs_le.2 ⟨by omega, by omega⟩
    have u1 := of_int_cast_abs_le (K := ℂ) u (b2 (B 8))
    have hLeMul3 := of_int_cast_abs_le (K := ℂ) (c := 2) (Int.ofNat_le.2 (b2 (B 8) (k := 2))) (b2 (B 8))
    push_cast at u1 hLeMul3
    rw [d0, smul_one_eq_diagonal, galoisTwist_eq_sum, Matrix.sum_apply]
    exact matrix_bound_diagonal (B 10) fun _ => height_bound_sub (F := 𝔉) g₀ (B 9) (height_bound_mul (F := 𝔉) g₀ (B 8) (height_bound_imaginary_unit (B 8)) u1) (height_bound_mul (F := 𝔉) g₀ (B 8) hLeMul3 (height_bound_sum_mul (F := 𝔉) g₀ (B 7)
      ((Finset.card_fin _).trans_le (sd.2.1.1.trans (l 7))) (fun k => alg_bound_mono (height_bound_map ofRealHom (hScaleAux k)) (PureShimuraBounds2.LatticeExpressionJoinBound.up g₀ N₀ 1 7)) fun k => bounded_map_automorph σ (hLieAux k) _ _))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨hInvNegReMemE i, EndomorphismLevelData.signMatrix P pt cm (.refl ℂ) i⟩, ρ, m, lm.trans (hg.iterate_le_dominating_scale N₀ 2), β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨?_, ⟨bounded_datum_mono (hg.iterate_le_dominating_scale N₀ 0) sd, hScaleAux.mono (hg.iterate_le_dominating_scale N₀ 1), sp.1.mono (hg.iterate_le_dominating_scale N₀ 0), ci.trans (hg.iterate_le_dominating_scale N₀ 0), fun k => (hLieAux k).mono (hg.iterate_le_dominating_scale N₀ 7)⟩,
    sh.mono (hg.iterate_le_dominating_scale N₀ 4), sβ.mono (hg.iterate_le_dominating_scale N₀ 1), fun i j => alg_bound_mono (bound_of_injective_map (Rat.castHom ℂ) Rat.cast_injective (hPsiMapBound i j)) (hg.iterate_le_dominating_scale N₀ 8),
    PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (hg.iterate_le_dominating_scale N₀ 4) hScalarBound, fun i j => alg_bound_mono (bound_of_injective_map ofRealHom ofReal_injective (sz i j)) (hg.iterate_le_dominating_scale N₀ 12)⟩
  clear sz hScalarBound hPsiMapBound sh hLieAux hScaleAux sc scaleFactor hXBound sα sβ lm hMulLe hFieldAux hDefinedOverBoundedField hFieldSpec ci l B g₀ hWeightAux lw hSlopeAux sp sd
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.leftMem, f.rightMem, f.exists_model_with_given_periods, f.gb, hψ, ha, a1,
    mul_mem a1 hXMemF.1, a2, by rw [star_mul', a2, hXMemF.2, neg_mul], a3, fun σ p => ?_⟩, hDomain10, fun σ => ⟨⟨_, (hZSpec σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (EndomorphismLevelData.signMatrix P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.prod_neg_one_pow_eq_pow_sum, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.cast_val_of_dvd σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases Place2.eq_zero_of_zsmul_eq_zero (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact hXAux t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using hXAux t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := local_rules (matrix_point_norm_two_sided ϱ z J)) (X' := fun σ => I • degree4 fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [matrix_point_norm_two_sided, two_smul, map_add, map_add, localRules_sum_eq_complexRho]; exact ((hPhaseAux _).add (hPhaseAux _)).add hZSpec)
      (fun σ => ?_) σ
    rw [dq, degree4, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, hNProp, hN⟩ := hRhoAux ⟨0, P.isActiveSlot.2⟩
  have t := (EndomorphismLevelData.progression2 P cm (.refl ℂ)).2.compatible_weights_of_flow_estimates w.two (fun i => (P.mem i).1) ⟨0, P.isActiveSlot.2⟩
  obtain ⟨N', e⟩ := LT.A.killing_self_eq_nat_add_four (L := D.L) (e := P.e ⟨0, P.isActiveSlot.2⟩) (f := P.f ⟨0, P.isActiveSlot.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.cast_val_of_dvd (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : SquareMatrix D.n ℚ, ∀ x y, (complexRho ϱ x * complexRho ϱ y).trace = x ⬝ᵥ hMem8 T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [complexRho, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← complexMatrix_mul, smul_eq_mul,
      show (hMem8 (ϱ i * ϱ j)).trace = hMem8 (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if Place2 E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show Place2 E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (hMem8 (T - (M / (N' + 4 : ℕ) : ℚ) • killingMatrix2 D.L ℚ)) x y =
      (complexRho ϱ x * complexRho ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, complexCast_sub, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [hMem8, killingMatrix2]
  have li := fun x y => f.ext (hPhaseAux _) (((hPhaseAux x).mul (hPhaseAux y)).sub2 ((hPhaseAux y).mul (hPhaseAux x))) fun σ => digitLinearCombo_ad R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.exists_const_smul_of_torsion_lifts (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, killing_symm]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.isActiveSlot.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.bracket_apply, LT.A.bracket_apply, li, li, killing_ad_mulVec_left, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← galois_comp_ratMatrix_mulVec] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.bracket_apply, f.trace ((hPhaseAux _).mul (hPhaseAux _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end PureShimura2.LieFrameReduction.S
