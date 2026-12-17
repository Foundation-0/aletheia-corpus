/- Reading edition
Produces full split gadgets cutting out rational blocks with bounded generators, and shows
such gadgets yield rational embeddings of smaller domain data whose image span equals the
block.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.S.SplitGadgetBlockCutouts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
open PureShimura2.LieFrameReduction (IsRootOfBoundedPoly weights5 IsIntegralMatrix2 degree4 blockProjectionMatrix totalVariationDistance HasLocalProductExpansion fiberTranslationCentralizer IsAdmissibleConjugator logT TrivialAnticommutant firstCoordsSubmodule)
open PureShimura2.W (reindexRat realSquareMatrix boundedIntegralGeneratorData)
open PureShimura2.SubdataAndModularForms (hMem8)
open PureShimuraBounds2 (ScaleAtLeast65536 ReducedFourVertexData flagWeightsSatisfy)
open PureShimuraBounds2.LatticeExpressionJoinBound (IsIrreducibleClosed BoundedRepresentation BoundedLinearSystemSolutions frameCoordinateAndSubspaceBounds BoundedSubdatumBasis BoundedSubdatumReduction DominatesIterates height_bound_map height_bound_sum_mul height_bound_sub vector_height_bound_mul_vec b2 large_growth_iterate up bounded_datum_mono bounded_datum_iff_lattice_and_point)

section
variable {n r : ℕ} {L : LieLattice2 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem IsSplitGadget.toNormedData {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} (t : IsSplitGadget L E A e f c) (cm : IsSpecialPoint E) (isActiveSlot : eligible A ∧ 0 < r) (F : GaloisCompatibility L E e f)
    {J : Vec2 n ℝ} {μ : IsIntegralAutomorph → Fin r → ℤ} (h : ∀ σ i, B L (permutationTags J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : RationalSubspace n}
    (s : Lie.Sub L (degreeBlock U)) (m : ∀ σ i, S σ (e i) ∈ degreeBlock U) (g : ∀ W, (∀ σ, ∀ x ∈ generatedLieSubmodule L e f, S σ x ∈ W) → degreeBlock U ≤ W) :
    ∃ P : RationalSlTwoFrame L J E A U, P.IsGaloisCompatible2 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, isActiveSlot, fun i => ⟨t.e0 i, fun k => ⟨t.hMemSmul i k, t.hMem54 i k⟩, t.isFormula_set_eq i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.hEq6 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => galoisMap_mem_of_generators w.1 (fun i => ⟨w.2 σ i, by
      rw [t.IsBoundedIntegral]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W hWidthBound periodVector3 σ i j => (F σ).elim
    (fun p => standard_le hWidthBound periodVector3 (bracket_mem_generated (t.galoisMap_mem_generated cm p (e_mem_generated i)) (e_mem_generated j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : Place2 E σ (.refl ℂ)
  · rcases Place2.eq_zero_of_zsmul_eq_zero cm p.symm with k | k
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).congr k]; exact t.logHeight2 i j
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).conj k, show S powAct (S (.refl ℂ) (B L (e i) (f i))) = _ from t.shift2 i, map_neg, LinearMap.neg_apply,
        t.logHeight2, neg_zero]
  · exact t.stabilizer_proj_eq_of_cond_indep F p (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) (bracket_mem_generated (e_mem_generated j) (f_mem_generated j))
end

variable {D : Datum2} {J : Vec2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 subspace3 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ) (ln : BoundedLinearSystemSolutions Φ) (b₀ : ScaleAtLeast65536 N) (c₀ : D.n ≤ N) (s₀ : ∀ k, PureShimuraBounds2.LatticeExpressionJoinBound.Condition N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem irreducible_closed_of_block {x : Vec2 D.n ℂ} (a : x ∈ HasCompatibleGaloisLift E ρ) (v : PureShimuraBounds2.LatticeExpressionJoinBound.Condition N (ρ x)) : IsIrreducibleClosed (Φ N) x := by
  let M : Matrix ({σ : IsIntegralAutomorph // σ = .refl ℂ ∨ ¬ Place2 E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [rep_apply_eq_sum_basis, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have hMulVecProp : IsIrreducibleClosed N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show flagWeightsSatisfy N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(mem_galoisKernelMeet_iff.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (b2 b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => height_bound_map l.1.1.symm.toRingHom (s₀ k _ _)) hMulVecProp).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : IsIntegralAutomorph, σ = .refl ℂ ∨ ¬ Place2 E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact injOn_galoisKernelMeet R (mem_galoisKernelMeet_iff.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((mem_galoisKernelMeet_iff.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem exists_bounded_split_gadget (a2 : Siegel2.F.GaloisTransitivity) (le : subspace3 ≤ 𝔪) {N₀ : ℕ} (hLevel24 : BoundedRepresentation N₀ E h ν subspace3) (l : N₀ ≤ N) : ∃ (V : RationalSubspace D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : RationalSlTwoFrame D.L J E A V), P.IsGaloisCompatible2 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ degreeBlock V ↔ ∀ σ, ρ (S σ v) ∈ subspace3) ∧ (∀ x ∈ HasCompatibleGaloisLift E ρ, ρ x ∈ subspace3 → x ∈ degreeBlock V) ∧
      ∀ i, IsIrreducibleClosed (Φ N) (P.e i) ∧ IsIrreducibleClosed (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, hRegular, g1, g2, hComp, hCompBound, hSizeBound, hGLe, ⟨hDoubleG, hDoubleBound⟩, hRest⟩ := hLevel24
  choose x x1 scaled_C_zero_add_beta_le_C_zero_aux using fun i => exists_preimage_in_meet R (le (hDoubleBound i).1)
  choose y theta_mem_projective_cone y2 using fun i => exists_preimage_in_meet R (le (hDoubleBound i).2)
  have t : IsSplitGadget D.L E A x y c := ⟨fun i => (hGLe i).1, fun i z => (hGLe i).2.1 (by rw [← scaled_C_zero_add_beta_le_C_zero_aux, z, map_zero]),
    fun i => supportedOn_of_entries_mem R a2 (x1 i) (by rw [scaled_C_zero_add_beta_le_C_zero_aux]; exact (hGLe i).2.2.1), fun i => supportedOn_of_entries_mem R a2 (theta_mem_projective_cone i) (by rw [y2]; exact fun p q => (hGLe i).2.2.1 q p),
    fun i => injOn_galoisKernelMeet R (galoisMap_mem_of_fixing conj_agrees_on_field (x1 i)) (Submodule.smul_mem _ _ (theta_mem_projective_cone i)) (rep_conj_eq_of_skew R (by
      rw [map_smul, scaled_C_zero_add_beta_le_C_zero_aux, y2, mul_smul_comm]; exact (hGLe i).2.2.2.1)),
    fun i j => injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [rep_bracket R, rep_bracket R, map_smul, scaled_C_zero_add_beta_le_C_zero_aux, scaled_C_zero_add_beta_le_C_zero_aux, y2, Int.cast_smul_eq_zsmul]; exact ((hGLe i).2.2.2.2.2 j).2),
    fun i j d => injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R _ (theta_mem_projective_cone j)) (zero_mem _) (by rw [rep_bracket R, scaled_C_zero_add_beta_le_C_zero_aux, y2, (((hGLe i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ Place2 E σ (.refl ℂ) → ∀ u ∈ HasCompatibleGaloisLift E ρ, ∀ v ∈ HasCompatibleGaloisLift E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R _ b) (zero_mem _) (by rw [rep_bracket R, (mem_galoisKernelMeet_iff.1 a σ).resolve_left p]; simp)
  have hbStep : Lie.Sub D.L (subspace3.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [monoElt, R.lie]; exact hDoubleG _ a _ b)
  have hWidthBound : generatedLieSubmodule D.L x y ≤ HasCompatibleGaloisLift E ρ := standard_le (fun u _ v b => bracket_mem_galoisKernelMeet R u b) fun i => ⟨x1 i, theta_mem_projective_cone i⟩
  have periodVector3 : generatedLieSubmodule D.L x y ≤ subspace3.comap ρ := standard_le hbStep fun i => ⟨Submodule.mem_comap.2 (by rw [scaled_C_zero_add_beta_le_C_zero_aux]; exact (hDoubleBound i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (hDoubleBound i).2)⟩
  have hMemOfTarget : ∀ u ∈ HasCompatibleGaloisLift E ρ, ρ u ∈ subspace3 → u ∈ generatedLieSubmodule D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := hRest (a := (generatedLieSubmodule D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, bracket_mem_generated a b, rep_bracket R u v⟩, fun i => ⟨⟨_, e_mem_generated i, scaled_C_zero_add_beta_le_C_zero_aux i⟩, _, f_mem_generated i, y2 i⟩⟩ b
    rwa [← injOn_galoisKernelMeet R (hWidthBound c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : IsIntegralAutomorph, (subspace3.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ subspace3 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := evalRight a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have hMemSpan : ∀ u ∈ generatedLieSubmodule D.L x y, u ∈ degreeBlock V := fun u a => (mv u).2 fun σ => (mem_galoisKernelMeet_iff.1 (hWidthBound a) σ).elim (fun p => periodVector3 (t.galoisMap_mem_generated cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.toNormedData cm ⟨⟨t.two, fun i j d => (((hGLe i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, hCompBound⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (theta_mem_projective_cone j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← galoisMap_galoisMap_symm σ (permutationTags J), ← galoisMap_bracket, injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R (S σ.symm (permutationTags J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.third_joint_of_generation_and_bounds σ _).trans (by
        rw [map_smul, scaled_C_zero_add_beta_le_C_zero_aux, (hGLe i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), galoisMap_smul, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => comap_galoisMap_subalgebra hbStep σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => galois_mem_rationalSpan σ _ (hMemSpan _ (e_mem_generated i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := exists_finite_galois_transversal R
      choose u u1 hLeMul3 using fun σ : IsIntegralAutomorph => exists_preimage_in_meet R (R.ran (S σ.symm v))
      rw [eq_of_galois_images_eq R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (hMemOfTarget _ (u1 σ) (by rw [hLeMul3]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := rep_galois_eq_zero R p (x := S σ.symm v - u σ) (by rw [map_sub, hLeMul3, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← galoisMap_galoisMap τ σ, galoisMap_galoisMap_symm] at this
  exact ⟨V, r, A, P, p1, g2, g1, hSizeBound, mv, fun u a b => hMemSpan u (hMemOfTarget u a b), fun i =>
    ⟨irreducible_closed_of_block R ln b₀ c₀ s₀ (x1 i) (scaled_C_zero_add_beta_le_C_zero_aux i ▸ (hRegular i).mono l), irreducible_closed_of_block R ln b₀ c₀ s₀ (theta_mem_projective_cone i) (y2 i ▸ fun p q => (hRegular i).mono l q p)⟩⟩
end

def IsRelated (J : Vec2 D.n ℝ) (V : RationalSubspace D.n) (H : Datum2) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - realMatrix α *ᵥ H.y₀) * realMatrix α = 0 ∧
  Function.Injective (hMem8 α).mulVec ∧ (∀ x y, hMem8 α *ᵥ B H.L x y = B D.L (hMem8 α *ᵥ x) (hMem8 α *ᵥ y)) ∧
    (∀ y, hMem8 α *ᵥ B H.L (permutationTags H.y₀) y = B D.L (permutationTags J) (hMem8 α *ᵥ y)) ∧ ∀ v, v ∈ degreeBlock V ↔ ∃ x, hMem8 α *ᵥ x = v
section
variable {V : RationalSubspace D.n} {H H' : Datum2} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem integral_cast_maps_eq {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : intToComplex φ = hMem8 (φ.map Int.cast) ∧ graphPoint φ = realMatrix (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem exists_related {r A} (hIndexJ : J ∈ periodPoints2 D.L) (P : RationalSlTwoFrame D.L J E (r := r) A V) : ∃ H α, IsRelated J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := exists_reduced_subdomain hIndexJ P
  rw [(integral_cast_maps_eq φ).1] at k
  rw [(integral_cast_maps_eq φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem growthRate (inj : Function.Injective (hMem8 α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => ratCast_matrix_injective (inj ((ratCast_mulVec_comm α x).symm.trans
    ((congrArg ratVecToComplex e).trans (ratCast_mulVec_comm α y))))).trans (Module.finrank_fin_fun ℚ)
theorem ad_intertwine (hm : ∀ x y, hMem8 α *ᵥ B H.L x y = B D.L (hMem8 α *ᵥ x) (hMem8 α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => ratCast_matrix_injective (by simp only [← mulVec_mulVec, rat_cast_ad_mulVec, ratCast_mulVec_comm α, hm])
theorem IsRelated.range_mulVecLin_eq (e : IsRelated J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => cast_mem_realSpan_iff.1 (ofReal_mem_rationalSpan_iff.1 ((e.2.2.2.2 _).2 ⟨ratVecToComplex y, (ratCast_mulVec_comm α y).symm.trans (congrArg ratVecToComplex a)⟩)),
    fun a => cast_mem_realSpan_iff.1 (ofReal_mem_rationalSpan_iff.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (ofReal_mem_rationalSpan_iff.2 (cast_mem_realSpan a))
  rw [← b]
  refine mem_rationalSpan_iff_forall_functional.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem IsRelated.sigma_equivariant (e : IsRelated J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.EquivariantBasisChanges H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : reindexRat β H'.y₀ = H.y₀) : IsRelated J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, hFlatRep⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, hMem8 (s * t) *ᵥ x = hMem8 s *ᵥ hMem8 t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.castMatrix_mul6 (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, hMem8 (1 : SquareMatrix a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.castMatrix_one4 (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, hMem8 β *ᵥ B H'.L x y = B H.L (hMem8 β *ᵥ x) (hMem8 β *ᵥ y) := (Top.U.IsAdjointIntertwiner.splitting_map ℂ i.2.2.1).monoElt
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← realCast_reindex_mulVec, w, hj],
    fun x => (hFlatRep x).trans ⟨fun ⟨y, k⟩ => ⟨hMem8 β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [ratMatrixToReal_mul, ← mulVec_mulVec, show realMatrix β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem hbStep (a2 : Siegel2.F.GaloisTransitivity) (hG : DominatesIterates Φ G) (ln : BoundedLinearSystemSolutions Φ) (pj : frameCoordinateAndSubspaceBounds Φ) (unitaryLieAlgebra : BoundedSubdatumBasis Φ) : BoundedSubdatumReduction G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N subspace3 U t ⟨s1, s2, hIterates, hMidStep, hDoubleAck⟩ l hLevel24 a i j hIdx
  have g := hG.1
  have b₀ := s1.1
  have hIndexJ := mem_periods_of_mem_domain R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, hSpecV, sp⟩ := exists_bounded_split_gadget R ln b₀ s1.2.1.1 hDoubleAck a2 l.scaleChain.2.1 hLevel24 le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := exists_related hIndexJ P
  obtain ⟨H, β, β', φ, hOneLeITwo, -, hOneLeSecond, hScaledSecondLe, hSecondCubicLe, t1, t2, hTraceLift, -⟩ := unitaryLieAlgebra D H₀ (Φ^[2] N) α₀ J ((bounded_datum_iff_lattice_and_point.1 s1).1.mono (up g N 0 2)) (growthRate e₀.2.1) (ad_intertwine e₀.2.2.1)
    (e₀.range_mulVecLin_eq ▸ (pj D _ J E _ _ V P ((bounded_datum_iff_lattice_and_point.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨hIterates.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, hFlatRep⟩ := e₀.sigma_equivariant hOneLeITwo hOneLeSecond hScaledSecondLe hSecondCubicLe
  obtain ⟨hLeft, hRight⟩ := integral_cast_maps_eq φ
  rw [hTraceLift] at hLeft hRight
  generalize α₀ * β = α at *
  have hMemComponent : H.y₀ ∈ hermitianDomain2 H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : IsRootOfBoundedPoly H H.y₀ E h ν subspace3 (ρ ∘ₗ (hMem8 α).mulVecLin) := ⟨⟨hMemComponent, R.mem.2.1, l.scaleChain.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (rep_bracket R _ _), fun k => rep_entries_mem_of_supported R (x := hMem8 α *ᵥ Pi.single k 1) (by
      rw [← rat_cast_single_one, ← ratCast_mulVec_comm]; exact ratCast_supportedOn _), fun x => by have := rep_conjTranspose_skew R (hMem8 α *ᵥ x); rwa [galoisMap_ratMatrix_mulVec] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (galoisMap_ratMatrix_mulVec α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((hFlatRep _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := exists_preimage_in_meet R (l.scaleChain.2.1 b)
      obtain ⟨x, rfl⟩ := (hFlatRep x).1 (hSpecV x c b)
      exact ⟨x, rfl, fun σ => (mem_galoisKernelMeet_iff.1 c σ).imp_right (congrArg ρ (galoisMap_ratMatrix_mulVec α σ x)).symm.trans⟩, fun σ x => by
      have := rep_bracket_J_symm R σ (hMem8 α *ᵥ S σ x)
      rwa [← hj, galoisMap_ratMatrix_mulVec, galoisMap_ratMatrix_mulVec, galoisMap_bracket, galoisMap_symm_galoisMap] at this⟩
  have sα : ReducedFourVertexData (Φ^[3] N) α := hTraceLift ▸ t2.map (Int.castRingHom ℚ)
  have hSingleProp : ∀ k, PureShimuraBounds2.LatticeExpressionJoinBound.Condition (Φ^[4] N) ((ρ ∘ₗ (hMem8 α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (rep_apply_eq_sum_basis (ρ := ρ) (hMem8 α *ᵥ Pi.single k 1) p q).symm ▸ height_bound_sum_mul g (large_growth_iterate g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (hMem8 α) k ▸ height_bound_map (Rat.castHom ℂ) (sα u k)) fun u => (hDoubleAck u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, hPropV, ⟨σ₀, hSigmaSpec⟩, hRestProp, -, hFinal⟩ :=
    exists_bounded_split_gadget R' ln (large_growth_iterate g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) hSingleProp a2 le_rfl hLevel24 (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => cast_mem_realSpan_iff.1 (ofReal_mem_rationalSpan_iff.1 ((hRestProp _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := exists_pos_rat_smul_killing P' (φ := φ) (hLeft ▸ inj) (hLeft ▸ hm)
  rw [hRight] at hq
  have im := complex_dimension_sl_two hIndexJ H.mem (Φ := realMatrix α) (fun x y e => ofReal_injective2 (inj ((realCast_reindex_mulVec α x).symm.trans ((congrArg permutationTags e).trans (realCast_reindex_mulVec α y)))))
    (Top.U.IsAdjointIntertwiner.splitting_map ℝ (ad_intertwine hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := project2 V) fun x =>
    ⟨fun b => ((hFlatRep _).1 (ofReal_mem_rationalSpan_iff.2 b)).elim fun w e => (real_ceiling_bound (x := w) (inj (by rw [← galoisMap_ratMatrix_mulVec, e, conjMap_ofReal]))).imp fun y f =>
      ofReal_injective2 ((realCast_reindex_mulVec α y).trans (by rw [f, e])), fun ⟨y, e⟩ => ofReal_mem_rationalSpan_iff.1 ((hFlatRep _).2 ⟨permutationTags y, (realCast_reindex_mulVec α y).symm.trans (congrArg permutationTags e)⟩)⟩
  have hThirdIter := bounded_datum_mono (hG.iterate_le_dominating_scale N 3) t1
  have hZeroIter := hIterates.mono (hG.iterate_le_dominating_scale N 0)
  have hEigenCompat : ∀ (ω : SquareMatrix D.n ℚ) (ω' : SquareMatrix H.n ℚ) (f : ℂ), (∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (hMem8 α *ᵥ hMem8 ω' *ᵥ x) = f • ρ (hMem8 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => ratCast_matrix_injective (eq_of_galois_images_eq R fun σ => by simp only [← mulVec_mulVec, ratCast_mulVec_comm, galoisMap_ratMatrix_mulVec, b, c])
  have qs : ∀ {k} (q : ℚ) (x : Vec2 k ℂ), hMem8 (q • 1 : SquareMatrix k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linearMap_ext_of_rat_vectors (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (ratCast_mulVec_comm _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - reindexRat α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => hSigmaSpec (funext fun k => ?_), (Top.U.hasFiniteDegreeSteps_of_frame P' H.mem).2⟩,
    growthRate inj, fun x => ⟨ad_intertwine hm x, by rw [← realMatrix_mulVec_cast, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (domain_slice_eq_fixed_locus R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, hThirdIter, PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (hG.iterate_le_dominating_scale N 3) sα,
    IsIrreducibleClosed.mono (R := Φ (Φ^[4] N)) (hG.iterate_le_dominating_scale N 5) fun u => height_bound_sub g (large_growth_iterate g b₀ 4) (s2.mono (up g N 0 4) u) (vector_height_bound_mul_vec g (large_growth_iterate g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (PureShimuraBounds2.LatticeExpressionJoinBound.Condition.map (Rat.castHom ℝ) sα) (bounded_datum_iff_lattice_and_point.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨hThirdIter, H.y₀, hMemComponent, E, r, A, P', R.mem.2.1, p1, p2, hPropV, hZeroIter, fun u => (hFinal u).imp (.mono (hG.iterate_le_dominating_scale N 5)) (.mono (hG.iterate_le_dominating_scale N 5))⟩, R',
    hThirdIter, (bounded_datum_iff_lattice_and_point.1 hThirdIter).2, hZeroIter, hMidStep.trans (hG.iterate_le_dominating_scale N 0), fun k => (hSingleProp k).mono (hG.iterate_le_dominating_scale N 4)⟩
  · refine int_eq_of_imaginary_smul (x := S σ₀ (P'.e k)) ?_ (galoisMap_ne_zero ((degree_blockSum_ge P').e0 k))
    rw [← third_joint_of_generation_and_bounds, show permutationTags H.y₀ = 0 from congrArg permutationTags b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (hFlatRep v).1 b
    exact (hFlatRep _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := exists_real_scalar_of_bounded R b
    exact (exists_integral_realizing R' a2 c d).imp fun ω' g => ⟨g.1, hEigenCompat ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := exists_real_scalar_of_bounded R' b
    exact (exists_integral_realizing R a2 c d).imp fun ω' g => ⟨g.1, hEigenCompat ω' ω f g.2 e⟩
  · simpa [mul_apply, killingMatrix2, realMatrix, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := hIdx
    obtain ⟨f, c, d, e⟩ := exists_real_scalar_of_bounded R b
    obtain ⟨v, hvSpec⟩ := exists_rat_vector_rep_ne_zero R'
    refine (exists_integral_realizing R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => ratCast_matrix_injective (eq_of_galois_images_eq R fun σ => ?_))⟩
    have := g.2 (ratVecToComplex v)
    rw [u, qs, map_smul] at this
    rw [ratCast_mulVec_comm, ratCast_mulVec_comm, galoisMap_ratMatrix_mulVec, galoisMap_ratMatrix_mulVec, e, qs, map_smul, smul_left_injective ℂ hvSpec this]

end PureShimura2.LT.A
