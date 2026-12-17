/- Reading edition
Proves frame conditions are preserved by translations and automorphisms, and that points
satisfying all theta relations of a translate lie in its congruence-subgroup orbit,
assembling further consequences from valuation inputs.
-/

import P.PureShimura.N.NilpotentCurvesAndBlockBounds
import P.PureShimura.P.ProductDomainsAndBlockMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K PureShimura2.L Filter Topology PureShimura2.LinearGroup PureShimura2.LinearGroup.SubmoduleModel
open Transfer4 (CoordDual digitIndex logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}

section
variable {s : TaggedSlotIndex} {E E' : Frame2 s D} {q : SquareMatrix s.s.N ℂ} {Z : Vec2 s.s.N ℂ} {y : Vec2 D.n ℝ}
theorem automorphism_of_two_frames (a : productCoeff s E 0 y) (b : productCoeff s (q * E) 0 y) : Lie.isAutomorphismMatrix s.H.L q ∧ isWeightTriangular s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := exists_automorphism_of_frames a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := productCoeff_zero_iff2.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.e_mul_s_mul z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem product_coeff_translate {d α} (a : productCoeff s E Z y) (k : IsBoundedIsogeny D D d α) (e : E' * ratMatrixToComplex α = E) : productCoeff s E' Z (translateWitt α y) :=
  productCoeff_exp_neg_mul_iff.1 (frame_isogeny_translate (productCoeff_exp_neg_mul_iff.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem product_coeff_mul (a : productCoeff s E Z y) (b : Lie.isAutomorphismMatrix s.H.L q) (f : isWeightTriangular s.H s.μ q) : productCoeff s (q * E) (q *ᵥ Z) y := by
  have := frame_mul_automorphism (productCoeff_exp_neg_mul_iff.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, productCoeff_exp_neg_mul_iff] at this
end

theorem exists_congruence_of_theta_relations (pd : ProductDatumExists) (inducedMap : ProductCompatibility3) (lp : productCompat) (ignoreExtra : positiveRepresentationTraceBounds) (minLie : F.MinimalLieDomainProperties) {d M α x x'} (b : IsBoundedIsogeny D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (hxMem11 : x ∈ D.X) (hxPrimeMem3 : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (translateWitt α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.level2 M, ∃ γ' ∈ D.level2 M, x' = act2 γ' (translateWitt α (act2 γ x)) := by
  obtain ⟨D₂, ι, hPair⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (minLie D ⊤ x).1 ⟨hxMem11, fun _ _ _ _ => trivial, fun _ _ => LatticeModel.mem_realSpan_top _⟩
  obtain ⟨G, hG⟩ := (inducedMap D D D₂ ι hPair).1 V α
  have hGraphSub := ((inducedMap D D D₂ ι hPair).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (ignoreExtra D D D₂ ι hPair C C M V α G x (realMatrix α *ᵥ x) m h3 ⟨v1, b.2.1.2 x hxMem11, fun a _ => ⟨fun a' _ =>
    (ad_mulVec_of_hom b.2.1 a a').symm, by rw [← realMatrix_mulVec_cast]; exact (harm.monoElt (realMatrix_mul_ad_eq_ad_mul b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', stateAt ι (C.θ M) (C.θ M) (prob ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [stateAt, baseChangePointMap_inl, baseChangePointMap_inr]
  obtain ⟨γ, g1, z, hZSpec, topGram⟩ := t2.ge (show prob ι x x' ∈ _ from ⟨(hPair.2.1 x x').2 ⟨hxMem11, hxPrimeMem3⟩, fun _ u => by
    obtain ⟨j, P, hFirstCond, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P hFirstCond fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(hPair.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [baseChangePointMap_sub, hGraphSub]; exact ⟨(v2.ge ⟨c, LatticeModel.mem_realSpan_top _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι hPair).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := exists_paired_vector (e := ι) z
  rw [act2, a3, block_diag_map _ Int.cast_zero, block_diagonal_mulVec_pair, baseChangePointMap_inj] at topGram
  have hZEq := hZSpec.2
  rw [baseChangePointMap_sub, hGraphSub, mulVec_sub, sub_left_inj] at hZEq
  refine ⟨_, inv_mem a1, γ₂, a2, topGram.2.trans (congrArg (act2 γ₂) ?_)⟩
  rw [show x = act2 γ₁ z₁ from topGram.1, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply]
  exact hZEq.2
theorem hUpper13 (pd : ProductDatumExists) (inducedMap : ProductCompatibility3) (lp : productCompat) (ignoreExtra : positiveRepresentationTraceBounds) (minLie : F.MinimalLieDomainProperties) : HeckeCompatibilityAssembly := fun ln normSqSum hLnAux pos li D C g hGArg => by
  obtain ⟨c₁, h, pos⟩ := pos D C g hGArg
  obtain ⟨c₂, -, li⟩ := li D C g hGArg
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have hxMem11 := ((p2 _ _ (((p2 U h l).2 _ (block_of_block_add (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have hxPrimeMem3 := ((p2 _ _ (((p2 U' h' l').2 _ (block_of_block_add (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := exists_scaled_of_blockBound_add (j := 1) s
  obtain ⟨Z', s', z⟩ := exists_scaled_of_blockBound_add (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 fact_prime.ne_zero)) z
  subst e1
  have hPLeft := (p2 U h l).1 M k y E a
  have hMulAssoc : h⁻¹ * E' * ratMatrixToComplex α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have hCancel : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := automorphism_of_two_frames (q := h'⁻¹ * h) (frame_isogeny_translate hPLeft b hMulAssoc) (by rw [hCancel]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := exists_nilpotentCurve ln hPLeft s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : IsNilpotentFrameCurve e.toTaggedSlotIndex (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => translateWitt α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (productCoeff e.toTaggedSlotIndex · · (translateWitt α (w z))) hCancel (mulVec_smul _ z Z)).mp (product_coeff_mul (product_coeff_translate u b hMulAssoc) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, hKappa, f1⟩ := (normSqSum D C p e.v k₀ M wt m.1 m.2.1).2.1 x hxMem11
  obtain ⟨κ', f', hKappaPrime, hFPrime⟩ := (normSqSum D C p e.v k₀ M wt m.1 m.2.1).2.1 x' hxPrimeMem3
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (hFPrime a)
  obtain ⟨v, hVEq⟩ := exists_eval_at_prime_pow hLnAux e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [hVEq]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [hVEq]) r'
  refine exists_congruence_of_theta_relations (C := C) pd inducedMap lp ignoreExtra minLie b m.1 m.2.1 hxMem11 hxPrimeMem3 fun j P hFirstCond u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← isHomogeneous_eval_smul2 hFirstCond]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (translateWitt α (w z)) * C.θ M (translateWitt α (w z)) a.2 /
    C.θ 3 (translateWitt α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact taylorSeries_mul4 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x hxMem11)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero hKappa (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero hKappaPrime (pow_ne_zero _ (s2' a).1.2.1))))

theorem diagonal_equalizer_stable (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) {U y} (o : D.TorsionMatrixCompatibility U y) {γ} (g : γ ∈ D.level2 3)
    (e : act2 γ '' D.subspaceSlice U y = D.subspaceSlice U y) : (∀ z ∈ D.lieCenter U, castMap2 γ *ᵥ z = z) ∧ ∀ a ∈ U, castMap2 γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (minLie D U y).1 o
  obtain ⟨adjointPairs, hkAddTwo⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => hkAddTwo z (mem_centralizer_iff2.2 fun x a => mem_centralizer_iff2.1 m x (l a)), fun z k => ?_⟩
  have q : project2 V ⊓ D.pp y = project2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 l)) (by
    rw [finrank_inf_pp_eq_two_mul o, finrank_inf_pp_eq_two_mul t.1]; exact Nat.mul_le_mul_left 2 ((energyBounds D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, hbCond, hbSpec⟩ := exists_killing_orthogonal_projection V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killing_nondegenerate_on_real_span t.1 _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)) z
  have c := sub_mem k (l hbCond)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at hbSpec c
  have n : ∀ x, (∀ r ∈ project2 V, ad D.L ℝ x *ᵥ r ∈ project2 V) → ad D.L ℝ x *ᵥ countable_algebraicClosure_rat u ∈ project2 U ⊓ D.pp y → ad D.L ℝ x *ᵥ countable_algebraicClosure_rat u = 0 :=
    fun x a m => killing_nondegenerate_on_real_span t.1 _ (q.ge m).1 fun r d => by rw [killing_ad_mulVec_left, killing_orthogonal_extends_to_real_span hbSpec _ (a r d), neg_zero]
  have h := n y (ad_mulVec_mem_of_generators t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [hkAddTwo u (mem_centralizer_iff2.2 fun x a => (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : RationalSubspace D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (base_scale_input u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', ad_zero]; simp)) (fun x ⟨a, v, e⟩ =>
        mem_realSpan_comap_iff.2 (by
          rw [← ad_rat_cast_real, ad_mul_vec_antisymm, n x (realSpan_isSub t.1.2.1 x a) ⟨realSpan_isSub o.2.1 x (realSpan_le_realSpan_iff.2 l a) _ (cast_mem_realSpan c), ad D.L ℝ v *ᵥ countable_algebraicClosure_rat u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, base_scale_input, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (adjointPairs.le ⟨b, hbCond, rfl⟩)) c
theorem exists_common_witness_of_finite {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : logT p 3) (h : ∀ M, logT p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, logT p M → ∃ M', logT p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : logT p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem equalizer_le {j M M' : ℕ} {k : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (h : M ∣ M') : diagonalEqualizer D j M' k ⊆ diagonalEqualizer D j M k := fun _ a =>
  ⟨a.1, congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 a.2 q).mono (norm_natCast_le_of_dvd q h)⟩
theorem energy_valuation_consequence (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) : PadicApproximationOfOrbits := by
  intro D p _ U t y j z k hk h3 G h
  have o := compatible_of_admissible G.1
  have hCoreP : logT p 3 := ⟨three_pos, dvd_rfl, finiteness_branch_of_auxiliary_results h3⟩
  obtain ⟨T, hT⟩ := (finite_coset_representatives D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := exists_common_witness_of_finite ((T.finite_toSet.sep fun β => translateWitt β z ∈ D.X).biUnion fun β b => ((fieldInput2 D U y o).1 {translateWitt β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.subspaceSlice U y, ∃ β ∈ diagonalEqualizer D j M k,
      z = translateWitt β x ∧ ∃ δ ∈ D.level2 3, β * (castMap2 δ * a.1) = 1 ∧ act2 δ⁻¹ '' D.subspaceSlice U y = a.2) hCoreP fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (admissible_inv b.1)
    have u : act2 δ⁻¹ x = translateWitt β' (translateWitt β x) := by
      rw [← EntrywiseAnalyticAt.P.arithmeticAction_one_apply (translateWitt β' _), ← inv_mul_cancel δ, EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ← mulVec_castInt_eq δ, ← rational_action_mul, ← e, ← rational_action_mul, admissible_inv_mul b.1, rational_action_one]
    have i := (mem_principalCongruence_iff.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ admissible_mul_inv b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 hCoreP
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.level2 3, act2 w '' D.subspaceSlice U y = D.subspaceSlice U y ∧ ∃ β ∈ diagonalEqualizer D j M k, β * castMap2 w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, hCoreP.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, equalizer_le ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, mul_inv_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply, Set.image_id'] using
          congrArg (act2 δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (castMap2 _), ← castGL_mul, inv_mul_cancel_right, u']
  choose! w hWidthBound periodVector3 β₁ cube_apply_eq_zero hScaleLe4 using this
  refine ⟨x, a, w, β₀, equalizer_le m0 b, e, fun M m c => congruentMod_iff_entry_bounds.2 fun q => ?_, fun M m => ?_⟩
  · have := ((entry_bound_sub_self (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 (cube_apply_eq_zero M m c).2 q).symm (norm_nonneg _) (K.entry_bound_one_of_mem_levelSet (levelSet_inv_mem h3 hk))
      (densityProperty_complexify_of_height fact_prime (cube_apply_eq_zero M m c).1)).mul (entry_bound_one_castInt (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, gen_inv_mul h3 hk.1, sub_mul, one_mul, mul_assoc, ← adelic_map_mul, hScaleLe4 M m c] at this
  obtain ⟨s1, s2⟩ := diagonal_equalizer_stable energyBounds minLie c2 o (hWidthBound M m.1 m.2.2) (periodVector3 M m.1 m.2.2)
  exact ⟨⟨hWidthBound M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (matrixCentralizer t) (mem_centralizer_iff2.2 fun a b => by rw [ad_mul_vec_antisymm, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, cube_apply_eq_zero M m.1 m.2.2, by
      rw [← mulVec_castInt_eq, ← rational_action_mul, hScaleLe4 M m.1 m.2.2, e]⟩

end PureShimura2.TangentSymplecticCorrespondence.Q
