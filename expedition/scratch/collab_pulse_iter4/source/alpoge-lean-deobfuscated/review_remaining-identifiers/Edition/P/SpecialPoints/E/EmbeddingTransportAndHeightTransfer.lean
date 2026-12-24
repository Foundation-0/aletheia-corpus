/- Reading edition
Transports weight structures along Lie algebra embeddings and transfers height bounds
through injective maps, showing integers of bounded height are small and vectors with
bounded adjoint are bounded.
-/

import P.SpecialPoints.G.GrowthBoundInputConsequences
import P.PureShimura.G.GaloisConjugateFrameTransport

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas
open PureShimura2 PureShimura2.L Matrix Finset PureShimuraBounds2.AlgebraicHeight
open PureShimura2.Top.U hiding Condition
open PureShimura2.W (reindexRat)
section
open Complex PureShimura2.Lie
theorem transport_along_embedding : TransportAlongEmbedding := by
  rintro n m L L' α J J' E r A U P h hSpec ne _ rfl
  have b : ∀ x y, monoElt L' ℂ (hqMem3 ℂ α *ᵥ x) (hqMem3 ℂ α *ᵥ y) = hqMem3 ℂ α *ᵥ monoElt L ℂ x y := fun x y => ((IsAdjointIntertwiner.splitting_map ℂ h).monoElt x y).symm
  have j : ∀ y, monoElt L' ℂ (permutationTags J') (hqMem3 ℂ α *ᵥ y) = hqMem3 ℂ α *ᵥ monoElt L ℂ (permutationTags J) y := fun y => by
    have q : hqMem3 ℂ α = (realMatrix α).map ofRealHom := Matrix.ext fun _ _ => by simp [hqMem3, realMatrix]
    have := congrArg (fun M => M.map ofRealHom) hSpec
    simp only [Matrix.map_mul, ← q] at this
    rw [monoElt, monoElt, mulVec_mulVec, mulVec_mulVec, ad_complexify, ad_complexify]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : Vec2 n ℂ, (∀ k, v k ∈ E) → ∀ k, (hqMem3 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (hqMem3 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => hqMem3 ℂ α *ᵥ P.e i, fun i => hqMem3 ℂ α *ᵥ P.f i, P.c, P.μ, P.isActiveSlot, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [intStep, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [signMatrix, j, P.third_joint_of_generation_and_bounds, mulVec_smul]
  · rw [b, b, signMatrix, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (span_image_map (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (signMatrix σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (signMatrix σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [signMatrix, b]
    exact P.defectIdeal _ (c W a) u σ k l
  · simp only [signMatrix, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem growthRate {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem segre_closed_of_polynomial_maps (D : Datum2) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : LieLattice2 m) (p : _), Datum2.EquivariantBasisChanges ⟨m, L, realMatrix β' *ᵥ D.y₀, p⟩ D β ∧ D.EquivariantBasisChanges ⟨m, L, _, p⟩ β' ∧ reindexRat β (realMatrix β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.Condition L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : Vec2 m ℚ →ₗ[ℚ] SquareMatrix m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, ad_add, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : Vec2 m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : LieLattice2 m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, ad_mul_vec_antisymm, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, ad_bracket_eq_commutator, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.Condition D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.Condition L D.L β' β := ⟨a, fun x => by rw [s, u], s1.ad_intertwine⟩
  have e : realMatrix β *ᵥ realMatrix β' *ᵥ D.y₀ = D.y₀ := (s2.splitting_map ℝ).stack _
  have d := (growthRate b).2.antisymm (growthRate a).2
  have q := (s1.splitting_map ℝ).point2 D.mem
  exact ⟨L, q, ⟨(growthRate b).1, d, Top.U.Condition.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(growthRate a).1, d.symm, Top.U.Condition.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem queryKey {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : flagWeightsSatisfy R x) : |z| ≤ R := abs_int_le_height (bound_of_injective_map (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem card_fin_le_of_le (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) (c : n ≤ R)
include l b c
theorem co {J : Vec2 n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, IsIrreducibleClosed R (J (Pi.single a 1))) {x} (s : IsIrreducibleClosed R (J x)) : IsIrreducibleClosed (F R) x := by
  have e : ∀ x : Vec2 n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (card_fin_le_of_le c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem bounded_of_injective_mulVec {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : Condition R M) {x} (s : IsIrreducibleClosed R (M *ᵥ x)) : IsIrreducibleClosed (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (card_fin_le_of_le c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem coords_bounded_of_ad_bounded {L : LieLattice2 n} (s : BoxRow R L) {J} (p : J ∈ periodPoints2 L) {w} (h : Condition R (ad L ℂ w)) : IsIrreducibleClosed (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact bounded_of_injective_mulVec l s.1 s.2.1 (fun x y q => ad_injective p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => of_int_cast_abs_le (s.2.2 _ _ _) (b2 s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : DominatesIterates F G) (bs : RepresentationIdentities F) : BoundedSeminormKernelGenerators G := by
  intro D R k N j v b hk hN hInj monoElt sp hCond Λ
  have g := h.1
  let J : Vec2 D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have hJInj : Function.Injective J := fun x y e => hInj (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, hBSpec⟩ := bs (F R) _ (J '' Set.range v) (exists_model_with_given_periods g b) ((Fintype.card_prod _ _).trans_le ((val_prod_le_add (card_fin_le_of_le hk) (card_fin_le_of_le hk)).trans
    (tensor_pow_iterate_le_growth g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact alg_bound_mono (hCond a _ _) (self_le_ground g R))
  have hSpanImageEqMap : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 hLeMul3 using fun i => hSpanImageEqMap.le (B i).2
  have hExistsIntCoords : ∀ x ∈ Λ, ∃ z : Vec2 m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, hSpanImageEqMap.ge ⟨x, p, rfl⟩⟩, hJInj (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, hSpanImageEqMap.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (hLeMul3 i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext hLeMul3 : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (hExistsIntCoords x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, Condition (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, Condition (F (F (F^[t] R))) (j x) → IsIrreducibleClosed (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', IsIrreducibleClosed (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := large_growth_iterate g b t
    have w := (self_le_ground g (F^[t] R)).trans (self_le_ground g _)
    have kt := card_fin_le_of_le (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (exists_model_with_given_periods g (exists_model_with_given_periods g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (hJInj.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => alg_bound_mono (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [monoElt]; exact height_bound_sub g (exists_model_with_given_periods g c) (matrix_height_bound_mul g c kt (s i) (s i') p p') (matrix_height_bound_mul g c kt (s i') (s i) p p')
  have s0 : ∀ i, Condition (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (flagWeightsSatisfy _) (congrFun (hLeMul3 i) (p, q))).mpr (hBSpec i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, b2 (large_growth_iterate g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := hExistsIntCoords _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (factorial_le_tensorPow _).trans (tensor_pow_iterate_le_growth (F := F) g (large_growth_iterate g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.everyAtom.algebraic_height_properties _ _ (height_bound_map (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have hdCastNeZero : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hdCastNeZero, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hdCastNeZero, a']
  have s1 : ∀ i, Condition (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact height_bound_mul (F := F) g (large_growth_iterate g b 6) (of_int_cast_abs_le ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (b2 (large_growth_iterate g b 6))) (alg_bound_mono (s0 i p q) (up g R 2 6))
  obtain ⟨hKeyLeft, hKeyRight⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, hpProp, hpSpec, y, -, hc⟩ := segre_closed_of_polynomial_maps D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, ad_smul, mulVec_smul, inv_smul_smul₀ hdCastNeZero, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hdCastNeZero,
      mul_inv_cancel_left₀ hdCastNeZero] using d2 i k i'
  refine ⟨_, _, _, hpProp, hpSpec, a1, y, BoxRow.mono (h.iterate_le_dominating_scale R 10) ⟨large_growth_iterate g b _, hm.trans (up g R 2 10), fun i k i' => queryKey (hc i k i') (hKeyRight i i' k)⟩,
    fun x q => (hKeyLeft x (q.mono (up g R 0 9))).mono (h.iterate_le_dominating_scale R 10), fun i => (s1 i).mono (h.iterate_le_dominating_scale R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨hExistsIntCoords x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas
