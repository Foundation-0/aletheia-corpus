/- Reading edition
Shows how theta data and Frobenius-twisted matrix relations transfer along over maps, and
that frame matrices yield group membership, integral points and gauges, under assumed
uniform lifting hypotheses.
-/

import P.PureShimura.F.FrobeniusLiftingTransportFacts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' M d : ℕ} {a : GaussianRayAgreement e.w 𝒞 e.s L}
  {a' : GaussianRayAgreement e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : SquareMatrix D.n ℚ} {P P' Q : CoordinateFamily e} {b h h' : SquareMatrix e.s.N e.K}
  {G G₀ k : SquareMatrix e.s.N e.W} {x : a.R →+* e.W}
theorem thetaData_over_transport (h3 : 3 < p) (l : 3 ∣ L) (u : IsBoundedIsogeny D D d α) (o : Over a a' η g α) (w : IsFrameFactorization a P x h k) (y : P'.y = translateWitt α P.y)
    (z : P'.E * ratMatrixToComplex α = P.E) : IsFrameFactorization a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := on_over_transport h3 l o w
  refine ⟨E', y ▸ w', mul_right_cancel_of_hom u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, map_inv_mul_eq_one, mul_one])).trans
    (C_mul6 e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem thetaData_over_pullback (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.On2 (e.ι.comp x) P.y E)
    (w : IsFrameFactorization a' P (x.comp η) h k) : IsFrameFactorization a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, frame_unique_of_three_dvd h3 l' (on_over_trivial h3 l o v) w, Matrix.map_mul, ← mul_assoc, C_mul6 _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem twisted_relation_mul (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : Intertwining2 e.frobeniusOnValuationRing G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, map_frobenius_subtype]
  simp only [mul_assoc]
theorem eq_zero_of_zsmul_eq_zero {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem frobenius_map_mem_group (u : h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) : h.map e.σ ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := G_map e.σ.toRingHom eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) u
theorem mem_G_top_of_integral (u : h ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring) : h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := G_map (.id _) eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) u
theorem canRoute_lift (u : b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (w : e.LocalCompatibility2 ⊤ b h G) (N : ℕ) : e.LocalCompatibility2 ⊤ b (e.iteratedTwist b N h) (G.map (e.frobeniusOnValuationRing ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (frobenius_map_mem_group i.1), gateInput_map2 w.2.1 _, ?_⟩
    rw [← map_pow_map_eq_map_pow_succ, map_frobenius_subtype, mul_assoc, ← Matrix.map_mul, Loc.iteratedTwist, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem of_eq6 (t : Eq P Q) (f : Frame2 P h b) : Frame2 Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, of_eq5 t w⟩
theorem exists_equiv_level_three (f : Frame2 P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ levelCongruenceSet D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem bounds_of_frameMatrix (f : Frame2 P h b) : P.withinBounds := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def CongruentToOneInGroup (e : Environment D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : SquareMatrix e.s.N A),
  isLatticeAutomorphism e.H ⊤ g → FiniteGrowthAlgebra.EntrywiseCongrMod (maximalIdeal A) g 1 → g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤
theorem uniform_congruentToOne (w : boundedFiberWitnesses) (n : CongruentToOneInGroup2) : consistentBlockSum CongruentToOneInGroup := (uniform_of_everyAtom n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (withinBounds_of_map w l j fun _ => trivial)
def specializeUniform {X : Prop} {S : EnvironmentProperty} (_ : X = consistentBlockSum S) (e : Environment D 𝒞 p) : Prop := S e
namespace KeyAssumptions
variable (κ : KeyAssumptions e)
include κ
theorem intertwining_of_twisted_relations (u : h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : Intertwining2 e.frobeniusOnValuationRing G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 fact_prime.ne_zero), (κ.inv_mem4 u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, map_frobenius_subtype] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem exists_integral_point_and_gauge (f : Frame2 P h b) (w : e.LocalCompatibility2 ⊤ b h G₀) (u : P.a ∈ levelCongruenceSet D p 3) (c : M.Coprime p) {a : GaussianRayAgreement e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.On2 x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ IsFrameFactorization a P x₀ h k ∧ isFrobeniusGauge a e.frobeniusOnValuationRing G₀ x₀ k := by
  obtain ⟨k, mk, hMk2, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, hKMem5⟩ := κ.gamma3 mk
  have W₀ : IsFrameFactorization c₃ P x₃ h k := frame_of_height_bound κ.monic_relation_bound t u
  have F₀ : isFrobeniusGauge c₃ e.frobeniusOnValuationRing G₀ x₃ k := ⟨φ, l, hKMem5, fun i j s => Subtype.ext (hMk2 i j s), G, fb, κ.intertwining_of_twisted_relations w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have hThreeDvdMul := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, hE0, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := exists_lift_over (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (admissible_one2 (pos_of_coprime c)) (family_mem o)
    ((rational_action_one P.y).symm ▸ hE0)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.approxData.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.exists_factor_of_comp h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.exists_factor_of_comp h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => injective11 _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, thetaData_over_transport κ.monic_relation_bound hThreeDvdMul absoluteHeight_self v (thetaData_over_pullback κ.monic_relation_bound hThreeDvdMul hThreeDvdMul v₂ o₂ (thetaData_over_pullback κ.monic_relation_bound hThreeDvdMul dvd_rfl v₁ o₁ W₀)) (rational_action_one _).symm
    (by rw [rat_cast_single_one, Matrix.mul_one]), κ.frobeniusGauge_pullback h₂ κ.hasFrobenius κ.lift13 ha c1 absoluteHeight_self v ((κ.frobeniusGauge_pullback_iff h₂ κ.hasFrobenius κ.lift13 h₁ c1 absoluteHeight_self v₂).2
      ((κ.frobeniusGauge_pullback_iff h₁ κ.hasFrobenius κ.lift13 t.1 c1 absoluteHeight_self v₁).2 F₀))⟩
theorem exists_twisted_relation (f : Frame2 P h b) : ∃ G, e.LocalCompatibility2 ⊤ b h G := by
  obtain ⟨k, mk, hMk2, hLevel20, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, hKMem5⟩ := κ.gamma3 mk
  obtain ⟨g, hGMem15, s⟩ := κ.lifted_frame_weight_condition t.1 κ.hasFrobenius κ.lift13 ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [inv_map (bounded_det2 hKMem5), mul_assoc, (κ.inv_mem4 (mem_G_top_of_integral mk)).1, mul_one]
  have q := (κ.hRelation3 κ.hasFrobenius).mul_index_eq_index_mul_shift (p := p) (isWeightTriangular_map (g := k) (fun i j s => Subtype.ext (hMk2 i j s)) e.frobeniusOnValuationRing)
  refine ⟨k.map e.frobeniusOnValuationRing * G * k⁻¹, i ▸ mul_mem hLevel20 (inv_map (bounded_det2 hKMem5) e.W.subtype ▸ mem_G_top_of_integral mk'),
    ⟨_, bounded_mul4 (bounded_mul4 ((κ.hRelation3 κ.hasFrobenius).automorphism_of_shift_conj κ.hasFrobenius.1 (map_ringHom2 hKMem5 _) q) hGMem15) (nonsing_inv hKMem5), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ twisted_relation_mul z (commutesWithCalc_symm_inv (nonsing_inv_mul_cancel_right _ _ (bounded_det2 hKMem5)) (bounded_det2 hKMem5))⟩
variable (red : specializeUniform (rfl : AdaptedPolynomialBasis = consistentBlockSum _) e) (formRelation_main_properties : specializeUniform (rfl : tubeRelationProperties = consistentBlockSum _) e)
include formRelation_main_properties
theorem mem_group_of_frameMatrix (f : Frame2 P h b) : b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (formRelation_main_properties.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (mem_G_top_of_integral u) (FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T _ trivial trivial)))) (κ.inv_mem4 (frobenius_map_mem_group m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.inv_mem4 (frobenius_map_mem_group m.1)).1, mul_one, ← mul_assoc, (κ.inv_mem4 m.1).1, one_mul] at this
include red
theorem frameMatrix_scale (f : Frame2 P h b) {θ} (m : θ ∈ e.hImageMem4) : Frame2 (P.rightMulA θ) h b := by
  obtain ⟨k, mk, hMk2, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (formRelation_main_properties.2 P _ b w).2.2.1 θ m
  obtain ⟨hLevel20, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.inv_mem4 hLevel20).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (C_mul6 _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', isWeightTriangular_mul hMk2 fun i j l => Subtype.ext
    (weightLowerTriangular_of_mul_right f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ Witness.isWeightTriangular_one) i j l), mul_assoc h k k' ▸ w'⟩
omit formRelation_main_properties
theorem exists_frame_of_route (congruent_to_one_in_group : CongruentToOneInGroup e) (m : CombinedMaskIndex P h b) (s : e.sameIntegralCoset h h') (w : e.LocalCompatibility2 ⊤ b h' G) : ∃ Q, FormAlgebra P Q ∧ Frame2 Q h' b := by
  obtain ⟨hLevel20, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, hKMem5⟩ := κ.gamma3 mk
  have cm := commutesWithCalc_symm_inv (κ.intertwining_of_twisted_relations hLevel20 z w.2.2) (bounded_det2 hKMem5)
  obtain ⟨g, hGMem15, rfl⟩ := w.2.1
  obtain ⟨g₁, hg1, s⟩ := κ.lifted_frame_weight_condition t.1 κ.hasFrobenius κ.lift13 ⟨φ, l, fb⟩
  have hgZero2 := κ.k.hgZero2 _ _ _ (Witness.selectedChart_withinBounds e t.1 l) _ _ _ x (κ.posDef_succ_smul_sub_of_form_le κ.hasFrobenius)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := hgZero2.2 _ (nonsing_inv hKMem5) fun i j q => TriBits.reduce2 κ.lift13 (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximalIdeal_eq_span_p2 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.frobeniusOnValuationRing * hCofWeight p e.H e.μ e.W = hCofWeight p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det2 hg1)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (abs_weight_dot_le_one e.toTaggedSlotIndex j); omega⟩
      rw [hCofWeight, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.hasFrobenius.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := hgZero2.1 Z lo
  obtain ⟨hYMem, hYSpec⟩ := κ.transport_weight_and_congr t.1 (κ.posDef_succ_smul_sub_of_form_le κ.hasFrobenius) m (transport_of_local ty)
  have ae := (κ.hRelation3 κ.hasFrobenius).exp_isLatticeAutomorphism (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := isWeightTriangular_mul f (inv10 f' (bounded_det2 (bounded_mul4 hYMem ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 ae)] at f
  have hYInvMapMem : Y⁻¹.map e.W.subtype ∈ _ := inv_map (bounded_det2 hYMem) e.W.subtype ▸ (κ.gamma3 (G_map e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.hRelation3 κ.hasFrobenius).six_isUnit)) (fun w _ => w.2) (congruent_to_one_in_group _ (.id _) Y hYMem (κ.maximalIdeal_eq_span_p2 ▸ hYSpec)))).1
  obtain ⟨Q, hQ, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (hMax2 _ _).1 (comp6 m _ κ.composeLeft.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', hLiftSpec⟩ := κ.exists_lifted_frame t.1 κ.hasFrobenius κ.lift13 x'
  refine ⟨Q, ⟨hQ, c, _, _, _, φ, p, _, ?_, t', ?_, map24 ty e.ι (span_natCast_le_comap2 _)⟩, _, mul_mem mk' hYInvMapMem, ?_, ?_⟩
  · rwa [← C_map_subtype, ← C_mul6, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (bounded_det2 hYMem), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.monic_relation_bound
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast fact_prime.one_lt)) (by omega)
  · rw [← inv_map (bounded_det2 hKMem5), ← Matrix.map_mul]; exact isWeightTriangular_map f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.inv_mem4 (mem_G_top_of_integral mk)).1, one_mul]
    exact ⟨mul_mem hLevel20 (mem_G_top_of_integral hYInvMapMem), c, x', t', φ', G', l', hLiftSpec, twisted_relation_mul z
      (commutesWithCalc_symm_inv (κ.lifted_frames_intertwined t.1 κ.hasFrobenius κ.lift13 ⟨φ, l, fb⟩ ⟨φ', l', hLiftSpec⟩ (transport_of_local ty)) (bounded_det2 hYMem))⟩
end KeyAssumptions
theorem right_independent_of_basis_change (k : consistentBlockSum KeyAssumptions) : RepresentationIdentities := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.exists_factor_of_comp ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.exists_integral_point_and_gauge f w u c ha⟩
theorem reduction_step3 (k : consistentBlockSum KeyAssumptions) (congruent_to_one_in_group : consistentBlockSum CongruentToOneInGroup) (red : AdaptedPolynomialBasis) (formRelation_main_properties : tubeRelationProperties) : Level3FrobFrameTransfer := (k.conj2 (congruent_to_one_in_group.conj2 (consistentBlockSum.conj2 red formRelation_main_properties))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.exists_twisted_relation f, fun _ t => of_eq6 t f, fun _ => κ.frameMatrix_scale r s f,
    fun N _ _ w => canRoute_lift (κ.mem_group_of_frameMatrix s f) w N⟩, fun _ _ => κ.exists_frame_of_route r n⟩

end PureShimura2.LatticeModel.X
