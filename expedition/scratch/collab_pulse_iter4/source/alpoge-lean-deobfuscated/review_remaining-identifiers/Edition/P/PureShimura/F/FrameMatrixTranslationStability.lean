/- Reading edition
Defines evaluation of packaged environment properties and shows frame matrices give group
elements, persist under translation, and produce related frames, assembling local
membership and frame stability results.
-/

import P.PureShimura.F.FrameMatricesAndTwistedRelations
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
import P.PureShimura.E.EnvironmentLevelLiftingAndAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' M d : ℕ} {a : GaussianRayAgreement e.w 𝒞 e.s L}
  {a' : GaussianRayAgreement e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : SquareMatrix D.n ℚ} {P P' Q : CoordinateFamily e} {b h h' : SquareMatrix e.s.N e.K}
  {G G₀ k : SquareMatrix e.s.N e.W} {x : a.R →+* e.W}
theorem local_membership_of_bounded_fibers (w : boundedFiberWitnesses) (n : ResidueTrivialInGroup) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) CongruentToOneInGroup := PureShimura2.LatticeModel.X.LevelledUniform.up ( (lift_from_index_family n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (withinBounds_of_map w l j fun _ => trivial))
def holdsAt {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {X : Prop} {S : EnvironmentProperty} (_ : X = LevelledUniform (degree18 := degreeBound24) (Sₜ := kernelBounds) S) (e : Environment D 𝒞 p) : Prop := S e
namespace KeyAssumptions
variable (κ : KeyAssumptions e)
include κ
variable (red : holdsAt (rfl : IsogenyRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (formRelation_main_properties : holdsAt (rfl : FormalNeighborRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e)
include formRelation_main_properties
theorem frame_base_mem_group (f : Frame2 P h b) : b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (formRelation_main_properties.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (mem_G_top_of_integral u) (FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T _ trivial trivial)))) (κ.inv_mem4 (frobenius_map_mem_group m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.inv_mem4 (frobenius_map_mem_group m.1)).1, mul_one, ← mul_assoc, (κ.inv_mem4 m.1).1, one_mul] at this
include red
theorem frame_translate (f : Frame2 P h b) {θ} (m : θ ∈ e.hImageMem4) : Frame2 (P.rightMulA θ) h b := by
  obtain ⟨k, mk, hkSpec, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (formRelation_main_properties.2 P _ b w).2.2.1 θ m
  obtain ⟨hLevel20, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.inv_mem4 hLevel20).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (C_mul6 _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', isWeightTriangular_mul hkSpec fun i j l => Subtype.ext
    (weightLowerTriangular_of_mul_right f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ Witness.isWeightTriangular_one) i j l), mul_assoc h k k' ▸ w'⟩
omit formRelation_main_properties
theorem exists_related_frame (congruent_to_one_in_group : CongruentToOneInGroup e) (m : CombinedMaskIndex P h b) (s : e.sameIntegralCoset h h') (w : e.LocalCompatibility2 ⊤ b h' G) : ∃ Q, FormAlgebra P Q ∧ Frame2 Q h' b := by
  obtain ⟨hLevel20, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, hkEq⟩ := κ.gamma3 mk
  have cm := commutesWithCalc_symm_inv (κ.intertwining_of_twisted_relations hLevel20 z w.2.2) (bounded_det2 hkEq)
  obtain ⟨g, hgMem, rfl⟩ := w.2.1
  obtain ⟨g₁, hg1, s⟩ := κ.lifted_frame_weight_condition t.1 κ.hasFrobenius κ.lift13 ⟨φ, l, fb⟩
  have hgZero2 := κ.k.hgZero2 _ _ _ (Witness.selectedChart_withinBounds e t.1 l) _ _ _ x (κ.posDef_succ_smul_sub_of_form_le κ.hasFrobenius)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := hgZero2.2 _ (nonsing_inv hkEq) fun i j q => TriBits.reduce2 κ.lift13 (fun a h => Ideal.mem_span_singleton.1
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
  · rw [← inv_map (bounded_det2 hkEq), ← Matrix.map_mul]; exact isWeightTriangular_map f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.inv_mem4 (mem_G_top_of_integral mk)).1, one_mul]
    exact ⟨mul_mem hLevel20 (mem_G_top_of_integral hYInvMapMem), c, x', t', φ', G', l', hLiftSpec, twisted_relation_mul z
      (commutesWithCalc_symm_inv (κ.lifted_frames_intertwined t.1 κ.hasFrobenius κ.lift13 ⟨φ, l, fb⟩ ⟨φ', l', hLiftSpec⟩ (transport_of_local ty)) (bounded_det2 hYMem))⟩
end KeyAssumptions
theorem frame_stability_of_structure (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) (congruent_to_one_in_group : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) CongruentToOneInGroup) (red : IsogenyRelationAxioms) (formRelation_main_properties : FormalNeighborRelationAxioms) : FrameStability2 := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( (k.conj2 (congruent_to_one_in_group.conj2 (LevelledUniform.conj2 red formRelation_main_properties))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.exists_twisted_relation f, fun _ t => of_eq6 t f, fun _ => κ.frame_translate r s f,
    fun N _ _ w => canRoute_lift (κ.frame_base_mem_group s f) w N⟩, fun _ _ => κ.exists_related_frame r n⟩)
end PureShimura2.LatticeModel.X
