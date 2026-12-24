/- Reading edition
Establishes compatibility of arithmetic actions with real spans and Lie domains, proves
nondegeneracy of the restricted Killing form, and derives the level-three special set
characterization.
-/

import P.PureShimura.M.ModularFormCountingAndCharts
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
namespace PrimeFiltrationFamily
open PureShimura2.L
variable {n : ℕ} {D : Datum2} {U U' : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {γ : IntGL D.n}

theorem arithmeticAction_mul_apply (γ δ : IntGL n) (v : Vec2 n ℝ) : act2 (γ * δ) v = act2 γ (act2 δ v) := by
  change hgZero2 ℝ (γ * δ) *ᵥ v = hgZero2 ℝ γ *ᵥ hgZero2 ℝ δ *ᵥ v
  rw [cast_integral_matrix_mul, mulVec_mulVec]
theorem arithmeticAction_one_apply (v : Vec2 n ℝ) : act2 1 v = v := by
  change hgZero2 ℝ 1 *ᵥ v = v
  rw [cast_integral_matrix_one, one_mulVec]
theorem realMatrix_evalPolynomial_eq_cast (γ : IntGL n) : (realMatrix (castMap2 γ)).mulVec = act2 γ := by
  have : realMatrix (castMap2 γ) = hgZero2 ℝ γ := by ext i j; simp [realMatrix, castMap2]
  rw [this]; rfl
theorem subset_arithmetic_saturation (Γ : Subgroup (IntGL n)) (S : Set (Vec2 n ℝ)) : S ⊆ orbitSet Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (arithmeticAction_one_apply v).symm⟩
theorem arithmetic_action_mem_domain (h : IsAut2 D.L D.y₀ γ) (hx : x ∈ D.X) : act2 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem mem_period_points_of_mem_domain (hx : x ∈ D.X) : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx
theorem rat_cast_mulVec_real {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : Vec2 n ℚ) : countable_algebraicClosure_rat (A *ᵥ a) = realMatrix A *ᵥ countable_algebraicClosure_rat a := by
  funext i; simp [countable_algebraicClosure_rat, realMatrix, mulVec, dotProduct]
theorem int_cast_mulVec_rat {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Vec2 n ℤ) : matrixCentralizer (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ matrixCentralizer a := by
  funext i; simp [matrixCentralizer, mulVec, dotProduct]
theorem ad_rat_cast_real (a : Vec2 D.n ℚ) : ad D.L ℝ (countable_algebraicClosure_rat a) = realMatrix (ad D.L ℚ a) := by
  ext p q; simp [ad, countable_algebraicClosure_rat, realMatrix, Matrix.sum_apply]
theorem killing_pairing_rat_cast_real (a b : Vec2 D.n ℚ) : countable_algebraicClosure_rat a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat b = ((a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct]
theorem mem_real_span_iff_rho_add_central {V : RationalSubspace n} {a : Vec2 n ℚ} (h : a ∈ V) : countable_algebraicClosure_rat a ∈ project2 V := Submodule.subset_span ⟨a, h, rfl⟩
theorem lie_image_span_mono {V V' : RationalSubspace n} (h : V ≤ V') : project2 V ≤ project2 V' := Submodule.span_mono (Set.image_mono h)
theorem map_real_span_mem {V : RationalSubspace n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : Vec2 n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (countable_algebraicClosure_rat a) ∈ W) {v : Vec2 n ℝ} (hWitness : v ∈ project2 V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) hWitness
theorem ad_mulVec_mem_real_span (h : D.TorsionMatrixCompatibility U y) {v : Vec2 D.n ℝ} (hWitness : v ∈ project2 U) : ad D.L ℝ y *ᵥ v ∈ project2 U :=
  map_real_span_mem (ad D.L ℝ y).mulVecLin _ h.2.2 hWitness
theorem involution_mulVec_mem_real_span (h : D.TorsionMatrixCompatibility U y) {v : Vec2 D.n ℝ} (hWitness : v ∈ project2 U) : twistMatrix D.L y *ᵥ v ∈ project2 U := by
  rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem hWitness (Submodule.smul_mem _ _ (ad_mulVec_mem_real_span h (ad_mulVec_mem_real_span h hWitness)))
theorem compatible_of_admissible (h : D.IsAdmissibleExtension U y) : D.TorsionMatrixCompatibility U y := ⟨h.1, h.2.1, fun a ha => by
  rw [ad_mul_vec_antisymm]
  exact neg_mem (map_real_span_mem (ad D.L ℝ (countable_algebraicClosure_rat a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, ad_rat_cast_real, ← rat_cast_mulVec_real]; exact mem_real_span_iff_rho_add_central (h.2.1 a ha b hb)) h.2.2)⟩
theorem bot_compatible (h : y ∈ D.X) : D.TorsionMatrixCompatibility ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 by funext i; simp [countable_algebraicClosure_rat], mulVec_zero]; exact zero_mem _⟩
theorem mem_own_lie_domain (h : y ∈ D.X) : y ∈ D.subspaceSlice U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem lie_domain_eq_of_admissible (h : x - y ∈ project2 U) : D.subspaceSlice U x = D.subspaceSlice U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem isClosed_lie_domain (h : IsClosed D.X) : IsClosed (D.subspaceSlice U y) :=
  h.inter ((project2 U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem twisted_killing_pairing_eq (u v : Vec2 D.n ℝ) : u ⬝ᵥ D.twistedKillingForm y *ᵥ v = -(u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L y *ᵥ v) := by
  rw [Datum2.twistedKillingForm, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem twisted_killing_posDef (h : y ∈ D.X) : (D.twistedKillingForm y).PosDef := (mem_period_points_of_mem_domain h).2
theorem trace_form_nondegenerate (h : D.TorsionMatrixCompatibility U y) {w : Vec2 D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (twisted_killing_posDef h.1).dotProduct_mulVec_pos (x := countable_algebraicClosure_rat w) fun e => ne (funext fun i => by simpa [countable_algebraicClosure_rat] using congrFun e i)
  have z := map_real_span_mem (Matrix.toLinearMap₂' ℝ (killingMatrix2 D.L ℝ) (countable_algebraicClosure_rat w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', killing_pairing_rat_cast_real, o a ha]; simp) (involution_mulVec_mem_real_span h (mem_real_span_iff_rho_add_central hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, twisted_killing_pairing_eq, z, neg_zero] at p
  exact p.false
theorem projection_level_map_aut (h : IsAut2 D.L D.y₀ γ) {N : ℕ} (d : D.PrimePowerOrbitLocalSpec U N) : D.PrimePowerOrbitLocalSpec (U.map (castMap2 γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (int_cast_mulVec_rat _ _).symm⟩, ?_⟩
  rintro _ ⟨v, hWitness, rfl⟩
  have e : (N : ℚ) • matrixCentralizer a - matrixCentralizer (γ.1 *ᵥ b) = hgZero2 ℚ γ *ᵥ ((N : ℚ) • matrixCentralizer (γ⁻¹.1 *ᵥ a) - matrixCentralizer b) := by
    rw [mulVec_sub, mulVec_smul, int_cast_mulVec_rat, int_cast_mulVec_rat, mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
  rw [e, ← o v hWitness, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ hgZero2 ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, cast_matrix_preserves_killing h]
theorem translateWitt (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (h : IsAut2 D.L D.y₀ γ) (o : D.TorsionMatrixCompatibility U y) :
    D.TorsionMatrixCompatibility (U.map (castMap2 γ).mulVecLin) (act2 γ y) ∧ act2 γ '' D.subspaceSlice U y = D.subspaceSlice (U.map (castMap2 γ).mulVecLin) (act2 γ y) ∧
      D.hFinMod (U.map (castMap2 γ).mulVecLin) (act2 γ y) = D.hFinMod U y := by
  obtain ⟨a, b, c, -⟩ := map_arithmeticAction2 D D _ U y ((lv D 1).2 γ h) o
  rw [realMatrix_evalPolynomial_eq_cast] at a b c
  exact ⟨a, b, c⟩
theorem arithmetic_action_mem_mapped_span {v : Vec2 D.n ℝ} (hWitness : v ∈ project2 U) : act2 γ v ∈ project2 (U.map (castMap2 γ).mulVecLin) := by
  rw [← realMatrix_evalPolynomial_eq_cast]
  exact map_real_span_mem (realMatrix (castMap2 γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← rat_cast_mulVec_real]; exact mem_real_span_iff_rho_add_central ⟨a, ha, rfl⟩) hWitness

theorem special_set_spec_of_lie_geometry (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (alg : ThetaAlgebraicityFromTorsion) : F.LevelThreeSpecialSetDescription := by
  rintro D _ κ _ θ 𝒯 m0 hBound b rfl
  have hDomainEq : ∀ U y, D.IsAdmissibleExtension U y → domain2 D.L D.y₀ U = D.subspaceSlice U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.SpecialSet2 S ↔ ∃ U y, D.IsAdmissibleExtension U y ∧ S = orbitSet (D.level2 3) (D.subspaceSlice U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← hDomainEq U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [hDomainEq U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (overflow_le_bucket_capacity D ⊥ p (bot_compatible hp)).2.2.2.2.1
  have le : ∀ U, D.IsAdmissibleExtension U p → D.subspaceSlice (D.partner p) p ⊆ D.subspaceSlice U p := fun U a v h => ⟨h.1, lie_image_span_mono (V := D.partner p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.IsAdmissibleExtension U y → p ∈ orbitSet (D.level2 3) (D.subspaceSlice U y) → ∃ γ ∈ D.level2 3, D.IsAdmissibleExtension (U.map (castMap2 γ).mulVecLin) p ∧
      act2 γ '' D.subspaceSlice U y = D.subspaceSlice (U.map (castMap2 γ).mulVecLin) p ∧ D.hFinMod (U.map (castMap2 γ).mulVecLin) p = D.hFinMod U y := by
    rintro U y a ⟨γ, hγ, v, hWitness, rfl⟩
    obtain ⟨o, e⟩ := (energyBounds D U y (compatible_of_admissible a)).1 v hWitness
    obtain ⟨c, d, f⟩ := translateWitt lv map_arithmeticAction2 (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, arithmetic_action_mem_mapped_span (by simpa using add_mem hWitness.2 a.2.2)⟩, by rw [← d, lie_domain_eq_of_admissible hWitness.2], f.trans e⟩
  have hAlgExtension := fun U y (a : D.IsAdmissibleExtension U y) => (alg D 3 κ θ 𝒯 m0 hBound b U y (compatible_of_admissible a)).2
  have hPMem : p ∈ D.pointSpecialClosure p := subset_arithmetic_saturation _ _ (mem_own_lie_domain hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, hPMem⟩, fun S h => ?_⟩, hAlgExtension _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, hWitness, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c hWitness)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (arithmeticAction_mul_apply _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ hPMem)
    exact ⟨_, c, f.trans ((hAlgExtension U y a).symm.trans ((congrArg _ e.symm).trans (hAlgExtension _ _ am))),
      projection_level_map_aut (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (orbitSet (D.level2 3)) (((energyBounds D _ p (compatible_of_admissible am)).2.1 U (compatible_of_admissible a) (le U a)).2 e.le)⟩
end PrimeFiltrationFamily

end PureShimura2
