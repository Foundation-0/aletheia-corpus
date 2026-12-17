/- Reading edition
Studies reductions modulo N of integer matrices that act as automorphisms fixing integral
kernel vectors, characterises this property modulo N, and builds a finite family of level
three elements separating such reductions.
-/

import P.PureShimura.E.EventualCongruenceSequenceQuotient
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ChartAssembly
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra KillingDualReconstruction
variable {D : Datum2} {N M : ℕ} {u v : SquareMatrix D.n ℤ} {γ β : IntGL D.n} {y : Vec2 D.n ℝ}

theorem linear_combination_not_torsion (c2 : F.hTwoLeC) (h : γ ∈ D.level2 3) (hy : y ∈ D.X) (e : act2 γ y = y) : γ = 1 := by
  have b : project2 (⊥ : RationalSubspace D.n) = ⊥ := le_bot_iff.1 (realSpan_le_iff.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.subspaceSlice ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, ad_zero, zero_mulVec]; rfl, fun x a => by
    rw [show countable_algebraicClosure_rat x = 0 from b.le (cast_mem_realSpan a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (mem_centralizer_iff2.2 fun x a => by
    rw [show x = 0 from a, ad_zero, zero_mulVec])).trans (one_mulVec z).symm)).trans cast_integral_matrix_one.symm))
def natSmulCancels (D : Datum2) (a : Vec2 D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0
def IsGoodSection {R : Type} [CommRing R] (z : SquareMatrix D.n R) : Prop := PureShimura2.N.isAutomorphismMatrix D z ∧ ∀ a, natSmulCancels D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : SquareMatrix D.n R}
theorem IsGoodSection.mul (a : IsGoodSection z) (b : IsGoodSection z') : IsGoodSection (z * z') := ⟨mul_mem6 a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem IsGoodSection.inv2 (a : IsGoodSection z) : IsGoodSection z⁻¹ := ⟨inv_mem2 a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem congruence_elt_reduction_fixing (el : SpecialPointStructure2) (h : γ ∈ D.level2 3) : IsGoodSection (queryKey R γ.1) :=
  ⟨mapMatrix_mem _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((canonical_heights_holds3 D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (matrixCentralizer a) k
    rw [mapMatrix_mulVec_comp, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (mapMatrix_mulVec_comp (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem fixing_mod_iff : IsGoodSection (queryKey (ZMod N) u) ↔ IsUnit (queryKey (ZMod N) u) ∧ ∀ a, sameValueAt N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (natSmulCancels D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, queryKey (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [mapMatrix_mulVec_comp, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨isUnit_of_isAutomorphism h.1, fun a => ⟨sameValueAt_iff_reduce_eq.2 (by rw [map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, ← mapMatrix_mulVec_comp, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (ProjectionLimits.homogeneous_mapMatrix_iff _ u).2 fun j => sameValueAt_iff_reduce_eq.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem mem_congruenceSubgroup_of (h : γ ∈ D.level2 3) (e : queryKey (ZMod N) γ.1 = 1) : γ ∈ D.level2 N :=
  ((canonical_heights_holds3 D N).1 γ).2 ⟨(((canonical_heights_holds3 D 3).1 γ).1 h).1, sameValueAt_iff_reduce_eq.2 (e.trans (map_one _).symm)⟩
theorem dropUnit (h : M ∣ N) (e : queryKey (ZMod N) u = queryKey (ZMod N) v) : queryKey (ZMod M) u = queryKey (ZMod M) v :=
  sameValueAt_iff_reduce_eq.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (sameValueAt_iff_reduce_eq.2 e i j)

theorem exists_level_separating_family (overflow_le_bucket_capacity : F.SpecialLieStructure) (rowSchedule : RationalProjection2.spanCondition) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (D : Datum2) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → IntGL D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.level2 3) ∧ ∀ M u v, IsGoodSection (queryKey (ZMod (N₁ * M)) u) → IsGoodSection (queryKey (ZMod (N₁ * M)) v) → (∀ i, ∃ b : SquareMatrix D.n (ZMod (N₁ * M)),
      queryKey (ZMod (N₁ * M)) u * queryKey (ZMod (N₁ * M)) (γ i).1 = b * queryKey (ZMod (N₁ * M)) u ∧
        queryKey (ZMod (N₁ * M)) v * queryKey (ZMod (N₁ * M)) (γ i).1 = b * queryKey (ZMod (N₁ * M)) v) → sameValueAt M u v := by
  obtain ⟨e, he, -⟩ := hIdempotentExists D
  obtain ⟨V, t, s, sp⟩ := rowSchedule D 3 three_pos dvd_rfl
  obtain ⟨π, h, hRest⟩ := blockProjectionMatrix overflow_le_bucket_capacity hIdempotentExists flip_conjugate_holds he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (hRest (Pi.single i 1)))
  choose γ hGammaSpec15 invGamma using fun i j => (g i j).2
  obtain ⟨⟨b, hBMem⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have hDetNe : (killingMatrix2 D.L ℤ).det ≠ 0 := fun k => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [show killingMatrix2 D.L ℚ = queryKey ℚ (killingMatrix2 D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have hAbsPos := Int.natAbs_pos.2 (mul_ne_zero hDetNe (nonZeroDivisors.ne_zero hBMem))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, hAbsPos, fun p => hGammaSpec15 _ _, fun M u v hu hV H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : Vec2 D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show queryKey ℚ _ = queryKey ℚ _
    rw [ad_map_ringHom, ha, ad_eq_ad_linear, map_zsmul, ← ad_eq_ad_linear, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← invGamma, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : natSmulCancels D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : matrixCentralizer (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← comp_single_one2 (Int.castRingHom ℚ)]
      exact funext fun k => by simp [matrixCentralizer]
    have := (he.2 (countable_algebraicClosure_rat (matrixCentralizer (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← realMatrix_mulVec_cast, mulVec_mulVec, show realMatrix (1 - π) = realMatrix 1 - realMatrix π from map_sub (ratMatrixMap ℝ) _ _, realMatrix_one, mul_sub,
      mul_one, h.mul_realMatrix_eq, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 hAbsPos.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((killingMatrix2 D.L ℤ).det * b).natAbs * M = N at *
  have w := hV.inv2.mul hu
  have hCancel := mul_nonsing_inv_cancel_left _ (queryKey (ZMod N) u) hV.1.1
  have hComm : ∀ j, (queryKey (ZMod N) v)⁻¹ * queryKey (ZMod N) u * queryKey (ZMod N) (γ i j).1 = queryKey (ZMod N) (γ i j).1 * ((queryKey (ZMod N) v)⁻¹ * queryKey (ZMod N) u) := fun j =>
    (isUnit_of_isAutomorphism hV.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, hCancel, ← mul_assoc, c1, c2, mul_assoc, hCancel])
  generalize (queryKey (ZMod N) v)⁻¹ * queryKey (ZMod N) u = x at *
  have hAdZero : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, ad_sub, sub_eq_zero]
    refine (isUnit_of_isAutomorphism w.1).mul_right_cancel ?_
    rw [← w.1.2, ← ad_map_ringHom, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hComm, mul_one, one_mul]
  have hMulSingle : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← comp_single_one2 (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have hCongr := congrArg (fun t => (queryKey (ZMod N) v *ᵥ (killingMatrix2 D.L (ZMod N)).adjugate *ᵥ t) l)
    (show killingMatrix2 D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), killing_eq_trace_ad_mul, ← hMulSingle, hAdZero, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at hCongr
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, hCancel,
    mul_one, ← map_sub, mulVec_single_one, show killingMatrix2 D.L (ZMod N) = queryKey (ZMod N) (killingMatrix2 D.L ℤ) from rfl, ← RingHom.map_det] at hCongr
  simpa [mul_assoc] using hCongr

theorem exists_scalar_mul_integral_poly (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end PureShimura2.scaleFactor5.ChartAssembly
