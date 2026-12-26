/- Reading edition
Shows that for almost all primes, automorphisms compatible with the valuation fix an
algebraic number satisfying a^p ≡ a, and that Galois matrices commute with torus-fixing
similitudes.
-/

import P.PureShimura.C.CongruenceCosetHeckeAssembly
import P.PureShimura.R.RationalIsogenyCongruenceLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.hwLe
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 PureShimura2.Lattice3.Q PureShimura2.normProduct.RealRootApproximation
open PureShimura2.LinearGroup hiding k
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace translateWitt ratMatrixToComplex)
open LT.A (ofReal_injective2 ofReal_ad_mulVec bracket_apply)
variable {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {δ : SquareMatrix D.n ℚ}

theorem hScaledFixed2 {a : ℂ} (h : IsAlgebraic ℚ a) : HasBoundedProjectiveCoords fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine valData_mono_imp (valData_and (valData_mem h) (valData_forall fun b : P.rootSet ℂ => valData_mem (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := residue_eq_zero_iff10 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (residue_eq_zero_iff8 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (residue_eq_zero_iff8 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := valuation_lt_one_iff5.2 ((valuation_lt_one_iff5.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((valuation_lt_one_iff5.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem fixed_of_preserves_algebraic_valuation (K : TriBits) [FiniteDimensional ℚ K] : FunctionalTranscendence fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := splitData_mono_imp (splitData_and (splitData_hypothesis K) (valData_to_split (valData_forall fun i => hScaledFixed2
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem commute_of_kernel_commuting (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) {A A' : SquareMatrix D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := TorusWeightDecomposition.exists_simultaneous_eigenbasis b.1 b.2.1
  have k : ∀ A : SquareMatrix D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = ratMatrixToComplex A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((degreeBlock_le_iff2 (V := LinearMap.ker (ratMatrixToComplex A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.mem_of_basis_support_mem β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (TorusWeightDecomposition.eigenvalue_eq_of_repr_ne_zero β (e t) (by
        rw [← mulVec_smul, ← e, bracket_apply, bracket_apply, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((degreeBlock_le_iff2 (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (ratMatrixToComplex A) ∘ₗ adLinear D.L ℂ)
          (LinearMap.mulLeft ℂ (ratMatrixToComplex A) ∘ₗ adLinear D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * ratMatrixToComplex A = ratMatrixToComplex A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.ratVecToComplex u) = ratMatrixToComplex (ad D.L ℚ u) from (adjoint_map_ringHom D.L (Rat.castHom ℂ) u).symm, ← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, rat_cast_int_matrix_mulVec, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem galois_matrix_commutes_of_fixes_torus (hStabilizer2 : StabilizerFixesCentralizerModLevel) (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) {C : D.ThetaFamilyData} {σ u} (n : C.GaloisCompatibleData σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    smooth_hypersurfaces_result u * ratMatrixToAlgebra δ = ratMatrixToAlgebra δ * smooth_hypersurfaces_result u := by
  obtain ⟨u', w, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, smooth_hypersurfaces_result u *ᵥ auxWidth a = auxWidth a := fun a r => (transports_iff_limMatrix w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_vec a a
    refine ⟨d, A, A, p, e, e, fun N l i => hStabilizer2 D C σ c u n A (ofReal_injective2 ((ofReal_ad_mulVec _ _).trans ((TorusWeightDecomposition.bilinear_eq_zero_of_mem b.2.1 (PureShimura2.LT.A.ofReal_mem_rationalSpan_iff.2 b.1.2.2)
      (cast_mem_complexSpan_iff.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have hRatLinear : ∀ (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (x : firstCoordsSubmodule) (q : ℚ), φ (x * algebraMap ℚ firstCoordsSubmodule q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (g : SquareMatrix D.n firstCoordsSubmodule) (A : SquareMatrix D.n ℚ), (g * ratMatrixToAlgebra A).map φ = g.map φ * A ∧ (ratMatrixToAlgebra A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, ratMatrixToAlgebra, hRatLinear],
      Matrix.ext fun i j => by simp [mul_apply, ratMatrixToAlgebra, ← Algebra.smul_def]⟩
  suffices (smooth_hypersurfaces_result u - 1) * ratMatrixToAlgebra (δ - 1) = ratMatrixToAlgebra (δ - 1) * (smooth_hypersurfaces_result u - 1) by
    rw [map_sub, ratEmbed_one] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((commute_of_kernel_commuting b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (smooth_hypersurfaces_result u - 1) *ᵥ auxWidth a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, auxWidth, hRatLinear, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← adjoint_ratEmbed, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem degree_closure_realization : ProjectorRealizationFromExt := by
  intro _ _ fn hStabilizer2 cn _ hFnProp hCnProp _ D C c 𝔱 hHundredLeLam
  obtain ⟨K, _, fx⟩ := hFnProp D C c 3 (hCnProp D c 𝔱 hHundredLeLam).1 three_pos dvd_rfl
  refine splitData_mono_imp (splitData_and (cn D c 𝔱 3 hHundredLeLam three_pos dvd_rfl) (fixed_of_preserves_algebraic_valuation K)) ?_
  rintro p v hp ⟨cn, hCn⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (mul_congruence_mem_coset_set (mul_congruence_mem_coset_set h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (hCn σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ _ _ u n).1
  have m₁ := galoisData_translate_by_congruence n a
  have m₂ := galoisData_translate_by_congruence n'' (inv_mem a')
  rw [← mulVec_castInt_eq, ← rational_action_mul, ← mul_assoc, (castMatrix_inv_mul_and_mul_inv γ').1, one_mul, rational_action_mul, mulVec_castInt_eq, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (correspondenceOfDatum C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := PureShimura2.isBoundedMeasurable2.modularAction fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (galois_matrix_commutes_of_fixes_torus hStabilizer2 hHundredLeLam n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using sameValueAt_mul2 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := exists_congr_relating_targets m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := exists_congr_relating_targets n₃ m₂
  replace e₁ := limMatrix_eq_of_congr e₁
  replace e₂ := limMatrix_eq_of_congr e₂
  rw [ratCongr_iff_limMatrix_intertwines (action_entry_compatible n₂) (action_entry_compatible n₃)] at l
  rw [ratCongr_iff_limMatrix_intertwines (action_entry_compatible n) (action_entry_compatible n'')] at li
  simp only [limMatrix_mul, preservesLie_complexify] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, injective_restrict ?_⟩
  rw [← mul_one (ratMatrixToAlgebra β), ← w'.i, ← mul_assoc, ← li, ratEmbed_mul, ratEmbed_mul, ratEmbed_mul, ratEmbed_mul, ← mul_assoc (smooth_hypersurfaces_result u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (smooth_hypersurfaces_result r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (ratMatrixToAlgebra (queryKey γ⁻¹.1)), ← ratEmbed_mul, (castMatrix_inv_mul_and_mul_inv γ).1, ratEmbed_one,
    one_mul, w'.i, mul_one]

end PureShimura2.hwLe
