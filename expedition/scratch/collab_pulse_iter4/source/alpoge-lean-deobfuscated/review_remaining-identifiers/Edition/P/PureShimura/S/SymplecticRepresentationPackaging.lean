/- Reading edition
Shows the linear extension of a rational representation commutes with compatible algebra
maps, builds a doubled complex structure, and packages compatible symplectic data into a
period point with uniform residues.
-/

import P.PureShimura.C.CartanInvolutionAndHermitianForms
import P.PureShimura.C.ComplexStructureFromCommutingSkewMatrices
import P.PureShimura.I.InertiaFixedEigenvaluesOfCommutingMatrices
import P.PureShimura.G.GaloisDensityAndEigenvectorLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex PureShimura2.L PureShimura2.BinaryPolynomial2 Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem linearExtension_comp_algHom {n : ℕ} (ρ : Vec2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, castRatMatrix K (f x) = f' (castRatMatrix K x))
    (x : Vec2 n K) : guardedPhi (f.toLinearMap ∘ₗ ρ) K x = f' (guardedPhi ρ K x) := by
  simp only [guardedPhi, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem freeAlgebra_lift_comp {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev tensorEmbedRefl (K : Type) [CommRing K] := tensorEmbed (Equiv.refl (ι × Fin 2)) K
theorem exists_complex_structure_commuting : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, castRatMatrix K i * tensorEmbedRefl K x = tensorEmbedRefl K x * castRatMatrix K i) ∧
    ∀ (c : ℂ) x, (1 + c • castRatMatrix ℂ i) * tensorEmbedRefl ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], castRatMatrix K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ castRatMatrix K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), tensorEmbedRefl K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [kronecker_transpose, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
structure pairConsistencyIndicator (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Vec2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  inv_semiconj : D.IsMinimalLie U y
  inj : Set.InjOn ρ U
  monoElt : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  hcLe2 : J * J = -1 ∧ (-(castRatMatrix ℝ S * J)).PosDef ∧ ∀ x ∈ project2 U, J * guardedPhi ρ ℝ x - guardedPhi ρ ℝ x * J = (2 : ℝ) • guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • castRatMatrix ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => castRatMatrix ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (permutationTags (countable_algebraicClosure_rat x))) p = 0
  mem : ∀ a ∈ project2 U, y - a ∈ project2 (D.lieCenter U) → J ∈ Algebra.adjoin ℝ {guardedPhi ρ ℝ a, castRatMatrix ℝ i}
theorem pairConsistencyIndicator.exists_period {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Vec2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : pairConsistencyIndicator y U ρ i S J) {G : ℕ} (E : SymplecticEmbedding S G) :
    ∃ τ, Siegel2.hcLe2 τ = E.Ψ ℝ J ∧ UniformResiduesBelowDepth y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := point2 (by rw [← map_mul, h.hcLe2.1, map_neg, map_one]) (E.pos J h.hcLe2.2.1)
  have x := linearExtension_comp_algHom ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.inv_semiconj, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.monoElt a b).1, fun c d => ?_⟩,
    guardedPhi _ ℝ, linearExtension_ratCast _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.monoElt a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.hcLe2.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.monoElt a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← freeAlgebra_lift_comp, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show BinaryPolynomial2.ext _ ℝ a = _ from x a, show Siegel2.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : WeylCompleteReducibility) (a2 : Siegel2.F.GaloisTransitivity) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) {𝔢 : RationalSubspace D.n} (h : isAdmissible y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, Wi2 S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ pairConsistencyIndicator y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := univ2 (fun _ => scaleFactor5.SpecialPointStructure.rational_of_galois_fixed a2) t
  have hInjOn : Set.InjOn (guardedPhi ρ ℂ) (degreeBlock U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((minLie D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := exists_posDef_twisted_invariant t.1 d s hInjOn w c
  have ce : ∀ a, y - a ∈ project2 (D.lieCenter U) → ∀ x ∈ project2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := mem_realSpan_centralizer_iff.1 b x e
    rwa [ad_mul_vec_antisymm, neg_eq_zero, ad_sub, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (overflow_le_bucket_capacity D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := exists_polynomial_complex_structure_of_cartan t.1 d s hInjOn p hH a1 (ce a a0)
  obtain ⟨hFirstCond, hSum⟩ := hr _ rfl
  obtain ⟨i, hIMem, hTransposeNeg, hCommute, hAux⟩ := exists_complex_structure_commuting (ι := Fin m)
  have hMapCommute : ∀ (K : Type) [Field K] [CharZero K] (x : SquareMatrix m ℚ), castRatMatrix K (tensorEmbedRefl ℚ x) = tensorEmbedRefl K (castRatMatrix K x) := fun K _ _ =>
    tensor_embed_map _ _ Rat.cast_zero
  have hHom := linearExtension_comp_algHom ρ _ _ (hMapCommute ℝ)
  have hMapMulAeval : tensorEmbedRefl ℝ (guardedPhi ρ ℝ a * aeval (guardedPhi ρ ℝ a * guardedPhi ρ ℝ a) r) = tensorEmbedRefl ℝ (guardedPhi ρ ℝ a) * aeval (tensorEmbedRefl ℝ (guardedPhi ρ ℝ a) * tensorEmbedRefl ℝ (guardedPhi ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have hCommAeval := fun x (k : x * guardedPhi ρ ℝ a = guardedPhi ρ ℝ a * x) => commute_mul_aeval_square k r
  generalize guardedPhi ρ ℝ a * aeval (guardedPhi ρ ℝ a * guardedPhi ρ ℝ a) r = j at hFirstCond hSum hMapMulAeval hCommAeval
  obtain ⟨J, hJDef⟩ : ∃ J, J = tensorEmbedRefl ℝ j + (1 + tensorEmbedRefl ℝ j * tensorEmbedRefl ℝ j) * castRatMatrix ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := hJDef ▸ complex_structure_sq_eq_neg_one2 (hCommute ℝ j) (by simpa only [map_mul, map_neg] using congrArg (tensorEmbedRefl ℝ) hFirstCond)
    (by rw [← ratEmbed_mul, hIMem, ← ratEmbed_one ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ project2 U, J * tensorEmbedRefl ℝ (guardedPhi ρ ℝ x) - tensorEmbedRefl ℝ (guardedPhi ρ ℝ x) * J = (2 : ℝ) • tensorEmbedRefl ℝ (guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      tensorEmbedRefl ℝ (guardedPhi ρ ℝ (twistMatrix D.L y *ᵥ x)) * J = J * tensorEmbedRefl ℝ (guardedPhi ρ ℝ x) := fun x e => by
    have e1 := ad_mulVec_mem_of_generators t.1.2.2 x e
    have e2 := ad_mulVec_mem_of_generators t.1.2.2 _ e1
    have hAdMem := ad_sq_on_pp_eq_neg t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := hSum _ ⟨e1, x, rfl⟩
    obtain ⟨hLeftZero, hConstraint⟩ := hSum _ ⟨e2, _, rfl⟩
    rw [hAdMem, map_neg] at hLeftZero hConstraint
    have hEq := hCommAeval _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← guardedPhi_bracket_complex s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, hAdMem, add_neg_cancel, map_zero])))
    have := commutator_relations_complex_structure (j := tensorEmbedRefl ℝ j) (K := tensorEmbedRefl ℝ (guardedPhi ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := tensorEmbedRefl ℝ (guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := tensorEmbedRefl ℝ (guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, hEq, map_mul]) (hCommute ℝ _) (hCommute ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, hLeftZero, map_neg]) (by rw [← map_mul, hConstraint, neg_neg])
    rwa [← hJDef, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← involution_mulVec_eq] at this
  have hTransposeNeg2 : (castRatMatrix ℝ i)ᵀ = -castRatMatrix ℝ i := (congrArg (castRatMatrix ℝ) hTransposeNeg).trans (Matrix.map_neg _ Rat.cast_neg _)
  have hCommJ : castRatMatrix ℝ i * J = J * castRatMatrix ℝ i := by
    have := hCommute ℝ j
    rw [hJDef]; linear_combination (norm := noncomm_ring) this + (this * tensorEmbedRefl ℝ j + tensorEmbedRefl ℝ j * this) * castRatMatrix ℝ i
  obtain ⟨S, S', hOneLeZ2, dvd_of_hat_eq_zero, hDetNe22, hSpan, hRest⟩ := right_base_of_compatible_forms (insert i (tensorEmbedRefl ℚ '' (ρ '' U))) (tensor_embed_pos_def _ p) sq
    (hJDef ▸ cayley_adjusted_skew_of_skew (by
      rw [tensor_embed_transpose, ← map_mul, ← map_mul, hH a a1, involution_mulVec_eq, ← ce a a0 a a1, ad_mulVec_self, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [hTransposeNeg2, neg_mul, hCommute, neg_add_cancel]) (hCommute ℝ _) r hMapMulAeval)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [hTransposeNeg2, neg_mul, ← mul_assoc, hCommute, mul_assoc, hCommJ, mul_assoc, neg_add_cancel]
      · rw [hMapCommute, castRatMatrix, ← linearExtension_real_ratCast, ← mul_assoc, tensor_embed_transpose, ← map_mul, hH _ (cast_mem_realSpan e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (cast_mem_realSpan e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (tensorEmbedRefl ℚ '' (ρ '' U)), (castRatMatrix ℝ g)ᵀ * castRatMatrix ℝ S + castRatMatrix ℝ S * castRatMatrix ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine hJDef ▸ cayley_adjusted_skew_of_skew ?_ (k' i (.inl rfl)) (hCommute ℝ _) r hMapMulAeval
      rw [← hHom]
      exact (realSpan_le_iff (W := LinearMap.ker ((LinearMap.mulRight ℝ (castRatMatrix ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (castRatMatrix ℝ S)) ∘ₗ guardedPhi _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, linearExtension_real_ratCast]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have hMapInj : Function.Injective (castRatMatrix (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (tensorEmbedRefl ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, hOneLeZ2, dvd_of_hat_eq_zero, hDetNe22, t, fun x e z f o => ?_,
    fun x e => ⟨hSpan _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), hCommute ℚ _, fun z f => ?_⟩, ⟨hIMem, hSpan _ (.inl rfl)⟩,
    ⟨sq, hRest, fun x e => by rw [hHom, hHom, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := hInjOn (complexify_mem_iff_mem_real.2 (cast_mem_realSpan e)) (complexify_mem_iff_mem_real.2 (cast_mem_realSpan f)) (by rw [complexify_ratCast2, complexify_ratCast2, linearExtension_ratCast, linearExtension_ratCast, tensor_embed_injective _ (fun _ => 0) o])
    rw [complexify_ratCast2, complexify_ratCast2] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change tensorEmbedRefl ℚ (ρ _) = tensorEmbedRefl ℚ (ρ x) * tensorEmbedRefl ℚ (ρ z) - tensorEmbedRefl ℚ (ρ z) * tensorEmbedRefl ℚ (ρ x)
    rw [← map_mul (tensorEmbedRefl ℚ), ← map_mul (tensorEmbedRefl ℚ), ← map_sub]
    have := guardedPhi_bracket_complex s (cast_mem_realSpan e) (cast_mem_realSpan f)
    rw [ad_cast_mulVec_cast, linearExtension_real_ratCast, linearExtension_real_ratCast, linearExtension_real_ratCast, ← ratEmbed_mul, ← ratEmbed_mul, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [hMapInj this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (guardedPhi ρ ℂ '' degreeBlock U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, complexify_mem_iff_mem_real.2 (cast_mem_realSpan x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (hAux (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← freeAlgebra_lift_comp, ← freeAlgebra_lift_comp]
      congr 3; ext1 x
      exact ((hMapCommute ℂ _).trans (congrArg _ ((congrArg _ (complexify_ratCast2 _)).trans (linearExtension_ratCast ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← freeAlgebra_lift_comp]
    simp only [g, l _ (complexify_mem_iff_mem_real.2 (cast_mem_realSpan (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (exists_pth_power_decomp t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [killing_ad_mulVec_left, ad_mul_vec_antisymm, ad_sub, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {tensorEmbedRefl ℝ (guardedPhi ρ ℝ a'), castRatMatrix ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [hHom, hJDef, hMapMulAeval]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem real_ceiling_bound (w : WeylCompleteReducibility) (a2 : Siegel2.F.GaloisTransitivity) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) : NormalizerConjugation := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, hOneLeZ2, dvd_of_hat_eq_zero, hDetNe22, p⟩ := pre w a2 overflow_le_bucket_capacity minLie h
    obtain ⟨E, -⟩ := copyIndex S S' hOneLeZ2 dvd_of_hat_eq_zero hDetNe22
    obtain ⟨τ, -, u⟩ := p.exists_period E
    obtain ⟨r, c⟩ := center2 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end PureShimura2.HasPermutationExpansion
