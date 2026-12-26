/- Reading edition
Shows the span projection is unique and intertwines adjoint maps, relates rational and
complex adjoint matrices, and produces a rational projector compatible with an analytic
subspace.
-/

import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms
import P.PureShimura.A.AdjointCubeProjectionsAndTensorPairing
import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.C.CayleyChartComplexProjectors
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.RationalProjection2
open Matrix Complex PureShimura2.L NormedSpace
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.G (ad_map_ringHom hasDerivAt_bilinear_exp_smul)
def spanCondition : Prop := ∀ (D : Datum2) M, 0 < M → 3 ∣ M → ∃ U, D.IsMinimalLie U D.y₀ ∧ D.subspaceSlice U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => castMap2 γ - 1) '' (D.level2 M : Set (IntGL D.n)))
theorem rowSchedule (bs : ThetaBaseExistence) (hInput30 : PrimeFiltrationFamily) (al : ThetaAlgebraicityFromTorsion) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (minLie : F.MinimalLieDomainProperties) : spanCondition := fun D M M0 hMBound => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 hMBound
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.TorsionMatrixCompatibility ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
  have hW := (al D M _ θ 𝒯 M0 hMBound hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := hInput30 D M _ θ 𝒯 M0 hMBound hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 hMBound hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, hGammaSpec⟩ := (fieldInput2 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) cast_integral_matrix_one).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.subspaceSlice U y := by
    have := Set.image_mono (f := act2 γ⁻¹) (show D.X ⊆ _ from fun x m => hGammaSpec ⟨m, mem_realSpan_top⟩)
    rwa [(((canonical_heights_holds3 D M).1 _).1 (inv_mem hγ)).1.2, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply] at this
  refine ⟨U, ((minLie D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : Datum2} {e : SquareMatrix D.n ℝ} {w : Vec2 D.n ℝ}
theorem ad_kills_of_killing_orthogonal (h : ∀ y ∈ D.X, w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  EntrywiseAnalyticAt.G.eq_zero_of_twisted_killing_zero (mem_periods_of_mem_domain hy) (by
    generalize twistMatrix D.L y *ᵥ _ = v
    have := hasDerivAt_bilinear_exp_smul (ad D.L ℝ v) (w ᵥ* killingMatrix2 D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (exp_ad_mem_hermitianDomain (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, ad_smul, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [killing_ad_mulVec_left, ad_mul_vec_antisymm y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem ad_mul_proj_eq (hProjLaws : CompactProjectionLaws) (h : IsCompactFactorProjection D e) (v : Vec2 D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((hProjLaws D e h).2.1 (permutationTags v)).2
    rw [← complexify_mulVec2, ad_complexify, ad_complexify] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem mulVec_eq_zero_of_ad_kill (hProjLaws : CompactProjectionLaws) (h : IsCompactFactorProjection D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  eq_zero_of_ad_eq_zero D.mem (mulVec_injective (funext fun v => by
    rw [← ad_mul_proj_eq hProjLaws h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (ad_mul_vec_antisymm w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem proj_unique (hProjLaws : CompactProjectionLaws) (h : IsCompactFactorProjection D e) {e'} (h' : IsCompactFactorProjection D e') : e = e' := mulVec_injective (funext fun v => by
  have := mulVec_eq_zero_of_ad_kill hProjLaws h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : SquareMatrix n ℚ →+* SquareMatrix n ℂ := (Rat.castHom ℂ).mapMatrix
theorem realMatrix_map_ofReal {n : ℕ} (B : SquareMatrix n ℚ) : (realMatrix B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem ratCast_mulVec_complexify {n : ℕ} (B : SquareMatrix n ℚ) (v : Vec2 n ℚ) : ι B *ᵥ permutationTags (countable_algebraicClosure_rat v) = permutationTags (countable_algebraicClosure_rat (B *ᵥ v)) := by rw [← realMatrix_map_ofReal, ← complexify_mulVec2, realMatrix_mulVec_cast]
theorem ratCast_ad_eq_complex_ad (v : Vec2 D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (permutationTags (countable_algebraicClosure_rat v)) := by rw [ad_complexify, ad_rat_cast_real, realMatrix_map_ofReal]
theorem matrix_ext_on_basis {n : ℕ} {A B : SquareMatrix n ℂ} (h : ∀ j, A *ᵥ permutationTags (countable_algebraicClosure_rat (Pi.single j 1)) = B *ᵥ permutationTags (countable_algebraicClosure_rat (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show permutationTags (countable_algebraicClosure_rat (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [permutationTags, countable_algebraicClosure_rat, e]]
    exact h j
theorem consequence_of_common_and_shared (overflow_le_bucket_capacity : F.SpecialLieStructure) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (h : IsCompactFactorProjection D e) {U : RationalSubspace D.n} (t : D.IsMinimalLie U D.y₀) (s : D.subspaceSlice U D.y₀ = D.X) :
    ∃ π : SquareMatrix D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ countable_algebraicClosure_rat v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, hNSpec, hN⟩ := (overflow_le_bucket_capacity D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 hNSpec.ne'),
      show matrixCentralizer (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [matrixCentralizer, e]]
  choose u u1 hLeMul3 using h0
  obtain ⟨π, hπ⟩ : ∃ π : SquareMatrix D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := matrix_ext_on_basis fun j => by
    have := mulVec_eq_zero_of_ad_kill flip_conjugate_holds h (w := countable_algebraicClosure_rat (Pi.single j 1 - u j)) (ad_kills_of_killing_orthogonal fun y hy => realSpan_le_iff (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (countable_algebraicClosure_rat (Pi.single j 1 - u j)) ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [countable_algebraicClosure_rat, dotProduct, mulVec, killingMatrix2] using congrArg (Rat.cast : ℚ → ℝ) (hLeMul3 j x m)) (s.ge hy).2)
    rw [show countable_algebraicClosure_rat (Pi.single j 1 - u j) = countable_algebraicClosure_rat _ - countable_algebraicClosure_rat _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ratCast_mulVec_complexify, hπ, ← complexify_mulVec2, ← complexify_mulVec2, this]
  have hStep16 : ∀ v v', e.map ofReal *ᵥ permutationTags (countable_algebraicClosure_rat v) = e.map ofReal *ᵥ permutationTags (countable_algebraicClosure_rat v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := hIdempotentExists D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, ratCast_mulVec_complexify, ratCast_mulVec_complexify, ← complexify_mulVec2, ← complexify_mulVec2] at k
    rw [← proj_unique flip_conjugate_holds h a, show countable_algebraicClosure_rat (π *ᵥ v - π *ᵥ v') = countable_algebraicClosure_rat _ - countable_algebraicClosure_rat _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have transpose_mul_killingForm_comm : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact hStep16 _ _ (by rw [← ratCast_mulVec_complexify, ← ratCast_mulVec_complexify, mulVec_mulVec, mulVec_mulVec, k]))
  have hKillingInv : killingMatrix2 D.L ℚ * π = πᵀ * killingMatrix2 D.L ℚ * π := Matrix.ext fun i j => by
    have := hLeMul3 i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have hTransComm : πᵀ * killingMatrix2 D.L ℚ = killingMatrix2 D.L ℚ * π := by
    have := congrArg transpose hKillingInv
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, killing_matrix_transpose, ← mul_assoc, ← hKillingInv] at this
  have hAdComm : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := transpose_mul_killingForm_comm (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, ratCast_ad_eq_complex_ad, ← mul_assoc, ((flip_conjugate_holds D e h).2.1 _).1, ← ((flip_conjugate_holds D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * killingMatrix2 D.L ℚ) a
    simp only [transpose_mul, mul_assoc, hTransComm] at b
    simp only [← mul_assoc _ (killingMatrix2 D.L ℚ), ad_transpose_killing, neg_mul, mul_neg, neg_inj, mul_assoc (killingMatrix2 D.L ℚ), hTransComm, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (hStep16 v 0 (by
    rw [← complexify_mulVec2, ← complexify_mulVec2, k, show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), transpose_mul_killingForm_comm, fun v => ⟨hAdComm v, mulVec_injective (funext fun z => by
      rw [ad_mul_vec_antisymm, mulVec_mulVec, ← hAdComm, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm z, mulVec_neg, neg_neg])⟩⟩

theorem mul_eq_smul_one_of_reverse (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (rowSchedule : spanCondition) (scale2 : powerSumNonvanishing) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (ch : LocalChartsExist) (hBlockEnd : ConjugationDataLaws) : IsogenyImageLevelCompatibility := by
  intro D e c Γ h σ1 hc hcAux hΓ
  obtain ⟨U, t, s, sp⟩ := rowSchedule D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, hStep16, transpose_mul_killingForm_comm, hKillingInv⟩ := consequence_of_common_and_shared overflow_le_bucket_capacity hIdempotentExists flip_conjugate_holds h t s
  obtain ⟨K⟩ := ch D
  have tr := ((hBlockEnd D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := flip_conjugate_holds D e h
  have hGammaMem : ∀ γ ∈ D.level2 3, ι (castMap2 γ) = domainActionMatrix D γ ∧ e.map ofReal * domainActionMatrix D γ = domainActionMatrix D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := hIdempotentExists D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((canonical_heights_holds3 D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← proj_unique flip_conjugate_holds h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show domainActionMatrix D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have hFixY : e.map ofReal *ᵥ permutationTags c.y = permutationTags c.y := by rw [← complexify_mulVec2, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ permutationTags v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((complexify_mulVec2 e v).trans k) i)
  have em : ∀ a, (e * realMatrix a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (realMatrix_map_ofReal a))
  simp only [em]
  generalize e.map ofReal = E at *
  have hEqAll := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := harm.inv2 c.ok.2.2.1.2 u
  have hComm : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (SquareMatrix D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (SquareMatrix D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : SquareMatrix D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.level2 3, castMap2 γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hcAux m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (scale2 _ γ d d0 (((canonical_heights_holds3 D 3).1 γ).1 m).2)
    rw [show castMap2 γ ^ d = castMap2 (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(hGammaMem _ k.2).1.symm ▸ (hGammaMem _ k.2).2, castMap2 β, by rw [(hGammaMem _ k.2).1, (hGammaMem _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ permutationTags (countable_algebraicClosure_rat x') = (E * g) *ᵥ permutationTags (countable_algebraicClosure_rat x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have b1 : E * ι B = E * ad D.L ℂ (g *ᵥ permutationTags (countable_algebraicClosure_rat x)) := by
      rw [(hKillingInv x).2, map_mul, ← mul_assoc, p2, ratCast_ad_eq_complex_ad, ← hc] at b
      rw [hg.ad_mulVec_eq_conj u', ← mul_assoc, ← mul_assoc, ← hComm, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ permutationTags (countable_algebraicClosure_rat x) = z at b1
    obtain ⟨x', k⟩ := exists_ad_of_derivation D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (hKillingInv _).2, ← mul_assoc, ← (hKillingInv v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine transpose_mul_killingForm_comm _ _ ?_
      rw [map_sub, map_mul, map_mul, ratCast_ad_eq_complex_ad, ratCast_ad_eq_complex_ad, (e2 _).1, ← ratCast_mulVec_complexify, mulVec_mulVec, b1, ← mulVec_mulVec, ← (e2 _).1, ad_bracket_eq_commutator,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, b1, hEqAll (permutationTags (countable_algebraicClosure_rat v)), mul_assoc _ E, mul_assoc _ E, b1]
    exact ⟨x', ad_injective D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← ratCast_ad_eq_complex_ad, ← k, map_mul, ← mul_assoc, p2, b1])⟩
  obtain ⟨b, b1, hPiMul, hMulPi⟩ : ∃ b : SquareMatrix D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := matrix_ext_on_basis fun j => by
      rw [← hf, ← mulVec_mulVec, ratCast_mulVec_complexify, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := transpose_mul_killingForm_comm π 1 (by rw [p2, map_one, mul_one])
    have j := transpose_mul_killingForm_comm (b * π) b (by rw [map_mul, ← mul_assoc, k, ← hComm, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have hHomRep : harm D.L b := fun v => by
    have i := transpose_mul_killingForm_comm (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, ratCast_ad_eq_complex_ad, ratCast_ad_eq_complex_ad, ← mul_assoc, ← mul_assoc, b1, mul_assoc, hg, (e2 _).1, ← ratCast_mulVec_complexify, mulVec_mulVec, b1,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, b1, ← mul_assoc, hEqAll, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) hPiMul
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, ad_sub, (hKillingInv _).2] at j
    linear_combination (norm := noncomm_ring) i + hPiMul * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * hPiMul + (hKillingInv (b *ᵥ v)).1 * b -
      (hKillingInv (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) hPiMul
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [hStep16 v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, hComm, ← b1, ← mulVec_mulVec, ← mulVec_mulVec, ratCast_mulVec_complexify, k,
        show permutationTags (countable_algebraicClosure_rat (0 : Vec2 D.n ℚ)) = 0 from funext fun _ => by simp [permutationTags, countable_algebraicClosure_rat], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, b1, ← hComm, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : harm D.L (realMatrix a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, ad_sum, ad_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = countable_algebraicClosure_rat (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [countable_algebraicClosure_rat, e],
      mulVec_smul, ad_smul, ad_smul, realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, mul_smul_comm, smul_mul_assoc, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, hHomRep.inv2 v]
  have hYPrime : c.y' = realMatrix a *ᵥ c.y := EntrywiseAnalyticAt.Y.eq_mulVec_of_movesTo_real (by
    have i : ι a *ᵥ permutationTags c.y = c.h *ᵥ permutationTags c.y := ad_injective D.mem (by
      have j : harm D.L (ι a) := realMatrix_map_ofReal a ▸ EntrywiseAnalyticAt.G.preservesLie_complexify c2
      conv_rhs => rw [← hFixY, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.ad_mulVec_eq_conj (g' := ι b) (by rw [← map_mul, v', map_one]), ← hFixY, ← (e2 _).2]
      simp only [mul_assoc, b1]
      rw [hComm, ← mul_assoc E, e1])
    rw [N.movesTo, realMatrix_map_ofReal, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, hHomRep.inv2 v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, hYPrime.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (realMatrix a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := periodPoints2 D.L)
      ⟨_, c.ok.1, hYPrime.symm⟩ (Set.image_subset_iff.2 fun z m => c2.periodPoints2 (g' := realMatrix b) (by rw [← ratMatrixToReal_mul, v', realMatrix_one])
        (mem_periods_of_mem_domain m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) hMulPi
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, hStep16 x (mulVec_eq_zero_of_ad_kill flip_conjugate_holds h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end PureShimura2.scaleFactor5.RationalProjection2
