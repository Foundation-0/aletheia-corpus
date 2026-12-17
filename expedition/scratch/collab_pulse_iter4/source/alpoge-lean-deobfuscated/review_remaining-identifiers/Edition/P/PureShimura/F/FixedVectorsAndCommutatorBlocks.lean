/- Reading edition
Finds fixed nonzero vectors from rank gaps of eigenspaces and shows Galois image elements
and their logarithms respect spans of rational subspaces and commutator blocks.
-/

import P.PureShimura.E.ExtendedGaloisLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex PureShimura2.L PureShimura2.LT PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup PureShimura2.GeometricPointStabilizers.R
open SubdataAndModularForms (hMem8)
open NormedSpace (exp)
section
variable {n : ℕ} {L : LieLattice2 n} {e A X : SquareMatrix n ℂ} {W C : Submodule ℂ (Vec2 n ℂ)}
theorem exists_fixed_vector_of_rank_gap (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem exists_pow_commutator_expansion {B : SquareMatrix n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (map_mul_algebraMap2 φ X _).trans ((intertwine_exp ((map_mul_algebraMap2 φ X B).symm.trans ((congrArg (·.map φ) h).trans (map_algebraMap_mul φ B X)))).trans (map_algebraMap_mul φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem comp_ad_mulVec3 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : Vec2 n K) (t : Vec2 n ℚ) :
    φ ∘ (ad L K (padicVal K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [ad_ratCast_eq_ratCastMatrix_ad]
  exact map_linear_combination φ _ a
theorem map_mem_span_ratVec {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : RationalSubspace n} {a : Vec2 n K}
    (h : a ∈ Submodule.span K (padicVal K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (padicVal K' '' (U : Set _)) :=
  mem_span_iff_functionals.2 fun ψ => mem_span_iff_functionals.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem mulVec_form_eq_zero {K : Type} [Field K] [CharZero K] {M : SquareMatrix n ℚ} {w : Vec2 n K} (h : hqMem3 K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (map_linear_combination φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem complexEmbed_eq_ratVec (a : Vec2 n ℚ) : hLowBound3 n a = padicVal ℂ a := (ratToComplex_eq_ofReal a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : Scheme2} {D D₁ : Datum2} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {g : SquareMatrix D.n ℚ_[l]} {a : Vec2 D.n ℚ_[l]}
  {e : SquareMatrix D.n ℂ}
theorem padicGaloisImage_preserves_span (hAdmissible54 : SourceHypotheses.GaloisPreservesIntegerSteps S) (h : y ∈ D.X) (m : g ∈ hImageMem4 l (S.C D) k y) {t} (v : t ∈ D.partner y) :
    g *ᵥ padicVal ℚ_[l] t ∈ Submodule.span ℚ_[l] (padicVal ℚ_[l] '' (D.partner y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := pieceRange (D.partner y)
  obtain ⟨d, B, -, d0, q, -⟩ := exists_common_denominator_matrix (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, matrixCentralizer z ∈ D.partner y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : SquareMatrix D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, hScaledLe, hTagCapacity⟩ := hAdmissible54 D σ y u _ p (admissible_minimal_subspace h) _ (integerLogHeight (l := l) j) z w
    have r : B *ᵥ b = 0 := intCastVec_injective (by rw [int_cast_mulVec_rat, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ hScaledLe, sub_self, smul_zero, cast_zero4])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at hTagCapacity
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (hTagCapacity i').mul_left _
  have e1 : (intMatrixCastLinearMap l B * g) *ᵥ indexMap2 t = intMatrixCastLinearMap l (0 : SquareMatrix D.n ℤ) *ᵥ indexMap2 t :=
    HasAdicLimit.on ((HasAdicLimit.const B).mul (show HasAdicLimit (fun j => u (l ^ j)) g from c)) (HasAdicLimit.const (l := l) (0 : SquareMatrix D.n ℤ)) e0 v
  have e2 : hqMem3 ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ padicVal ℚ_[l] t = 0 := by
    rw [show intMatrixCastLinearMap l (0 : SquareMatrix D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, ratCast_intMap_eq_padicCast]
    exact e1
  generalize g *ᵥ padicVal ℚ_[l] t = w at e2
  refine mem_span_iff_functionals.2 fun φ => ?_
  have hMulVecEq := mulVec_form_eq_zero e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at hMulVecEq
  rw [sub_eq_zero.1 ((smul_eq_zero.1 hMulVecEq).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem logLimit_mem_commutator_block (t1 : StabilizerFixesCentralizerModLevel) (hAdmissible54 : SourceHypotheses.GaloisPreservesIntegerSteps S) (h : y ∈ D.X) (m : g ∈ hImageMem4 l (S.C D) k y) (s : BoxInputIndex D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ degreeBlock (commutatorPreimage D (D.partner y) (D.partner y) ⊓ D.lieCenter (D.lieCenter (D.partner y))) := by
  have o : a ∈ lieNormalizer D.L (Submodule.span ℚ_[l] (padicVal ℚ_[l] '' (D.partner y : Set _))) := logLimit_mem_idealizer s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact padicGaloisImage_preserves_span hAdmissible54 h m v
  refine mem_rationalSpan_iff_forall_functional.2 (mem_span_iff_functionals.1 (map_mem_span_ratVec κ (mem_span_iff_functionals.2 fun φ => Submodule.mem_inf.2
    ⟨mem_commutatorPreimage_iff.2 fun t v => ?_, mem_centralizer_iff2.2 fun t v => ?_⟩)))
  · rw [ad_mul_vec_antisymm, neg_mem_iff, ← comp_ad_mulVec3, ad_mul_vec_antisymm]
    exact mem_span_iff_functionals.1 (neg_mem (E7.compat_iff.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← comp_ad_mulVec3, ad_mul_vec_antisymm, show ad D.L _ a *ᵥ padicVal _ t = 0 from ad_mulVec_eq_zero_of_fixed3 s (padicGaloisImage_fixes_subspace t1 m (fun t v =>
      mem_realSpan_centralizer_iff.1 (cast_mem_realSpan v) y (admissible_minimal_subspace h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem ad_mem_of_commutator (h : D.TorsionMatrixCompatibility U y) : ∀ a ∈ commutatorPreimage D U U ⊓ D.lieCenter (D.lieCenter U), ∀ b ∈ commutatorPreimage D U U ⊓ D.lieCenter (D.lieCenter U), ad D.L ℚ a *ᵥ b ∈ toFamily2 D (D.shiftDerivation U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (commutatorPreimage_le_sup_centralizer h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (commutatorPreimage_le_sup_centralizer h v.1)
    rw [mulVec_add, ad_mul_vec_antisymm a c', mem_centralizer_iff2.1 u.2 c' q', neg_zero, add_zero, ← r, ad_add, add_mulVec, ad_mul_vec_antisymm c, mem_centralizer_iff2.1 q m' p', neg_zero,
      add_zero]
    exact le_commutantSpan (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem ad_preserves_extendedLieAlgebra (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) {b : Vec2 D.n (isPrimrecApproximation l)} (H : ∀ A : SquareMatrix D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    IsInZariskiClosure {X | ∃ g ∈ hImageMem4 l (S.C D) k y, X = g.map (padicAlgebraMap l) * hqMem3 _ A} (segmentProfile (ad D.L _ b) z * hqMem3 _ A)) {v} (m : v ∈ hIgnore l k y (S.C D))
    (m' : v ∈ Submodule.span (isPrimrecApproximation l) (padicVal _ '' (toFamily2 D U : Set _))) : ad D.L _ b *ᵥ v ∈ hIgnore l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := pieceRange U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := gatherAt D.L (hqMem3 (isPrimrecApproximation l) A))).2 (Set.image_subset_iff.2 fun t r => span_mem_of_forall (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec]
    exact mul_mulVec_mem_orbitSpan (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)) _) t r) m'
  refine limit_mulVec_mem_of_scaled_diff (tendsto_segmentProfile_difference _ hTLeL tendsto_prime_pow_image_zero) fun j => sub_mem ?_ m
  rw [← q _ fun X c => segmentProfile_commute (mem_centralizer_iff3.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (hTLeL j).2).ratio_scalar_descends ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (mem_filtration_iff2.1 (map_mem_centralizer2 (padicAlgebraMap l) (uniformizationHoms_iff_mem.1 (padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj u))))]
  exact extendedLieAlgebra_image_stable (galoisLieAlgebra_image_stable eq_zero_of_posDef_conj u) v m
theorem jet_block_map_eq_top (s : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U))) (h : RestIndex D.L (degreeBlock (toFamily2 D U)) e) {φ : SymplecticGrowth D₁ D} (ad_intertwine : Top.U.IsAdjointIntertwiner D₁.L D.L φ)
    (hFlatRep : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : Vec2 D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (Vec2 D.n ℂ)}
    (H : ∀ V : centralizerSet D₁.n ℚ_[l], (∀ ω ∈ adCentralizer D₁.L ℚ, ∀ a, P a → hqMem3 _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ hqMem3 ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, hqMem3 ℂ φ *ᵥ x ∈ degreeBlock (toFamily2 D U) := mem_of_basis_mem2 (V := (degreeBlock (toFamily2 D U)).comap (hqMem3 ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ratCastMatrix_mulVec, ← complexEmbed_eq_ratVec]; exact R.mem_degreeBlock2 (le_commutantSpan (hFlatRep.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ hqMem3 ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.jet_block_map_eq_top s b
    obtain ⟨x, rfl⟩ := (span_le_of_real_mem (S := LinearMap.range (hqMem3 ℂ φ).mulVecLin)).2 (fun a v => (hFlatRep.ge v).elim fun x q =>
      ⟨padicVal ℂ x, (ratCastMatrix_mulVec φ x).trans ((congrArg _ q).trans (complexEmbed_eq_ratVec a).symm)⟩) u
    exact ⟨x, r⟩
  have hBracketCompat : ∀ x z, monoElt D.L (e *ᵥ hqMem3 ℂ φ *ᵥ x) (e *ᵥ hqMem3 ℂ φ *ᵥ z) = e *ᵥ hqMem3 ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(ad_intertwine.splitting_map ℂ).monoElt, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (eq_top_of_idempotent_ranges D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (hqMem3 ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ hqMem3 ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ hqMem3 ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ hqMem3 ℂ φ *ᵥ ε *ᵥ v = e *ᵥ hqMem3 ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.eq_zero_of_bracket_zero_on_range s (h.hIdem4 _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (hqMem3 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.act2 s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((hBracketCompat _ _).trans (congrArg (e *ᵥ hqMem3 ℂ φ *ᵥ ·) (mulVec_ad_comm c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.hIdem4 _) z b
    rw [← u, ← r]
    refine (hBracketCompat _ _).trans ?_
    rw [mulVecLin_apply, ad_endo_mulVec_comm c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine mem_of_basis_mem2 (V := M.comap (e.mulVecLin ∘ₗ (hqMem3 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => map_ratVec κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (hqMem3 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ hqMem3 ℂ φ *ᵥ ε *ᵥ (κ ∘ (hqMem3 _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := idempotent_endo_scalar D₁.mem c i d (ratCastMatrix_mem_adCentralizer w)
  rw [mapMatrix_mulVec, map_ratCastMatrix, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end PureShimura2.E7
