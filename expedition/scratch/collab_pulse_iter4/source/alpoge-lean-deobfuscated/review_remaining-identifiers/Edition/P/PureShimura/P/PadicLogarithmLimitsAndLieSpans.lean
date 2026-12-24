/- Reading edition
Studies ℓ-adic limits of scaled powers (Gˡᵏ−1)/ℓᵏ as logarithms, showing they force
convergence to the identity, intertwine representations, and lie in Lie-closed
Galois-stable matrix spans.
-/

import P.PureShimura.C.ComplexifiedRepresentationTransport
import P.PureShimura.P.PartnerSubalgebraMembership
import P.PureShimura.I.IntegerCastAdjointCompatibility
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.BoundedRepresentation
open Matrix Complex PureShimura2.L PureShimura2.HasPermutationExpansion W Ab Filter Topology PadicInt
open AdicBranch.M hiding ad_map_ringHom comp_mulVec_map
open Siegel2 (MatrixFamily intToRat hcLe2)
open AdicBranch (IsIntegralAutomorph CombinedMaskIndex cartan_form_lie_y)
open E (ComplexSubfield)
open LinearGroup.ResidueSubspaceFamily (taggedConsistencyRows basisCombination_map)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev IsLogLimit (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem relativeMass (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem hrZeroCond : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem tendsto_one_of_scaled_log_limit {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (relativeMass _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem commutator_of_log_limits {G X : SquareMatrix n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : IsLogLimit G X) (q : IsLogLimit b Λ) (r : Vec2 n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : Condition n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (tendsto_one_of_scaled_log_limit q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : Datum2} {C : D.ThetaFamilyData} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g} {σ : IsIntegralAutomorph} {a : SquareMatrix D.n ℤ_[l]}
  {b : MatrixFamily g ℤ_[l]} {k : ComplexSubfield} (P : Place2 l)
theorem log_limit_commutator {G : SquareMatrix D.n ℚ_[l]} {b Λ : MatrixFamily g ℚ_[l]} {x} (p : IsLogLimit G (ad D.L _ x)) (q : IsLogLimit b Λ) (k : ∀ z ∈ degreeBlock U, G.map P.j *ᵥ z ∈ degreeBlock U ∧
    b.map P.j * guardedPhi ρ ℂ z = guardedPhi ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ degreeBlock U, Λ.map P.j * guardedPhi ρ ℂ z - guardedPhi ρ ℂ z * Λ.map P.j = guardedPhi ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  commutator_ext_to_complex P.j fun z m => commutator_of_log_limits p q (guardedPhi ρ _) (W := submoduleComap2 P.j (degreeBlock U)) (fun z m => ⟨mem_pullback_of_comp_eq (comp_mulVec_map _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, map_guardedPhi, comp_mulVec_map]; exact (k _ m).2)⟩) _ (mem_pullback_of_comp_eq (ringHom_comp_cast_eq _ z) (cast_mem_degreeBlock m))
theorem hasTaggedMatrixLimit_of_reductions {u : ℕ → SquareMatrix D.n ℤ} (r : ∀ j, gatherAt j a = hControl5 _ (u (l ^ j))) : HasTaggedMatrixLimit u (cartan_form_lie_y a) :=
  fun j => (entry_close_iff_reduction_eq (b := intToPadicMatrix _)).2 ((r j).trans (reduce_cast_int_matrix _).symm)
theorem cartanForm_map_one : cartan_form_lie_y (1 : SquareMatrix n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem exists_log_generator (size2 : LogarithmExistence) (m : CombinedMaskIndex C σ y y a) (s : σ ∈ hgLe2 k) (o : gatherAt 2 a = gatherAt 2 1) : ∃ x, IsLogLimit (cartan_form_lie_y a) (ad D.L _ x) ∧
    cartan_form_lie_y a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ projective_height_properties C k y P := by
  obtain ⟨A, h⟩ := (size2 l _ P.j).1 (cartan_form_lie_y a) (cartanForm_map_one (n := D.n) (l := l) ▸ entry_close_iff_reduction_eq.2 o)
  obtain ⟨h1, -, h2⟩ := (size2 l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := exists_ad_of_derivation D.mem fun x => (commutator_of_log_limits h2 h2 (adLinear D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, isHom_intMatrixToReal Coe.ringHom (padic_rep_is_automorphism m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, hasTaggedMatrixLimit_of_reductions r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (i : C.Support2 k y) : ∃ E : ComplexSubfield, FiniteDimensional ℚ E ∧ ∀ σ ∈ hgLe2 E, ∀ a : SquareMatrix D.n ℤ_[l], CombinedMaskIndex C σ y y a →
    gatherAt 2 a = gatherAt 2 1 := (fin D C k y i _ blockProjectionMatrix).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (gatherAt_eq_of_congr m q.1 blockProjectionMatrix dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem exists_lift_embedding (size2 : LogarithmExistence) : GeometricPointStabilizers.lAdicLieSpan l C k y ≤ submoduleComap2 P.j (Submodule.span ℂ
    {b | ∃ ω ∈ PureShimura2.W.boundedIntegralGeneratorData D, ∃ a ∈ projective_height_properties C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, hN, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (comp_mulVec_map _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := exists_padic_limit_matrix (p := l) m
  obtain rfl : G = cartan_form_lie_y a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (hasTaggedMatrixLimit_of_reductions r k i j)) hrZeroCond))
  have hPowRel : ∀ M, CombinedMaskIndex C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact combinedMaskIndex_comp (mk_iff.2 ⟨u, m, r⟩) h
  have hMapPow : ∀ M, cartan_form_lie_y (a ^ M) = cartan_form_lie_y a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (tendsto_one_of_scaled_log_limit h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, hMEqSucc⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos hN (blockProjectionMatrix (p := l) (j := j)))
  obtain ⟨z, hOneLeZ2, -, dvd_of_hat_eq_zero⟩ := exists_log_generator P size2 (hPowRel M) (pow_mem (show σ ∈ hgLe2 k from s) _) (entry_close_iff_reduction_eq.1 (by rwa [hMapPow, cartanForm_map_one, ← hMEqSucc]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := ad_injective D.mem ((tendsto_nhds_unique hOneLeZ2 (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, hMapPow, ← hMEqSucc, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (relativeMass j),
        mul_comm (l ^ i), mul_assoc])).trans (ad_smul _ _).symm)
  exact ((submoduleComap2 P.j _).smul_mem_iff (x := x) (relativeMass j)).1 (mem_pullback_of_comp_eq rfl dvd_of_hat_eq_zero))
open MvPolynomial in
theorem exists_unipotent_conjugation {S : Scheme2} (size2 : LogarithmExistence) (pl : CoordinateDenominatorBound) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (ht : SourceHypotheses.UnipotentClosureVanishing S) (i : (S.C D).Support2 k y) :
    ∀ W ≤ degreeBlock (D.shiftDerivation (D.partner y)), (∀ a ∈ projective_height_properties (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : IsIntegralAutomorph, ∃ s : List (SquareMatrix D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ degreeBlock (D.partner y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * iSmulAd D.L (permutationTags y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, hE, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, hv⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, hOneLeZ2, rfl, dvd_of_hat_eq_zero⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => complexify_mem_iff_mem_real.2) (hOneLeZ2 j).1,
    (hOneLeZ2 j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.shiftDerivation (D.partner y)))
  let A := LinearMap.toMatrix' ((D.shiftDerivation (D.partner y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := span_le_of_real_mem (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = permutationTags _
    rw [complexify_ratCast2]
    exact (comp_mulVec_map (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (hyPolar t.symm w ▸ galois_mem_complexBlock t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.bracket2 y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ submoduleComap2 (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : SquareMatrix D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hEvalMul : ∀ M : SquareMatrix D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (hEvalMul _).symm.trans (dvd_of_hat_eq_zero A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := exists_padic_limit_matrix (p := l) mu
      have hMk := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, hxSpec⟩ := exists_log_generator P size2 hMk (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a hMk)
      have o : φ (((cartan_form_lie_y a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (mem_pullback_of_comp_eq
        ((comp_mulVec_map _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (diagonal_equalizer_stable (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ hxSpec) (map_mem_adjoin P.j (fun _ e => e ▸ Algebra.subset_adjoin (ad_map_ringHom _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (hrZeroCond (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((Transfer4.queryKey (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, Transfer4.queryKey], hEvalMul, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (hasTaggedMatrixLimit_of_reductions r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← hv, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((submoduleComap2 (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, upperProj_eq, pm_eq_lowerProj, negProj, posProj]
  congr 3
  module

omit hl in
theorem scalar_of_commute {c : MatrixFamily g ℂ} (h : ∀ A : MatrixFamily g ℚ, Siegel2.IsInfinitesimallySymplectic A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : MatrixFamily g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [Siegel2.IsInfinitesimallySymplectic, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ LinearGroup.ResidueSubspaceFamily.symplecticMatrix)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : Siegel2.CoordinateFamily g → Vec2 D.n ℝ} (s : LinearGroup.IsSiegelModel D ρ π)
include s
open LinearGroup LinearGroup.SubmoduleModel in
theorem exists_adic_lift_intertwining (hk : ProjectiveHeightLaws) (hOrderAux : LinearGroup.HasPermutationExpansion) (sk : GaloisConjugationStatement) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : Siegel2.GaloisCompatibleData σ τ τ v) (c : Siegel2.CongruentMod 3 (v 3) 1)
    (hb : ∀ j, hFlatRep j b = Siegel2.ThetaAndLieBounds.gatherAt _ (v (l ^ j))) : ∃ a : SquareMatrix D.n ℤ_[l], CombinedMaskIndex C σ (π τ) (π τ) a ∧
      ∀ x, b.map (matrix_point_norm_two_sided P) * guardedPhi ρ ℂ x = guardedPhi ρ ℂ (a.map (matrix_point_norm_two_sided P) *ᵥ x) * b.map (matrix_point_norm_two_sided P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, hwCond, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, hySpec⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ hwCond).1
  have o : ∀ x : Vec2 D.n ℝ, realMatrix (1 : SquareMatrix D.n ℚ) *ᵥ x = x := fun x => by rw [realMatrix_one, one_mulVec]
  obtain ⟨β, hBetaProp, hBetaBound, hBetaSpec, -⟩ := hk D D (correspondenceOfDatum C) T σ 1 _ y' (π τ) u w (hOrderAux g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (inverse_matching_holds D T _ _ _ _ hwCond).1
  have huProp : IsCoherentSeq u := fun N N' a b => (p.action_entry_compatible N N' a b).1
  have hwProp : IsCoherentSeq w := fun N N' a b => (q.action_entry_compatible N N' a b).1
  have huMulEqOne : smooth_hypersurfaces_result u * smooth_hypersurfaces_result u' = 1 := (limMatrix_mul _ _).symm.trans ((limMatrix_eq_of_congr fun N a => (p.inv N a).2).trans limMatrix_const_one)
  have hwMulEqOne : smooth_hypersurfaces_result w * smooth_hypersurfaces_result w' = 1 := (limMatrix_mul _ _).symm.trans ((limMatrix_eq_of_congr fun N a => (q.inv N a).2).trans limMatrix_const_one)
  rw [ratCongr_iff_limMatrix_intertwines huProp hwProp, LinearGroup.ratEmbed_one, mul_one] at hBetaBound
  obtain ⟨β', i, i'⟩ := exists_inverse_of_rank_eq hBetaProp.1 hBetaProp.2.1
  obtain ⟨B, rfl⟩ := exists_int_of_limMatrix_eq_rat (β := β) (hwProp.mul fun N N' a b => (p.action_entry_compatible N N' a b).2) (by rw [limMatrix_mul, hBetaBound, mul_assoc, huMulEqOne, mul_one])
  obtain ⟨B', rfl⟩ := exists_int_of_limMatrix_eq_rat (β := β') (huProp.mul fun N N' a b => (q.action_entry_compatible N N' a b).2) (by
    rw [limMatrix_mul, ← mul_one (LinearGroup.ratMatrixToAlgebra β'), ← hwMulEqOne, hBetaBound, ← mul_assoc, ← mul_assoc, ← LinearGroup.ratEmbed_mul, i', LinearGroup.ratEmbed_one, one_mul])
  have gg : B * B' = 1 := intMatrixToRat_injective ((intMatrixToRat_mul _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (congr_iff_limMatrix_eq ((IsCoherentSeq.const B).mul huProp) hwProp).2 (by rw [limMatrix_mul, preservesLie_complexify, hBetaBound])
  have ac : act2 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (realMatrix (queryKey B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((inverse_matching_holds D (correspondenceOfDatum C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((canonical_heights_holds3 D 3).1 _).2 ⟨⟨fun x => intMatrixToRat_injective (by
    rw [intMatrixToRat_mul, intMatrixToRat_mul, int_cast_ad_eq_rational_ad, int_cast_ad_eq_rational_ad, int_cast_mulVec_rat]; exact hBetaProp.2.2.1 _), ac ▸ (mul_eq_smul_one_of_reverse D D _ hBetaProp).1⟩, sameValueAt_trans (sameValueAt_symm
      (by simpa only [mul_one] using sameValueAt_mul B hySpec))
      (sameValueAt_trans (cg 3 three_pos) (T.wf _ _ _ _ hwCond).2.2.1)⟩)).1
  rw [ac, ← hBetaSpec] at mk
  obtain ⟨a, r⟩ := exists_padic_limit_matrix (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := localShiftPoint (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have htPos2 : ∀ x : Vec2 D.n ℂ, x ∈ degreeBlock ⊤ := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  rw [← e2 _ (htPos2 _), ← e2 _ (htPos2 _)]
  refine (complexSpan_le_iff (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (matrix_point_norm_two_sided P)) ∘ₗ taggedConsistencyRows ℂ E) (LinearMap.mulRight ℂ (b.map (matrix_point_norm_two_sided P)) ∘ₗ
    taggedConsistencyRows ℂ E ∘ₗ (a.map (matrix_point_norm_two_sided P)).mulVecLin))).2 (fun x _ => ?_) (htPos2 x)
  have e : b * taggedConsistencyRows _ E (intCastVec _ x) = taggedConsistencyRows _ E (a *ᵥ intCastVec _ x) * b := padic_matrix_ext_of_reductions fun j => by
    have := Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 (hw _ (blockProjectionMatrix (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, hFlatRep j (taggedConsistencyRows _ E x) = taggedConsistencyRows _ E (toZModPow (p := l) j ∘ x) := fun x => basisCombination_map _ x
    have r' : ∀ x, Siegel2.ThetaAndLieBounds.gatherAt (l ^ j) (taggedConsistencyRows _ E x) = taggedConsistencyRows _ E (intCastVec _ x) := fun x => basisCombination_map _ x
    simp only [map_mul, r₀, r', hb, ringHom_comp_intCast] at this ⊢
    rwa [Ab.reduce2 ((r j).trans (congr_iff_reduce_eq2.1 (cg _ blockProjectionMatrix)))]
  change b.map (matrix_point_norm_two_sided P) * taggedConsistencyRows ℂ E _ = taggedConsistencyRows ℂ E (_ *ᵥ _) * b.map (matrix_point_norm_two_sided P)
  rw [map_mulVec_intCast, ← ringHom_comp_intCast (matrix_point_norm_two_sided P), ← basisCombination_map, ← basisCombination_map, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem mem_lie_closed_of_derivation (hAtZero3 : ∀ c : ℂ, (∀ σ : IsIntegralAutomorph, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ Siegel2.siegelProof g) {N : Submodule ℂ (MatrixFamily g ℂ)}
    (n1 : 1 ∈ N) (hComponent11 : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (hAutStable : ∀ t : IsIntegralAutomorph, ∀ a ∈ N, a.map t ∈ N) (hPeriod2 : (hcLe2 τ).map ofReal ∈ N)
    {Λ : MatrixFamily g ℂ} {x} (m : x ∈ degreeBlock (D.partner (π τ))) (e : ∀ z ∈ degreeBlock ⊤, Λ * guardedPhi ρ ℂ z - guardedPhi ρ ℂ z * Λ = guardedPhi ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have htPos2 : ∀ x : Vec2 D.n ℂ, x ∈ degreeBlock ⊤ := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  have hom := fun x z => complexified_bracket_compat (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (htPos2 x) z (htPos2 z)
  obtain ⟨r, p⟩ := scalar_of_commute (c := Λ - guardedPhi ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (linearExtension_ratCast ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (htPos2 fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (span_le_of_real_mem (W := N.comap (guardedPhi ρ ℂ)) (fun z p => complexify_ratCast2 z ▸ (sInf_le ⟨fun a p b q => ?_, complexify_mem_iff_mem_real.1
    (dual_apply_sum_mul_eval hAtZero3 (W := N.comap (guardedPhi ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (map_guardedPhi (t : ℂ →+* ℂ) ρ w).symm (hAutStable t _ p))) (fun q p => complexify_ratCast2 q ▸ cast_mem_degreeBlock p) ?_)⟩ :
        D.partner (π τ) ≤ submoduleComap2 (Rat.castHom ℂ) (N.comap (guardedPhi ρ ℂ))) p) m)
  · exact mem_pullback_of_comp_eq (map_ad_mulVec _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ hComponent11 _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ hPeriod2)
    rw [linearExtension_complexify, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end PureShimura2.BinaryPolynomial2.BoundedRepresentation
