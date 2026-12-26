/- Reading edition
Shows points in the hermitian domain fixed by an involution are exponentials of fixed
adjoint directions, involution data square to one, and conjugated fixed vectors commute
with block projections.
-/

import P.PureShimura.G.GaloisTwistedRepresentationLemmas
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.LieFrameReduction.S
open Matrix Complex PureShimura2.L PureShimura2.LT.M
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2)
open LT.A (IsIntegralAutomorph Place2)
open Top.U (padicVal hqMem3)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : TriBits} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ}
  {z : SquareMatrix m ℝ} {n : IsIntegralAutomorph → ℤ} {K : GaloisTraceDual E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : IsIntegralAutomorph → weights5 ι} {c : SquareMatrix m ℂ}

open NormedSpace in
theorem exists_fixed_log_of_involution {k : ℕ} {L : LieLattice2 k} {J y : Vec2 k ℝ} {t : SquareMatrix k ℝ} (hIndexJ : J ∈ periodPoints2 L) (hy : y ∈ hermitianDomain2 L J) (b : harm L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (cayley_param_bijection _ L J hIndexJ).2.2.2.2.2.1 y hy
  replace p : PureShimura2.L.weightAt L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [PureShimura2.L.weightAt, twistMatrix, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 hIndexJ) (p.sym hIndexJ)
  have k : ∀ x, t *ᵥ x = x → Commute t (twistMatrix L x) := fun x e => by
    have := b.twistMatrix s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.exists_lattice_matrix_factorization hIndexJ rfl, (ex_eq_exp_value c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, ad_injective hIndexJ (by rw [b.ad_mulVec_eq_conj s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem involution_sq_eq_one (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ) {U t} (A : firstCoordsSubmodule ρ (totalVariationDistance U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => ratVector_eq_of_rho_eq R (by
  rw [← mulVec_mulVec, ← complexCast_mulVec_ratVector, ← complexCast_mulVec_ratVector, one_mulVec, ← mul_one (ρ _), ← reflection_mul_self U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, reflection_mul_self,
    one_mul])
theorem galois_conj_commutes_blockProjection {U t x} (A : firstCoordsSubmodule ρ (totalVariationDistance U) t) (e : hMem8 t *ᵥ x = x) (σ : IsIntegralAutomorph) : ρ (σ ∘ x) * blockProjectionMatrix U = blockProjectionMatrix U * ρ (σ ∘ x) :=
  commute_tvd_iff_commute_projection.1 (by rw [← A, ← galois_comp_ratMatrix_mulVec, e])
open NormedSpace in
theorem derive_paired_subspace_bound : ProjectorTraceCompatibility := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M monoData U t e N N' lv A iso isoData r cp slotDegree tr => by
  obtain ⟨K, γ, α, δ, k⟩ := codeBit_closed M
  have R := M.hControl5.1
  have q := intertwines_blockProjection r
  have s := involution_sq_eq_one R A
  obtain ⟨e1, e2, hERel⟩ := k.rational_projector_properties r
  have fx : ∀ x, hMem8 t *ᵥ x = x → complexRho ϱ x * hMem8 e = hMem8 e * complexRho ϱ x := fun x u => k.f.ext ((k.realMatrix x).mul q) (q.mul (k.realMatrix x)) fun σ => by
    simpa only [map_mul, galoisMatrix_blockProjection] using! congrArg (matrixRingEquiv σ) (galois_conj_commutes_blockProjection A u σ.symm)
  refine ⟨⟨e1, e2, hERel, fun x => ⟨fun u => complexMatrix_injective ?_, fun u => ratVector_eq_of_rho_eq R ?_⟩⟩, fun c u v => complexMatrix_injective ?_, fun y hy ty => ?_⟩
  · rw [complexMatrix_mul, complexMatrix_mul, complexCast_linear_combination, fx _ (by rw [complexCast_mulVec_ratVector, u])]
  · have : ρ (padicVal ℂ x) * blockProjectionMatrix U = blockProjectionMatrix U * ρ (padicVal ℂ x) :=
      k.f.inj ((k.realMatrix (padicVal ℂ x)).mul q) (q.mul (k.realMatrix (padicVal ℂ x))) (by rw [← complexCast_linear_combination, ← complexMatrix_mul, u, complexMatrix_mul]) (.refl ℂ)
    rw [← complexCast_mulVec_ratVector, ← mul_one (ρ _), ← reflection_mul_self U, ← mul_assoc, A, ← commute_tvd_iff_commute_projection.2 this, mul_assoc, reflection_mul_self, mul_one]
  · obtain ⟨X, w⟩ := k.countable_algebraicClosure_rat (c := hMem8 c) (by rw [← complexMatrix_mul, u, complexMatrix_mul])
    have w' := Q.embed2 (w (.refl ℂ))
    rw [complexMatrix_mul, complexMatrix_mul]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← galoisMatrix_blockProjection σ U, matrix_map_eq_galoisMatrix, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (padicVal ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← complexCast_mulVec_ratVector, ratToComplex_single]
      refine Eq.trans ?_ (eq_sum_single (ρ ∘ₗ (hMem8 (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, complexCast_add, show hMem8 (1 : SquareMatrix D.n ℚ) = 1 from Top.U.castMatrix_one4, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← reflection_mul_self U, ← mul_assoc, A, ← commute_tvd_iff_commute_projection.2 b, mul_assoc, reflection_mul_self, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.realMatrix (padicVal ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← complexCast_linear_combination, ← complexMatrix_mul, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), complexMatrix_mul]) (.refl ℂ) :)
  have hIndexJ : J ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : harm D.L (realSquareMatrix t) := Top.U.IsAdjointIntertwiner.splitting_map ℝ iso.2.2.1
  obtain ⟨Y, hYMem, rfl⟩ := exists_fixed_log_of_involution hIndexJ ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.castMatrix_mul6 t t).symm.trans (s ▸ Top.U.castMatrix_one4)) isoData ty
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix m ℝ, ∀ x, ∑ l, x l • realSquareMatrix (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => realSquareMatrix (ϱ l), fun _ => rfl⟩
  have p : ∀ x, local_rules (φ x) = complexRho ϱ (permutationTags x) := fun x => by rw [← hφ, localRules_sum_eq_complexRho]
  have hCommFixed : ∀ x, reindexRat t x = x → φ x * realSquareMatrix e = realSquareMatrix e * φ x := fun x u => localRules_injective (by
    rw [map_mul, map_mul, p, realToComplex_realCast, fx _ (by rw [← permutationTags_map, u])])
  have g1 := exp_conj_mulVec_of_intertwines φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => localRules_injective (by
    rw [map_sub, map_mul, map_mul, p, p, p, complexify_mulVec2, ← ad_complexify, k.complexRho_ad])
  have g2 := intertwine_exp (hCommFixed Y hYMem).symm
  obtain ⟨w, exists_imaginary_scalar_relation⟩ := k.exists_imaginary_scalar_relation
  have hCommY := intertwine_exp (localRules_injective (by rw [map_mul, map_mul, p, k.commute_of_scalar_relation exists_imaginary_scalar_relation (k.realMatrix _)]) : z * φ Y = φ Y * z)
  have hCommNegY := intertwine_exp (localRules_injective (by rw [map_mul, map_mul, localRules_transpose, map_neg, p, realToComplex_realCast, transpose_neg, neg_mul,
    eq_neg_of_add_eq_zero_right (k.fiberPerm _)]) : realSquareMatrix ψ * φ Y = (-φ Y)ᵀ * realSquareMatrix ψ)
  have hAdY := exp_mul_exp_neg (φ Y)
  have hYTrans := intertwine_exp ((ht Y).trans (by rw [hYMem]))
  have hAdLY := exp_mul_exp_neg (ad D.L ℝ Y)
  have hExpY := exp_ad_intertwines_ad (L := D.L) Y
  rw [exp_transpose] at hCommNegY
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 hCommY hCommNegY hAdY hYTrans hAdLY hExpY
  have hInvMulOne := mul_eq_one_comm.1 hAdY
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - hAdY * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * hAdY
  have ge : realSquareMatrix e * g' = g' * realSquareMatrix e := by linear_combination (norm := noncomm_ring) g' * realSquareMatrix e * hAdY - hInvMulOne * realSquareMatrix e * g' - g' * g2 * g'
  have j : matrix_point_norm_two_sided ϱ z (G *ᵥ J) = g * matrix_point_norm_two_sided ϱ z J * g' := by
    rw [matrix_point_norm_two_sided, matrix_point_norm_two_sided, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← hCommY, mul_assoc z, hAdY, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * realSquareMatrix e = g * (Z ^ 2 * realSquareMatrix e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * hInvMulOne * Z * g' * realSquareMatrix e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show matrix_point_norm_two_sided ϱ z J ^ 2 * realSquareMatrix e = -realSquareMatrix e from localRules_injective (by
      rw [map_mul, map_neg, pow_two, map_mul, realToComplex_realCast]
      refine k.f.ext ((k.evalMatrix.mul k.evalMatrix).mul q) q.neg2 fun σ => ?_
      simp only [degree4, blockProjectionMatrix, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases slotDegree σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, hAdY, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, hCommNegY, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := transpose_mul_form_mul (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.evalMatrix .one2
    simp only [transpose_one, one_mul, degree4, ← diagonal_smul, diagonal_mul_diagonal, ← k.hOrderAux, ← realToComplex_realCast, ← map_mul local_rules] at b
    refine k.f.galoisForm_posDef b (fun d => v0 (by rw [← one_mulVec v, ← hAdY, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (realSquareMatrix e *ᵥ g' *ᵥ v) = _ from complexify_mulVec2 _ _, mulVec_mulVec,
      show (realSquareMatrix e).map ofReal = _ from realToComplex_realCast e, q, ← mulVec_mulVec, blockProjectionMatrix, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases slotDegree σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ reindexRat t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 hAdLY
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [hExpY.monoElt, mulVec_mulVec x G, hAdLY, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, hIndexJ.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show realSquareMatrix t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (realSquareMatrix t), hYTrans, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, hInvMulOne, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * hInvMulOne * φ v * g', trace_mul_cycle, hInvMulOne, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← realToComplex_trace, ← realToComplex_trace, pow_two, map_mul, map_mul, p, realToComplex_realCast, k.f.trace (((k.realMatrix _).mul (k.realMatrix _)).mul q),
    k.f.trace ((k.realMatrix _).mul (k.realMatrix _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.level2 σ _ (R.ran (σ.symm ∘ permutationTags v)) (fun p q d => ?_) (galois_conj_commutes_blockProjection A (by rw [← permutationTags_map, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← galoisMatrix_trace, galoisMatrix_blockProjection] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ permutationTags x) p q) v2
  rw [show σ.symm ∘ permutationTags (-v) = -(σ.symm ∘ permutationTags v) from funext fun _ => by simp [permutationTags]] at b
  simp only [complexify_mulVec2, ← ad_complexify, comp_ad_mulVec, R.third_joint_of_generation_and_bounds, degree4, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ permutationTags v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end PureShimura2.LieFrameReduction.S
