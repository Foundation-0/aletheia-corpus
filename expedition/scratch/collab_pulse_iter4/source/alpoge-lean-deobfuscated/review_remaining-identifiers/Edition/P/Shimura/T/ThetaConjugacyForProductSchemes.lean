/- Reading edition
Uses coordinate selection matrices and compatible lifts of conjugacy witnesses on product
factors to establish the scheme conjugation compatibility statement.
-/

import P.Shimura.P.ProjectiveThetaProductConjugacy
import P.PureShimura.I.IntegerCastAdjointCompatibility
import P.PureShimura.E.ExponentialOrbitDescriptions
import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura3.ThetaConjugacy
open PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.SubmoduleModel PureShimura2.L PureShimura2.Datum2 Matrix Module
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated)
variable {D D' E : Datum2} {σ : ℂ ≃+* ℂ} {T : GaloisCorrespondence2 D} {T' : GaloisCorrespondence2 D'} {P : GaloisCorrespondence2 E}

theorem exists_intertwining_conjugate_hom (y : AuxiliaryConstructionInputs) {α : weights5 D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, realMatrix α *ᵥ z = x) (hSurj11 : Function.Surjective α.mulVecLin) (m : T.GaloisCompatibleData σ p p' u)
    (m' : T'.GaloisCompatibleData σ (realMatrix α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ smooth_hypersurfaces_result v * ratMatrixToAlgebra α = ratMatrixToAlgebra β * smooth_hypersurfaces_result u ∧ q = realMatrix β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.exists_iterated_contraction D).1
  have hd : ∀ a ∈ D.lieCenter U, ∀ x ∈ D'.X, IsKilledByAd D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact operator_model_map_hom h.1 ((c' a).1 p z s)
  obtain ⟨β, embHom, rk, li, -, z, r⟩ := exists_transported_adjoint_intertwiner y.m0 y.pair_matching_compatibility DomainOrbitGeometry.reduction_holds y.graph pa h m m' c c' t fun a p => ⟨_, share_channel_self_of_annihilated m' (hd a p)⟩
  obtain ⟨-, a', -, hLeftWitness, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, hRightWitness, -⟩ := T'.wf _ _ _ _ m'
  have hBetaSurjective : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 hSurj11, finrank_top])))
  have e : q = realMatrix β *ᵥ p' := sub_eq_zero.1 (eq_zero_of_ad_eq_zero D'.mem (matrix_ext_of_dot_mul_vec fun s x => by
    rw [show _ *ᵥ x = 0 from ad_mulVec_mem_of_generators (W := ⊥) (fun x _ => ?_) x mem_realSpan_top, zero_mulVec]
    obtain ⟨x, rfl⟩ := hBetaSurjective x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := ratVecEmbed_injective (by
      rw [← (transports_iff_limMatrix hRightWitness).1 (share_channel_self_of_annihilated m' (hd b n)), ← ratEmbed_mulVec, mulVec_mulVec, (ratCongr_iff_limMatrix_intertwines hLeftWitness hRightWitness).1 li, ← mulVec_mulVec,
        (transports_iff_limMatrix hLeftWitness).1 (share_channel_self_of_annihilated m ((c' b).1 n)), ratEmbed_mulVec])
    rw [mulVecLin_apply, mulVec_add, ratCast_add, mulVec_add, show _ *ᵥ countable_algebraicClosure_rat _ = 0 from z a p, ad_sub,
      sub_mulVec, show _ *ᵥ countable_algebraicClosure_rat _ = 0 from operator_model_map_hom embHom ((c' b).1 n p' a'), ← g, show _ *ᵥ countable_algebraicClosure_rat _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (ratCongr_iff_limMatrix_intertwines hLeftWitness hRightWitness).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem matrix_ext_of_mulVec_eq {A B : weights5 m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def selectionMatrix : weights5 m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem selection_matrix_mulVec (φ : ℚ →+* S) (z : Vec2 n S) : (selectionMatrix f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [selectionMatrix, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem consequence_of_common_and_shared (y : AuxiliaryConstructionInputs) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (hSurj11 : ∀ x : Vec2 D.n ℚ, ∃ z, z ∘ f = x) (m : P.GaloisCompatibleData σ p p' u)
    (m' : T.GaloisCompatibleData σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, smooth_hypersurfaces_result v *ᵥ (z ∘ f) = ratMatrixToAlgebra β *ᵥ smooth_hypersurfaces_result u *ᵥ z) ∧ q = realMatrix β *ᵥ p' := by
  have e1 : ∀ z, selectionMatrix f *ᵥ z = z ∘ f := selection_matrix_mulVec f (RingHom.id ℚ)
  have e2 : ∀ z, realMatrix (selectionMatrix f) *ᵥ z = z ∘ f := selection_matrix_mulVec f (Rat.castHom ℝ)
  have hMulVecComp : ∀ z, ratMatrixToAlgebra (selectionMatrix f) *ᵥ z = z ∘ f := selection_matrix_mulVec f (algebraMap ℚ firstCoordsSubmodule)
  obtain ⟨β, a, b, c⟩ := exists_intertwining_conjugate_hom y (α := selectionMatrix f) pa ⟨fun x => matrix_ext_of_mulVec_eq fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (hSurj11 x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← hMulVecComp, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem combined_vector_comp_inl {α : Type} (x : Vec2 D.n α) (x' : Vec2 D'.n α) : (prob e x x' ∘ fun a => e (.inl a)) = x := funext baseChangePointMap_inl
theorem combined_vector_comp_inr {α : Type} (x : Vec2 D.n α) (x' : Vec2 D'.n α) : (prob e x x' ∘ fun a => e (.inr a)) = x' := funext baseChangePointMap_inr
theorem exists_matrix_for_paired_mul_vec (A : weights5 D.n E.n ℚ) (B : weights5 D'.n E.n ℚ) : ∃ C : SquareMatrix E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = prob e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (prob e (R := Vec2 E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (prob e (R := Vec2 E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : Vec2 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (baseChangePointMap_inl a)).trans (baseChangePointMap_inl (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : Vec2 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (baseChangePointMap_inr a)).trans (baseChangePointMap_inr (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem abelianProd (y : AuxiliaryConstructionInputs) (h : IsProductDatum e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.GaloisCompatibleData σ a a' v)
    (m' : T'.GaloisCompatibleData σ b b' v') (n : P.GaloisCompatibleData σ (prob e a b) z u) : ∃ w, P.GaloisCompatibleData σ (prob e a b) (prob e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have hRightWellFormed := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := consequence_of_common_and_shared y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := exists_paired_vector e x
      obtain ⟨c', d', rfl⟩ := exists_paired_vector e z
      rw [h.1, block_diagonal_mulVec_pair, combined_vector_comp_inl, combined_vector_comp_inl, combined_vector_comp_inl]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := exists_paired_vector e z
      rw [combined_vector_comp_inl]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, hRightWellFormed⟩, combined_vector_comp_inl _ _⟩) (fun x => ⟨_, combined_vector_comp_inl x 0⟩) n
    ((combined_vector_comp_inl a b).symm ▸ m)
  obtain ⟨β₂, h2, hBetaRight, e2⟩ := consequence_of_common_and_shared y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := exists_paired_vector e x
      obtain ⟨c', d', rfl⟩ := exists_paired_vector e z
      rw [h.1, block_diagonal_mulVec_pair, combined_vector_comp_inr, combined_vector_comp_inr, combined_vector_comp_inr]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := exists_paired_vector e z
      rw [combined_vector_comp_inr]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, combined_vector_comp_inr _ _⟩) (fun x => ⟨_, combined_vector_comp_inr 0 x⟩) n
    ((combined_vector_comp_inr a b).symm ▸ m')
  obtain ⟨β, st⟩ := exists_matrix_for_paired_mul_vec (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = prob e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, realMatrix β *ᵥ z = prob e (realMatrix β₁ *ᵥ z) (realMatrix β₂ *ᵥ z) := st ℝ _
  have hBetaMulVec : ∀ z, ratMatrixToAlgebra β *ᵥ z = prob e (ratMatrixToAlgebra β₁ *ᵥ z) (ratMatrixToAlgebra β₂ *ᵥ z) := st firstCoordsSubmodule _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, hLeftSequence, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', hRightSequence, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have hProductSequence : ∀ {v : ℕ → SquareMatrix D.n ℤ} {v' : ℕ → SquareMatrix D'.n ℤ}, IsCoherentSeq v → IsCoherentSeq v' → IsCoherentSeq fun N => shiftedVertexProduct e (v N) (v' N) :=
    fun c c' N N' p d => block_diag_congr_iff.2 ⟨c N N' p d, c' N N' p d⟩
  have k : shiftedVertexProduct e (smooth_hypersurfaces_result v) (smooth_hypersurfaces_result v') = ratMatrixToAlgebra β * smooth_hypersurfaces_result u := matrix_ext_of_mulVec_eq fun z => by
    obtain ⟨c, d, rfl⟩ := exists_paired_vector e z
    rw [block_diagonal_mulVec_pair, ← mulVec_mulVec, hBetaMulVec, ← l1, ← hBetaRight, combined_vector_comp_inl, combined_vector_comp_inr]
  have hProductEqBeta : smooth_hypersurfaces_result (fun N => shiftedVertexProduct e (v N) (v' N) * u' N) = ratMatrixToAlgebra β := by rw [limMatrix_mul, seq_block_diag_comm, k, mul_assoc, w.i, mul_one]
  have hBetaMulEqOne : ratMatrixToAlgebra β * smooth_hypersurfaces_result (fun N => u N * shiftedVertexProduct e (s N) (s' N)) = 1 := by
    rw [limMatrix_mul, ← mul_assoc, ← k, seq_block_diag_comm, block_diag_mul, hLeftSequence.i, hRightSequence.i, block_diag_one]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => ratVecEmbed_injective (by
    rw [← one_mulVec (auxWidth c), ← one_mulVec (auxWidth d), ← mul_eq_one_comm.1 hBetaMulEqOne, ← mulVec_mulVec, ← mulVec_mulVec, ratEmbed_mulVec, ratEmbed_mulVec, f])
  have c1 := (hProductSequence hLeftSequence.c hRightSequence.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := exists_int_of_limMatrix_eq_rat c1 hProductEqBeta
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := exists_int_of_limMatrix_eq_rat (w.c.mul (hProductSequence hLeftSequence.symm.c hRightSequence.symm.c)) (β := β') (by
    rw [← one_mul (smooth_hypersurfaces_result _), ← ratEmbed_one, ← i, ratEmbed_mul, mul_assoc, hBetaMulEqOne, mul_one])
  have i' : C * B = 1 := intMatrixToRat_injective (by rw [intMatrixToRat_mul, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : IntGL E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have embHom : E.Hom E (queryKey B) := ⟨fun x => matrix_ext_of_mulVec_eq fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, block_diagonal_mulVec_pair, hom_ad_mul_vec h1.1, hom_ad_mul_vec h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have hGammaEqMulVec : act2 γ = (realMatrix (queryKey B)).mulVec := (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ).symm
  have g : γ ∈ E.level2 3 := Subgroup.subset_closure ⟨⟨fun x => intMatrixToRat_injective (by
      rw [intMatrixToRat_mul, intMatrixToRat_mul, int_cast_ad_eq_rational_ad, int_cast_ad_eq_rational_ad, int_cast_mulVec_rat]; exact embHom.1 _), by
      rw [hGammaEqMulVec]; exact (mul_eq_smul_one_of_reverse E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, embHom⟩).1⟩,
    sameValueAt_trans (sameValueAt_symm ((congr_iff_limMatrix_eq c1 (IsCoherentSeq.const B)).2 (hProductEqBeta.trans (preservesLie_complexify B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : SquareMatrix E.n ℤ)]
      exact sameValueAt_mul2 (block_diag_congr_one (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [hGammaEqMulVec, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open Siegel2.CongruenceAndGaloisLifting in
theorem exists_conjugacy_trivial_mod_three (G : MixedShimura2.GeometricAndArithmeticHypotheses) {g M c 𝒯} (hg : MixedShimura2.Good g M c 𝒯) (base_ad_cube_mul_vec : 3 ∣ M) (hσ : σ (Siegel2.seq2 M) = Siegel2.seq2 M) {τ τ' : CoordinateFamily g}
    (h : GaloisRelated (Siegel2.siegelProof g) (Siegel2.thetaConstantAtLevel M) σ τ τ') : ∃ v, Siegel2.GaloisCompatibleData σ τ τ' v ∧ Siegel2.CongruentMod 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.is_galois_of_algebraic_alg_closed σ τ h.1
  have M0 := hg.grading_rep.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : Siegel2.CongruentMod (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, hKappa, V⟩ := m.val
  have p : NonzeroScalarProportional (Siegel2.thetaConstantAtLevel M t) fun i => σ (Siegel2.thetaConstantAtLevel M τ i) := ⟨κ, hKappa, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [theta_eq_of_congr_two_mul_level_sq G.f.hDegreeBound13 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (projectively_equivalent_trans p h.2.2)
  obtain ⟨ε, c1, c2⟩ := exists_congr_one_same_action G.f.hLTwo γ (hg.base.hLiftCongr γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (base_ad_cube_mul_vec.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ galois_transport_postcompose G.galois_composition_and_level_four m ε (.inl (matrix_congr_of_dvd (hg.grading_rep.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : Siegel2.MatrixFamily g ℤ)]
  exact congrMod_mul (matrix_congr_of_dvd (base_ad_cube_mul_vec.mul_left 2) c1) (matrix_congr_trans (m.action_entry_compatible 3 _ h2 d3) (matrix_congr_of_dvd d3 c))

theorem scheme_conjugation_compatibility (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (S : Scheme2) : SchemeConjugationCompatibility S := by
  refine fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (a.b.frobBase g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 base_ad_cube_mul_vec B => ?_
  obtain ⟨baseWitness, al⟩ := (S.C B.D).base M M0 base_ad_cube_mul_vec
  obtain ⟨scalar, z0, hScaledIntegral⟩ := exists_algebraic_fixing_pair (MixedShimura2.mem_algebraic_numbers_iff.1 (MixedShimura2.exp_inv_two_sq_mem_algebraic_numbers M0)) al
  obtain ⟨ζ, z, f⟩ := exists_algebraic_fixing_pair z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := hScaledIntegral σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.hThetaSum g r M M0 hg.is_galois_of_algebraic_alg_closed σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 base_ad_cube_mul_vec s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := product_theta_conjugacy 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := proportional_factors_of_product (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.discriminant_ne_zero_of_adjoint h.2.1.1) (baseWitness.model.ne _ h.2.1.2)
    (projectively_equivalent_trans (projectively_equivalent_symm c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, hDelta, e'⟩ := (baseWitness.sep p c2.2.1 _ h.2.1.2).1 h2
  have hTauCoords : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 T) = fun k => MixedShimura2.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have hTauEq : MixedShimura2.tau2 w = MixedShimura2.tau2 T := by
    rw [(((a.l.hMatrixInput g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul]
  obtain ⟨v, m1, hVRelation⟩ := exists_conjugacy_trivial_mod_three a.G hg base_ad_cube_mul_vec s1 (τ := MixedShimura2.tau2 x.1) (τ' := MixedShimura2.tau2 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine projectively_equivalent_trans (y := Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 T)) ?_ ?_
    · rw [hTauCoords _ hx.1, hTauCoords _ c1.2.1]; exact proportional_comp _ c1.2.2
    · rw [← hTauEq, hTauCoords _ g2.1, hTauCoords _ h.2.1.1, e]; exact proportional_comp _ ((((a.b.hMLeB2 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨auxWitness, t1, t2⟩ := y.theta_values_galois_transform g _ _ _ B.sum_single_mul_eq
  obtain ⟨u1, hUCondition, -⟩ := t2 σ _ _ v m1 hVRelation
  obtain ⟨z', hZCondition, hZRelation, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.flipFirstBlock x) (paired_point_mem_domain hx)
  have hDeltaCondition := ((y.m0 _ (correspondenceOfDatum (S.C B.D)) σ _ _ u m).2.2.1 δ (roundedWeight_le_scaled base_ad_cube_mul_vec hDelta)).1
  rw [← e'] at hDeltaCondition
  exact abelianProd y B.levelPowerOperator_prod (P := correspondenceOfDatum (S.C B.E)) (y.hOrderAux g _ _ _ B.sum_single_mul_eq auxWitness t1 _ _) (y.pc _ _ _ (S.C B.D)) hUCondition hDeltaCondition hZRelation
end MixedShimura3.ThetaConjugacy
