/- Reading edition
Studies Galois conjugates of a one-parameter torus element built from adjoint projectors,
proving commutation, rationality of Galois products and height bounds for the resulting
rational matrices.
-/

import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.M.MatrixExponentialValuationEigenspaces
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.PureShimura.S.SpecialPointStabilizerConstruction
import P.PureShimura.L.LocalOrbitParametrizationByExponential

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.PolynomialChartFunctions
open PureShimura2 PureShimura2.H PureShimura2.L PureShimura2.H.SpecialPointTorsion Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : Datum2} {y : Vec2 D.n ℝ} {a : ℂ} {M M' N : SquareMatrix D.n ℂ}

theorem map_matrix_smul2 (σ : ℂ ≃+* ℂ) (a : ℂ) (M : SquareMatrix D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : SquareMatrix D.n ℂ := ad D.L ℂ (σ ∘ permutationTags y)
theorem mapMatrix_ad_eq_smul_J (σ : ℂ ≃+* ℂ) : σ.mapMatrix (iSmulAd D.L (permutationTags y)) = σ I • J D y σ :=
  (map_matrix_smul2 σ _ _).trans (congrArg (σ I • ·) (ad_map_ringHom σ.toRingHom (permutationTags y)))
theorem IsLowFixingSymplectic (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.bracket2 y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [upperProj_eq, pm_eq_lowerProj, negProj, posProj, map_matrix_smul2, map_sub, map_add, map_mul, mapMatrix_ad_eq_smul_J, map_inv₀, map_ofNat, and_self]
theorem map_segmentProfile (σ : ℂ ≃+* ℂ) : (segmentProfile D y a).map σ = σ a • σ.mapMatrix (D.bracket2 y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.bracket2 y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [segmentProfile, map_matrix_smul2, map_sub, map_add, map_one, map_inv₀]
theorem commute_projectors_of_commute_J {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.bracket2 y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(IsLowFixingSymplectic σ).1, (IsLowFixingSymplectic σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem perm_apply_eq_of_fixes_torsion {x : Vec2 D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [map_segmentProfile, (IsLowFixingSymplectic σ).1, (IsLowFixingSymplectic σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def ExponentVector (M : SquareMatrix D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem ExponentVector.genericFiberMap (h : ExponentVector D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ commute_exp_right (p N k)
variable (c : D.IsSpecialPoint y)
include c
theorem J_commute (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := ad_bracket_eq_commutator (L := D.L) (permutationTags y) (σ.trans τ.symm ∘ permutationTags y)
  rw [show ad D.L ℂ (permutationTags y) *ᵥ _ = 0 from complexAdjoint_kills_conjugates c _, ad_zero] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [ad_map_ringHom, ad_map_ringHom, show τ.toRingHom ∘ σ.trans τ.symm ∘ permutationTags y = σ ∘ permutationTags y from funext fun _ => τ.apply_symm_apply _] at this
theorem conjugate_action_on_projectors (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : ExponentVector D y ((segmentProfile D y a).map σ) ∧
    (segmentProfile D y a).map σ * σ.mapMatrix (D.bracket2 y) = σ a • σ.mapMatrix (D.bracket2 y) ∧
    (segmentProfile D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (segmentProfile D y a).map σ *
      (1 - σ.mapMatrix (D.bracket2 y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.bracket2 y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (tripotent_of_mem_period (connectedComponentIn_subset _ _ c.1) : IsNilpotentCube D.L (permutationTags y))
  rw [map_mul, map_mul, mapMatrix_ad_eq_smul_J] at h
  obtain ⟨e1, e2, e3, hE2⟩ := ResidueVector h (IsLowFixingSymplectic σ).1 (IsLowFixingSymplectic σ).2 ((map_ne_zero σ).2 a0)
  rw [map_segmentProfile, ← hE2]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ permutationTags y, fun N k => by rw [ad_smul, ad_smul]; exact ((k σ).smul_right _).smul_right _,
    by rw [ad_smul, ad_smul]; rfl⟩, e1, e2, e3⟩
theorem ExponentVector.commute3 (h : ExponentVector D y M) (h' : ExponentVector D y M') : Commute M M' := h'.genericFiberMap fun σ => (h.genericFiberMap (J_commute c σ)).symm
theorem prod_conjugates_mem (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : ExponentVector D y (l.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod :=
  List.prod_induction (ExponentVector D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => ad_add Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', ad_add, exp_add_of_commute _ _ (p' _ fun σ => (p _ (J_commute c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [ad_zero]; exact .zero_right _, by rw [ad_zero, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (conjugate_action_on_projectors c a0 σ).1)
theorem ExponentVector.exists_lattice_matrix_factorization (h : ExponentVector D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := ad_map_ringHom (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.LocalExponentialSurjectivity.map_ofReal_exp, ← ad_complexify, show permutationTags (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    ad_add, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← exp_map_conj_eq, ← e, r]
  have := (p _ (J_commute c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, ad_map_ringHom, ad_map_ringHom, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ permutationTags y = σ ∘ permutationTags y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => mem_eigenspace_sum_of_valuation_eq rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := commute_projectors_of_commute_J ((prod_conjugates_mem c a0 l).genericFiberMap (J_commute c σ))
    obtain ⟨-, e1, e2, e3⟩ := conjugate_action_on_projectors c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (mulVec_mem_eigenvalue_span_mul (π := 1) p e1 (by rw [v, map_one]) ih x) (mulVec_mem_eigenvalue_span_mul q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (mulVec_mem_eigenvalue_span_mul (((Commute.one_left _).sub_left p).sub_left q) e3 rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem embed2 {K : ComplexSubfield} [FiniteDimensional ℚ K] [IsGalois ℚ K] (hIMem7 : I ∈ K) (hyMem19 : ∀ i, permutationTags y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (routing_lower_bound : ∀ τ, τ ∈ l) (haAux7 : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : SquareMatrix D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod := by
  let ι : SquareMatrix D.n K →+* SquareMatrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have hRangeSmul : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have hAdMemRange : D.complexAdjoint y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, hyMem19 i⟩, ad_map_ringHom _ _⟩
  have hInvTwoMem : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.bracket2 y ∈ ι.range := neg_mem (hRangeSmul _ hInvTwoMem _ (add_mem (hRangeSmul _ hIMem7 _ hAdMemRange) (pow_mem hAdMemRange 2)))
  have r2 : D.pm y ∈ ι.range := hRangeSmul _ hInvTwoMem _ (sub_mem (hRangeSmul _ hIMem7 _ hAdMemRange) (pow_mem hAdMemRange 2))
  obtain ⟨m, hm⟩ : segmentProfile D y a ∈ ι.range := add_mem (add_mem (hRangeSmul _ haAux7 _ r1) (hRangeSmul _ (inv_mem haAux7) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (segmentProfile D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (conjugate_action_on_projectors c a0 _).1.commute3 c (conjugate_action_on_projectors c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (routing_lower_bound τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, routing_lower_bound _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem hProd5 (idealUnit : Siegel2.F.domainAutomorphismProperties) (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) {K : ComplexSubfield} [FiniteDimensional ℚ K] [IsGalois ℚ K] (hIMem7 : I ∈ K) (hyMem19 : ∀ i, permutationTags y i ∈ K)
    {O : ValuationSubring ℂ} (haAux7 : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : SquareMatrix D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ FormAlgebra D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (idealUnit K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, routing_lower_bound⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := embed2 c hIMem7 hyMem19 hs l1 routing_lower_bound (inv_mem haAux7) i0
  obtain ⟨g', e'⟩ := embed2 c hIMem7 hyMem19 hs l1 routing_lower_bound haAux7 a0
  have mm : ∀ u w : SquareMatrix D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', heightSubmodule.SpecialPointStabilizer.finite_generic_specializations (fun σ τ => (conjugate_action_on_projectors c a0 σ).1.commute3 c (conjugate_action_on_projectors c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (scaledProfile_isAut_inverse c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have hProdOne : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : scaleFactor5.ratMatrixToComplex D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : Vec2 D.n ℝ, (∀ σ, J D y σ *ᵥ permutationTags x = 0) → W.reindexRat (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show permutationTags (W.reindexRat (g * g) x) = permutationTags x from (complexify_mulVec2 _ x).trans ((congrArg (· *ᵥ permutationTags x) q).trans
      (by rw [← mulVec_mulVec, e, perm_apply_eq_of_fixes_torsion h, perm_apply_eq_of_fixes_torsion h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (ExponentVector D y) e).mpr (prod_conjugates_mem c i0 _)).exists_lattice_matrix_factorization c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.realSquareMatrix (g * g) ∈ W.FrameworkConditions D := by
    rw [show W.realSquareMatrix (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have hGpPart := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv hProdOne,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 hProdOne))).trans (Fintype.card_fin _), rfl, LinearGroup.SpecialPointFixing.isHom_intMatrixToReal (Rat.castHom ℝ) hGpPart.1.2,
      hGpPart.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (countable_algebraicClosure_rat z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (permutationTags y)) (permutationTags (countable_algebraicClosure_rat z)) j
    rw [show (ad D.L ℂ (permutationTags y)).map σ.toRingHom = J D y σ from ad_map_ringHom σ.toRingHom _, show σ.toRingHom ∘ permutationTags (countable_algebraicClosure_rat z) = permutationTags (countable_algebraicClosure_rat z) from
      funext fun k => by simp [permutationTags, countable_algebraicClosure_rat], ad_complexify, ← complexify_mulVec2, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 (complexAdjoint_kills_conjugates c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine eigenspace_sum_le_square ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact mulVec_mem_eigenvalue_span_mul (commute_projectors_of_commute_J (σ := .refl ℂ) ((prod_conjugates_mem c i0 _).genericFiberMap (J_commute c _))).2 (conjugate_action_on_projectors c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open AlgebraicHeight K.everyAtom
variable {R m : ℕ} {z w : ℂ}
theorem sq_add_three_le_ack (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (ack_iterate_le R)
theorem factorial_le_ack (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (ack_iterate_le R))
theorem pow_le_of_base_and_exponent_le {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (ack_iterate_le R)
theorem ratio_scalar_descends (b : ScaleAtLeast65536 R) (e : A 1 R = m) {t : ℤ} (h : flagWeightsSatisfy R z) (h' : flagWeightsSatisfy R w) (l : |t| ≤ R) : flagWeightsSatisfy m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  alg_bound_mono (bounded_add4 (alg_bound_mono h (ground_le_iterated_scale 4 R)) (bounded_mul6 (of_int_cast_abs_le l (one_le_two.trans o)) h' o) (o.trans (ground_le_iterated_scale 4 R)))
    ((iterate_le_A_one_of_large (k := 8) b).trans_eq e)
theorem factorial_bound_of_height_bound (b : ScaleAtLeast65536 R) (h : flagWeightsSatisfy R z) : diagonalEqualizer R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (algebraic_height_properties R z h).2.2.2.2.1, fun σ =>
  (algebraic_height_properties R _ ((algebraic_height_properties R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem height_bound_imaginary_unit (b : ScaleAtLeast65536 R) : flagWeightsSatisfy R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem coord_bounded_of_bounded_real (h : hasBoundedCoords ℝ R y) (i) : flagWeightsSatisfy R (permutationTags y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : isBoundedDatum D R) (h : hasBoundedCoords ℝ R y) (k : flagWeightsSatisfy R a) {g : SquareMatrix D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod) : ReducedFourVertexData (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : EntrywiseScaledBound2 R.factorial (1 + 1 + 1) (ad D.L ℂ (permutationTags y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .sum2 ((Fintype.card_fin _).trans_le n') fun k => (factorial_bound_of_height_bound b (coord_bounded_of_bounded_real h k)).mul (factorial_bound_of_height_bound b (of_int_cast_abs_le (s.2.1.2 k i j) (by omega)))
  have h1 : EntrywiseScaledBound2 R.factorial 4 (iSmulAd D.L (permutationTags y)) := (EntrywiseScaledBound2.smul (factorial_bound_of_height_bound b (height_bound_imaginary_unit b)) h0 :)
  have h2 := factorial_bound_of_height_bound b (algebraic_height_properties R _ (of_int_cast_abs_le (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : EntrywiseScaledBound2 R.factorial 15 (D.bracket2 y) := by rw [upperProj_eq]; exact (EntrywiseScaledBound2.smul h2 ((h1.mul n' h1).sub2 o h1) :)
  have q : EntrywiseScaledBound2 R.factorial 15 (D.pm y) := by rw [pm_eq_lowerProj]; exact (EntrywiseScaledBound2.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : EntrywiseScaledBound2 R.factorial 66 (segmentProfile D y a) := (((EntrywiseScaledBound2.smul (factorial_bound_of_height_bound b k) p).add o (EntrywiseScaledBound2.smul (factorial_bound_of_height_bound b (algebraic_height_properties R a k).2.2.1) q)).add o
    ((EntrywiseScaledBound2.one2.sub2 o p).sub2 o q) :)
  have v := EntrywiseScaledBound2.abelianProd n' (f := fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := diagonalEqualizer.embed2 (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((pow_le_of_base_and_exponent_le (factorial_le_ack R) (r.trans (sq_add_three_le_ack R))).trans_eq (ack_iterate_comp 1 1 R))
  generalize A 2 R = B at w
  have hFactPowPos : 0 < R.factorial ^ d := by positivity
  refine PureShimuraBounds2.K.AuxiliaryGaloisFields.bounded_root_of_linear_relation (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos hFactPowPos hFactPowPos).trans_le w) (Int.natCast_ne_zero.2 hFactPowPos.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem bounded_contracting_stabilizers : ContractingStabilizerReduction := fun idealUnit gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, ScaleAtLeast65536 (A j R) := fun j => le_trans s.1 (le_ack_iterate2 j R)
  obtain ⟨f, -, ζ, hfSpec, hZetaSpec, hAdjLe, -, hLast⟩ := kerFixedField R {z | flagWeightsSatisfy R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := is_galois_of_algebraic_alg_closed f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have hIMem7 := IntermediateField.subset_adjoin ℚ {z : ℂ | flagWeightsSatisfy R z} (height_bound_imaginary_unit s.1)
  have hyMem19 := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | flagWeightsSatisfy R z} (coord_bounded_of_bounded_real h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | flagWeightsSatisfy R z} = K at *
  have : NumberField K := {}
  have hZetaMem : ζ ∈ K := hAdjLe.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← hAdjLe, IntermediateField.adjoin_zero] at hIMem7
    exact (IntermediateField.mem_bot.1 hIMem7).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((sq_add_three_le_ack _).trans_eq (ack_iterate_comp 1 1 R))).trans (Nat.self_le_factorial _)
  have hFactLe : (A 2 R).factorial ≤ A 3 R := (factorial_le_ack _).trans_eq (ack_iterate_comp 1 2 R)
  have li := fun z (a : flagWeightsSatisfy (A 2 R) z) => (algebraic_height_properties _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 hFactLe li
  have hNormGt : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, hZetaMem⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (idealUnit K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (algebraic_height_properties _ _ ((algebraic_height_properties _ ζ hfSpec).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, hZetaMem⟩ = σ ζ from (e ⟨ζ, hZetaMem⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, hO, hO2⟩ := exists_valuation_lt_one_of_conjugates_gt_one hNormGt
  have k : flagWeightsSatisfy (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using ratio_scalar_descends (b 3) (ack_iterate_comp 1 3 R) (t := -m) (of_int_cast_abs_le (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (weight_mono4 hfSpec (ack_iterate_mono_index2 (by norm_num) R)) (by simpa using hFactLe)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := hProd5 c idealUnit gp hIMem7 hyMem19 (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, hZetaMem⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (hNormGt (algebraMap K ℂ)))) hO fun σ ⟨τ, t1, t2⟩ => by
      have a : flagWeightsSatisfy (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using ratio_scalar_descends (b 1) (ack_iterate_comp 1 1 R) (t := -1) hfSpec ((algebraic_height_properties _ ζ hfSpec).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact scaleParameter hO (hO2 _ (isIntegral_natCast m)) (hO2 _ hZetaSpec) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ hAdjLe.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (hO2 _ (li _ a)) (hO2 _ (li _ (algebraic_height_properties _ _ a).2.2.1))
  have sz := fun a (k : flagWeightsSatisfy (A 4 R) a) g e => rational_matrix_bound_mono (size (isBoundedDatum_mono3 s (le_ack_iterate2 4 R)) (bounded_coords_mono h (le_ack_iterate2 4 R)) k (g := g) (l := l)
    (l1.trans (hLast.1.trans (ack_iterate_mono_index2 (by norm_num) R))) e) ((ack_iterate_comp 2 4 R).trans_le (ack_iterate_mono_index2 (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (algebraic_height_properties _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end PureShimuraBounds2.ThetaCoordinateBounds.PolynomialChartFunctions
