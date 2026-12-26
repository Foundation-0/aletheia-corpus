/- Reading edition
Studies a faithful matrix representation ρ of a rational Lie algebra under field
automorphisms σ of ℂ. It builds a Galois-stable subspace where ρ is injective and shows
that matrices with entries in E come from rational vectors.
-/

import P.PureShimura.H.HodgeRepresentationAssemblyStatements
import P.PureShimura.E.EquivariantProjectionLatticeLift
import P.PureShimura.S.SlTwoDomainMovesAndWeightShifts
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
open PureShimura2.LieFrameReduction (IsRootOfBoundedPoly weights5 IsIntegralMatrix2 degree4 blockProjectionMatrix totalVariationDistance HasLocalProductExpansion fiberTranslationCentralizer Condition IntegralPreimagesAndRealScalarGenerators)
open PureShimura2.W (reindexRat realSquareMatrix boundedIntegralGeneratorData)
open PureShimura2.SubdataAndModularForms (hMem8)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {σ τ : IsIntegralAutomorph} {x y : Vec2 D.n ℂ} {X Y : weights5 ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem ratCast_mulVec_comm (v : Vec2 n ℚ) : ratVecToComplex (t *ᵥ v) = hMem8 t *ᵥ ratVecToComplex v := funext fun i => by simp [ratVecToComplex, hMem8, mulVec, dotProduct]
theorem realCast_reindex_mulVec (v : Vec2 n ℝ) : permutationTags (reindexRat t v) = hMem8 t *ᵥ permutationTags v := funext fun i => by simp [permutationTags, reindexRat, hMem8, mulVec, dotProduct]
theorem galoisMap_ratMatrix_mulVec (σ : IsIntegralAutomorph) (v : Vec2 n ℂ) : S σ (hMem8 t *ᵥ v) = hMem8 t *ᵥ S σ v :=
  (galoisMap_mulVec σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem ratCast_supportedOn (v : Vec2 n ℚ) : Support2 E (ratVecToComplex v) := fun _ => SubfieldClass.ratCast_mem E _
theorem linearMap_ext_of_rat_vectors {V : Type} [AddCommGroup V] [Module ℂ V] {f g : Vec2 n ℂ →ₗ[ℂ] V} (a : ∀ v, f (ratVecToComplex v) = g (ratVecToComplex v)) (v : Vec2 n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← rat_cast_single_one, a]) v
theorem ratMatrix_bracket_right {ω : SquareMatrix D.n ℚ} (a : ω ∈ boundedIntegralGeneratorData D) (x y : Vec2 D.n ℂ) : hMem8 ω *ᵥ B D.L x y = B D.L x (hMem8 ω *ᵥ y) :=
  linearMap_ext_of_rat_vectors (f := (hMem8 ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (hMem8 ω *ᵥ y)) (fun u =>
    linearMap_ext_of_rat_vectors (f := (hMem8 ω).mulVecLin ∘ₗ B D.L (ratVecToComplex u)) (g := B D.L (ratVecToComplex u) ∘ₗ (hMem8 ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← ratCast_mulVec_comm, ← rat_cast_ad_mulVec, mulVec_mulVec, a u]) y) x
theorem mem_of_fixed_by_galois (a2 : Siegel2.F.GaloisTransitivity) (cm : IsSpecialPoint E) {c : ℂ} (a : ∀ σ : IsIntegralAutomorph, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  Siegel2.IsKeyConsistent.mem_of_fixed_by_automorphisms5 a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem eq_zero_of_mem_centralizer (s : Condition 𝔪) (a : X ∈ 𝔪) (c : fiberTranslationCentralizer 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def HasCompatibleGaloisLift : Submodule ℂ (Vec2 D.n ℂ) := ⨅ (σ : IsIntegralAutomorph) (_ : ¬ Place2 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem mem_galoisKernelMeet_iff : x ∈ HasCompatibleGaloisLift E ρ ↔ ∀ σ, Place2 E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [HasCompatibleGaloisLift, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem galoisMap_mem_of_fixing (p : Place2 E τ (.refl ℂ)) (a : x ∈ HasCompatibleGaloisLift E ρ) : S τ x ∈ HasCompatibleGaloisLift E ρ := mem_galoisKernelMeet_iff.2 fun σ =>
  (mem_galoisKernelMeet_iff.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem conj_agrees_on_field : Place2 E powAct (.refl ℂ) := fun _ _ => id

variable (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ)
include R
theorem rep_bracket (x y : Vec2 D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem eq_of_galois_images_eq (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem rep_conjTranspose_skew (x : Vec2 D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S powAct x) = 0 := R.fiberPerm x
theorem eq_of_diagonal_mul_eq (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem rep_conj_eq_of_skew (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S powAct x) = Y :=
  eq_of_diagonal_mul_eq R (add_left_cancel ((rep_conjTranspose_skew R x).trans a.symm))
theorem rep_bracket_J_symm (σ : IsIntegralAutomorph) (x : Vec2 D.n ℂ) : ρ (S σ.symm (B D.L (permutationTags J) x)) =
    σ.symm I • (ρ (S σ.symm x) * degree4 (ν σ) - degree4 (ν σ) * ρ (S σ.symm x)) := by rw [galoisMap_bracket]; exact R.third_joint_of_generation_and_bounds σ _
omit R in
theorem rep_apply_eq_sum_basis (x : Vec2 D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem rep_entries_mem_of_supported (a : Support2 E x) : IsIntegralMatrix2 E (ρ x) := fun p q => by
  rw [rep_apply_eq_sum_basis]; exact sum_mem fun k _ => mul_mem (a k) (R.partitionEntropy k p q)
theorem rep_galois_eq_map (a : ∀ y ∈ E, σ y = y) (x : Vec2 D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, rep_apply_eq_sum_basis, rep_apply_eq_sum_basis x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.partitionEntropy k p q)]; rfl
theorem rep_galois_eq_zero (p : Place2 E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.eq_zero_of_zsmul_eq_zero R.mem.2.1 with k | k
  · rw [rep_galois_eq_map R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← conjMap_conjMap (S σ x)]
    refine rep_conj_eq_of_skew R ?_
    rw [galoisMap_galoisMap, rep_galois_eq_map R (σ := σ.trans powAct) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem injOn_galoisKernelMeet (a : x ∈ HasCompatibleGaloisLift E ρ) (b : y ∈ HasCompatibleGaloisLift E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (mem_galoisKernelMeet_iff.1 (sub_mem a b) σ).elim (fun p => rep_galois_eq_zero R p (by rw [map_sub, e, sub_self])) id)
theorem bracket_mem_galoisKernelMeet (x : Vec2 D.n ℂ) (a : y ∈ HasCompatibleGaloisLift E ρ) : B D.L x y ∈ HasCompatibleGaloisLift E ρ := mem_galoisKernelMeet_iff.2 fun σ => (mem_galoisKernelMeet_iff.1 a σ).imp_right fun z => by
  rw [galoisMap_bracket, rep_bracket R, z]; simp
theorem exists_preimage_in_meet (a : X ∈ 𝔪) : ∃ x ∈ HasCompatibleGaloisLift E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨mem_galoisKernelMeet_iff.2 b.2, b.1⟩
theorem exists_rat_vector_rep_ne_zero : ∃ v, ρ (ratVecToComplex v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := exists_preimage_in_meet R a.1
  rw [linearMap_ext_of_rat_vectors (g := 0) z]; simp
theorem exists_finite_galois_transversal : ∃ T : Finset IsIntegralAutomorph, ∀ τ, ∃ σ ∈ T, Place2 E (σ.trans τ) (.refl ℂ) ∧ ∀ u : IsIntegralAutomorph → Vec2 D.n ℂ, (∀ σ, u σ ∈ HasCompatibleGaloisLift E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, hThetaProp, -, hSelfAdj, hBoundOne, T, T1, hAlgebraicSizeBounds⟩ := sum_product_of_injective_placement R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, hBoundOne _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, galoisMap_galoisMap]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (mem_galoisKernelMeet_iff.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (hAlgebraicSizeBounds σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ hThetaProp hSelfAdj)).trans a.2.symm))
theorem exists_real_scalar_of_bounded {ω : SquareMatrix D.n ℚ} (a : ω ∈ boundedIntegralGeneratorData D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, hVSpec⟩ := exists_rat_vector_rep_ne_zero R
  obtain ⟨f, y, hRhoYNeZero, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (hMem8 ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine hVSpec (((Module.End.iSup_maxGenEigenspace_eq_top (hMem8 ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := ratVecToComplex v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (hMem8 ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((hMem8 ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (hMem8 ω *ᵥ x - f • x) := fun _ => rfl
  have hBracketMap : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, ratMatrix_bracket_right a, ← map_smul, ← map_sub, rep_bracket R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := exists_preimage_in_meet R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (hBracketMap x y).trans (by rw [show g y = 0 from c]; simp), rep_bracket R x y⟩).resolve_left fun z => hRhoYNeZero (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine eq_zero_of_mem_centralizer R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← hBracketMap, bracket_antisymm, map_neg, hBracketMap, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (ratVecToComplex v) p q ≠ 0 := by_contra fun z => hVSpec (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ hVSpec ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (ratVecToComplex v)) p) q).symm, ← ratCast_mulVec_comm]
    exact div_mem (rep_entries_mem_of_supported R (ratCast_supportedOn _) p q) (rep_entries_mem_of_supported R (ratCast_supportedOn _) p q)
  · have := rep_galois_eq_zero R conj_agrees_on_field (x := hMem8 ω *ᵥ ratVecToComplex v - f • ratVecToComplex v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, galoisMap_ratMatrix_mulVec, galoisMap_smul, galois_fixes_rat_cast, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : Siegel2.F.GaloisTransitivity)
include a2
theorem supportedOn_of_entries_mem (a : x ∈ HasCompatibleGaloisLift E ρ) (b : IsIntegralMatrix2 E (ρ x)) : Support2 E x := fun k => mem_of_fixed_by_galois a2 R.mem.2.1 fun σ c => congrFun
  (injOn_galoisKernelMeet R (galoisMap_mem_of_fixing (fun u v _ => c u v) a) a ((rep_galois_eq_map R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem exists_rat_preimage_of_skew (a : X ∈ 𝔪) (b : IsIntegralMatrix2 E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (ratVecToComplex v) = X := by
  obtain ⟨x, x1, rfl⟩ := exists_preimage_in_meet R a
  obtain ⟨T, hT⟩ := exists_finite_galois_transversal R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.eq_zero_of_zsmul_eq_zero R.mem.2.1 with k | k
    exacts [congrArg ρ ((supportedOn_of_entries_mem R a2 x1 b).congr k), (congrArg ρ ((supportedOn_of_entries_mem R a2 x1 b).conj k)).trans (rep_conj_eq_of_skew R c)]
  choose q hq using fun i => rational_of_galois_fixed a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (eq_of_galois_images_eq R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem exists_rat_matrix_realizing (Φ : weights5 ι →ₗ[ℂ] weights5 ι) (a : ∀ v, Φ (ρ (ratVecToComplex v)) ∈ 𝔪 ∧ IsIntegralMatrix2 E (Φ (ρ (ratVecToComplex v))) ∧
    (Φ (ρ (ratVecToComplex v)))ᴴ * diagonal h + diagonal h * Φ (ρ (ratVecToComplex v)) = 0) : ∃ t : SquareMatrix D.n ℚ, ∀ x, ρ (hMem8 t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => exists_rat_preimage_of_skew R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (hMem8 _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← rat_cast_single_one, ← hw]; rfl
theorem exists_integral_realizing {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ boundedIntegralGeneratorData D, ∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := exists_rat_matrix_realizing R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (rep_entries_mem_of_supported R (ratCast_supportedOn v) p q), ?_⟩
    have := rep_conjTranspose_skew R (ratVecToComplex v)
    rw [galois_fixes_rat_cast] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => ratCast_matrix_injective (eq_of_galois_images_eq R fun σ => by
    simp only [← mulVec_mulVec, rat_cast_ad_mulVec, ratCast_mulVec_comm ω, galoisMap_ratMatrix_mulVec, galoisMap_bracket, e, rep_bracket R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem lieCenter : IntegralPreimagesAndRealScalarGenerators := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := exists_preimage_in_meet R a; ⟨x, d, supportedOn_of_entries_mem R a2 c (by rwa [d]),
  mem_galoisKernelMeet_iff.1 c⟩, exists_rat_preimage_of_skew R a2 a b⟩, fun _ => exists_real_scalar_of_bounded R, fun _ => exists_integral_realizing R a2⟩

end PureShimura2.LT.A
