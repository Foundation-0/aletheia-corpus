/- Reading edition
Studies the action of integral automorphisms on the Hermitian domain, proving group action
laws, compatibility with Lie brackets and unipotent shifts, orbit hulls, and orbit
descriptions of special subdomains.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings
import P.PureShimura.R.RationalSubspaceRealSpans
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.HasLocalProductExpansion
open Matrix Complex PureShimura2 PureShimura2.L Set
open Siegel4.FiniteIndexZilberPink (closed_iff2 PeriodRepresentation)
open Siegel2.F (hom_isSaturated)

variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ s : Vec2 n ℂ} {Γ Λ : Subgroup (IntGL n)} {γ : IntGL n} {W : Set (Vec2 n ℂ)} {U : RationalSubspace n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : LieLattice2 n} {g : SquareMatrix n R}
theorem ad_map_ringHom (x : Vec2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem map_comp_mulVec (g : SquareMatrix n R) (x : Vec2 n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem preservesLie_of_map_injective (i : Function.Injective φ) (h : harm L (g.map φ)) : harm L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, ad_map_ringHom, map_comp_mulVec]; exact h _)
theorem preservesLie_map (h : harm L g) : harm L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ adLinear L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ adLinear L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, ad_map_ringHom, map_comp_mulVec] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev IsIntegralAutomorph : Prop := IsAut2 D μ₀ (hgZero2 ℝ γ)
def ac (γ : IntGL n) (μ : Vec2 n ℂ) : Vec2 n ℂ := hgZero2 ℂ γ *ᵥ μ
theorem complexify_intMatrix (γ : IntGL n) : (hgZero2 ℝ γ).map ofReal = hgZero2 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem act_mul2 (γ δ : IntGL n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, cast_integral_matrix_mul, ← mulVec_mulVec]; rfl
theorem act_one2 (μ : Vec2 n ℂ) : ac 1 μ = μ := by rw [ac, cast_integral_matrix_one, one_mulVec]
theorem act_inv_act (γ : IntGL n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← act_mul2, inv_mul_cancel, act_one2]
theorem ad_ratCast_mulVec (x y : Vec2 n ℚ) : ad D.L ℂ (splitting_map ℂ x) *ᵥ splitting_map ℂ y = splitting_map ℂ (ad D.L ℚ x *ᵥ y) :=
  ((map_comp_mulVec (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (ad_map_ringHom _ x))).symm
theorem intMatrix_mulVec_ratCast (x : Vec2 n ℚ) : hgZero2 ℂ γ *ᵥ splitting_map ℂ x = splitting_map ℂ (hgZero2 ℚ γ *ᵥ x) :=
  ((map_comp_mulVec (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem mem_weightTwo_of_mem_span (u : s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))) : s ∈ inducedMap D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (splitting_map ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (ad_ratCast_mulVec D.w x).trans ((congrArg (splitting_map ℂ) (D.low m)).trans (funext fun i => by simp [splitting_map]))) u :)
namespace IsIntegralAutomorph
variable (h : IsIntegralAutomorph D μ₀ γ)
include h
theorem preserves_lie_cast (R : Type) [CommRing R] : harm D.L (hgZero2 R γ) := preservesLie_map (Int.castRingHom R) (preservesLie_of_map_injective (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem commutant_bound_of_pow_sub : ac γ '' hermitianDomain2 D μ₀ = hermitianDomain2 D μ₀ := by have := h.2.2.2; rwa [complexify_intMatrix] at this
theorem mem_hom_iff_intertwines (u : μ ∈ hermitianDomain2 D μ₀) : ac γ μ ∈ hermitianDomain2 D μ₀ := h.commutant_bound_of_pow_sub.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ hermitianDomain2 D μ₀) : ac γ⁻¹ μ ∈ hermitianDomain2 D μ₀ := by obtain ⟨x, v, rfl⟩ := h.commutant_bound_of_pow_sub.ge u; rwa [act_inv_act]
theorem perm_apply_eq_of_fixes_torsion (u : s ∈ inducedMap D.L D.w ℂ 2) : hgZero2 ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : SquareMatrix n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (hgZero2 ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← complexify_intMatrix, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← ad_complexify, show permutationTags (splitting_map ℝ D.w) = splitting_map ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem nu2 (u : s ∈ inducedMap D.L D.w ℂ 2) : hgZero2 ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * hgZero2 ℂ γ := by
  rw [mul_add, add_mul, h.preserves_lie_cast ℂ s, h.perm_apply_eq_of_fixes_torsion u, mul_one, one_mul]
theorem survives {B} (f : IsAdaptedFrame2 D μ₀ μ B) : IsAdaptedFrame2 D μ₀ (ac γ⁻¹ μ) ((hgZero2 ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((hgZero2 ℂ γ)ᵀ * of B) = -((hgZero2 ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.preserves_lie_cast ℂ, show hgZero2 ℂ γ *ᵥ _ = μ from act_inv_act γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (hgZero2 ℂ γ) ▸ isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1)).trans f.2.2⟩
theorem forms2 (m : ∀ a, IsAut2 D μ₀ a → IsAut2 D μ₀ (a * hgZero2 ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ forms2 D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ MixedShimura3.forms2 D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : SquareMatrix n ℂ) (B : Frame2 D μ₀), (hgZero2 ℂ γ)ᵀ * of (gᵀ * of B :) = (g * hgZero2 ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((hgZero2 ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.survives v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (complexDimension2 D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.survives v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.survives v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.survives v))
    rw [← cast_integral_matrix_mul, show t * γ = γ * (γ⁻¹ * t * γ) by group, cast_integral_matrix_mul, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.survives v))
    rw [← h.nu2 u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * hgZero2 ℝ γ).map ofReal = b.map ofReal * (hgZero2 ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), complexify_intMatrix, ← e] at this
end IsIntegralAutomorph
theorem is_form_finset_sum {ι : Type} {k χ} (t : Finset ι) {f : ι → Frame2 D μ₀ → ℂ} (h : ∀ i ∈ t, IsForm2 D μ₀ Γ k χ (f i)) :
    IsForm2 D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem forms_mul_mem {F F'} (u : F ∈ forms2 D μ₀ Γ) (u' : F' ∈ forms2 D μ₀ Γ) : F * F' ∈ forms2 D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨is_form_finset_sum _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show splitting_map ℂ (p.1 + p.2) = splitting_map ℂ p.1 + splitting_map ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, MixedShimura2.hIdem4, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def IsStableUnderUnipotentAction : Prop := ∀ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem eqv_action (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [ad_zero, add_zero, mul_one]; rfl⟩
theorem equiv_refl (μ) : Eqv D Γ μ μ := by have := eqv_action (D := D) Γ.one_mem μ; rwa [act_one2] at this
theorem subset_orbit : W ⊆ hom_isSaturated ac Γ W := fun x m => ⟨1, one_mem _, x, m, (act_one2 x).symm⟩
theorem hull_eq_orbit_of_stable (h : IsStableUnderUnipotentAction D W) : MixedShimura2.hull2 (Eqv D Γ) W = hom_isSaturated ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ eqv_action c x⟩⟩
theorem stable_of_hull_eq (h : MixedShimura2.hull2 (Eqv D Γ) W = W) : IsStableUnderUnipotentAction D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from cast_integral_matrix_one, one_mul]⟩
theorem outSlot : hom_isSaturated (fun γ : Γ => ac γ.1) ⊤ W = hom_isSaturated ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem orbit_orbit_of_le (l : Λ ≤ Γ) : hom_isSaturated ac Γ (hom_isSaturated ac Λ W) = hom_isSaturated ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (act_mul2 _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, subset_orbit m, e⟩
variable (D U) in
def IsLieStableSubspace : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem act_image_subdomain (h : IsIntegralAutomorph D μ₀ γ) (u : IsLieStableSubspace D U) : ∃ U', IsLieStableSubspace D U' ∧ ac γ '' domain2 D μ₀ U = domain2 D μ₀ U' := by
  have e : MixedShimura2.spanOver2 ℂ (U.map (hgZero2 ℚ γ).mulVecLin : Set (Vec2 n ℚ)) = (MixedShimura2.spanOver2 ℂ (U : Set (Vec2 n ℚ))).map (hgZero2 ℂ γ).mulVecLin := by
    rw [MixedShimura2.spanOver2, MixedShimura2.spanOver2, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (intMatrix_mulVec_ratCast x).symm)
  refine ⟨U.map (hgZero2 ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((intMatrix_mulVec_ratCast x).symm.trans (h.perm_apply_eq_of_fixes_torsion (mem_weightTwo_of_mem_span (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.preserves_lie_cast ℚ).monoElt x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.mem_hom_iff_intertwines m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨act_inv_act γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem countable_rat_submodule : Countable (RationalSubspace n) := Function.Surjective.countable
  (f := fun s : Finset (Vec2 n ℚ) => Submodule.span ℚ (s : Set (Vec2 n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : domainAutomorphismProperties) (hOrderAux : formClosureAndSeparation) (p : μ₀ ∈ periodPoints2 D)
include aut p
theorem subdomain_unipotentStable (u : IsLieStableSubspace D U) : IsStableUnderUnipotentAction D (domain2 D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (mem_weightTwo_of_mem_span c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (MixedShimura2.spanOver2 ℂ (U : Set (Vec2 n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (splitting_map ℂ y) ∘ₗ adLinear D.L ℂ)
    (MixedShimura2.spanOver2 ℂ (U : Set (Vec2 n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (ad_ratCast_mulVec z y).symm⟩⟩
theorem isSpecial_iff_orbit_subdomain {S} : IsSpecialSet D μ₀ Γ S ↔ ∃ U, IsLieStableSubspace D U ∧ (domain2 D μ₀ U).Nonempty ∧ S = hom_isSaturated ac Γ (domain2 D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [hull_eq_orbit_of_stable (subdomain_unipotentStable aut p u)])
include hOrderAux
theorem period_representation_of_normal_subgroup (a : IsArithmeticSubgroup D μ₀ Γ) (b : IsArithmeticSubgroup D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, IsIntegralAutomorph D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    PeriodRepresentation (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (hermitianDomain2 D μ₀) (forms2 D μ₀ Λ) (forms2 D μ₀ Γ) := by
  classical
  have cl := (hOrderAux _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨act_one2 x, fun γ _ => ⟨IsIntegralAutomorph.mem_hom_iff_intertwines (a.1 _ γ.2) u, fun δ _ => act_mul2 _ _ x⟩⟩, ?_, closed_iff2.2 ⟨empty_subset _, fun x u _ =>
    ((hOrderAux _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      closed_iff2.2 ⟨union_subset (closed_iff2.1 y).1 (closed_iff2.1 z).1, fun x u n =>
        let ⟨_, b1, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, finiteness_branch_of_auxiliary_results⟩ := (closed_iff2.1 z).2 x u fun v => n (.inr v)
        ⟨_, forms_mul_mem b1 c1, mul_ne_zero b2 c2, fun σ v => mul_eq_zero.2 (v.imp (first_index_card_le_two_pow_T σ) (finiteness_branch_of_auxiliary_results σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, eqv_action c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : IsIntegralAutomorph D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := closed_iff2.1 h
    refine closed_iff2.2 ⟨forall_mem_image.2 fun x u => g.mem_hom_iff_intertwines (h1 u), fun x u n => ?_⟩
    obtain ⟨f, b1, b2, first_index_card_le_two_pow_T⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, act_inv_act γ.1⁻¹ x⟩
    exact ⟨_, g.forms2 (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) b1, b2, forall_mem_image.2 fun y v =>
      (congrArg f (act_inv_act _ y)).trans (first_index_card_le_two_pow_T y v)⟩
  · rw [(hOrderAux _ D μ₀ p Γ a).1, cl, outSlot, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (hull_eq_orbit_of_stable (stable_of_hull_eq e.1)).trans e.2⟩
    have u := stable_of_hull_eq e
    rw [hull_eq_orbit_of_stable u] at e ⊢
    exact ⟨Subset.antisymm (subset_orbit.trans ((orbit_orbit_of_le l).trans e).le) subset_orbit, e⟩
theorem fin (n1 : Siegel2.F.hNPos4) (hNormBound35 : Siegel2.F.ApproximateQuadraticFormPrinciple) (hTransfer50 : Siegel2.F.QuotientByGroupTransfer) (sp : distinguishedSetsAreSubvarieties) {Γ₀ N} (a₀ : IsArithmeticSubgroup D μ₀ Γ₀) (a : IsArithmeticSubgroup D μ₀ Γ)
    (n0 : Siegel2.F.NoetherianClosedSystem (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀)) (hStepAux5 : Siegel4.FiniteIndexZilberPink.GeneralPosition2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀))
    (o : Siegel2.F.OptFinite2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) (IsSpecialSet D μ₀ Γ₀))
    (d : IsGreatest (Siegel2.F.chains2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) (hermitianDomain2 D μ₀)) N) :
    MixedShimura2.ZilberPinkHolds2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) (IsSpecialSet D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := period_representation_of_normal_subgroup aut hOrderAux p a₀ b (l.trans inf_le_right) nm
  have c' := period_representation_of_normal_subgroup aut hOrderAux p a b (l.trans inf_le_left) nm
  have no := c.closed_set_dimension_axioms n0.wf n0.bdd
  have mv : ∀ {G}, IsArithmeticSubgroup D μ₀ G → ∀ S, IsSpecialSet D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), IsSpecialSet D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (isSpecial_iff_orbit_subdomain aut p).1 h
    obtain ⟨U', u', e⟩ := act_image_subdomain (g.1 _ γ.2) u
    refine (isSpecial_iff_orbit_subdomain aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [act_mul2, act_inv_act, act_mul2]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← act_mul2]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', IsSpecialSet D μ₀ G S' ↔ ∃ S, IsSpecialSet D μ₀ Λ S ∧ S' = hom_isSaturated (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [isSpecial_iff_orbit_subdomain aut p, outSlot]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (orbit_orbit_of_le l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, orbit_orbit_of_le l]⟩⟩
  have := countable_rat_submodule (n := n)
  have hCount := Siegel4.FiniteIndexZilberPink.exists_local_minimal_denominator (c.gen n1 no hStepAux5) ((countable_range fun U => MixedShimura2.hull2 (Eqv D Λ) (domain2 D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | IsLieStableSubspace D U ∧ x ∈ MixedShimura2.spanOver2 ℂ (U : Set (Vec2 n ℚ))}
    have m : x ∈ domain2 D μ₀ (sInf 𝒰) := ⟨u, mem_span_iff_functionals.2 fun φ => Submodule.mem_sInf.2 fun U h => mem_span_iff_functionals.1 h.2 φ⟩
    refine ⟨_, ⟨(isSpecial_iff_orbit_subdomain aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, subset_orbit m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (isSpecial_iff_orbit_subdomain aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := act_image_subdomain (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (act_mul2 _ _ z).symm⟩
  obtain ⟨hBoundedPreds, -, hEvalAdNeg, hFourCoord, hJacobianDef⟩ := hTransfer50 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (IsSpecialSet D μ₀ Γ) no c'.act c'.finite_top c'.cl (mv a)
    (up (l.trans inf_le_left)) hCount
  have op := hJacobianDef (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) hCount o)
  have hl := fun W h => (((hOrderAux _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) Y → x ∈ Y → MixedShimura2.hull2 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [Siegel4.FiniteIndexZilberPink.chains_eq_of_saturated c.cl n1 no c.act c.finite_top (Siegel4.FiniteIndexZilberPink.saturate_subset c.act subset_rfl), ← hEvalAdNeg] at d
  refine ⟨⟨fun x u => ⟨closed_iff2.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, eqv_action (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, equiv_refl x⟩).imp (k y) (k z)⟩, hl, hFourCoord.1, d, hFourCoord.2⟩, op, hNormBound35 _ _ _ _ hBoundedPreds hFourCoord op⟩
  obtain ⟨F, f1, f2, hFSpec⟩ := (hOrderAux _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ hFSpec x rfl⟩ m).2 F rfl⟩

end MixedShimura3.HasLocalProductExpansion
