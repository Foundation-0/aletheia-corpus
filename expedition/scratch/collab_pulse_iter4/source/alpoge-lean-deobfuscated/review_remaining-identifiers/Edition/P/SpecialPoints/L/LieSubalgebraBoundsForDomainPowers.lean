/- Reading edition
Constructs a Lie subalgebra with prescribed coordinate differences and uses projector
injectivity to bound the special dimension of a tuple by individual slice dimensions.
-/

import Mathlib
import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U.CoordPolynomial
open PureShimura2 PureShimura2.Datum2 PureShimura2.L Matrix Module

section
variable {D E : Datum2} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def factorCoordinates {R : Type} (a : Vec2 E.n R) (i : Fin j) : Vec2 D.n R := fun k => a (e (i, k))

theorem assemble_factor_coordinates {R : Type} (a : Vec2 E.n R) : PureShimuraBounds2.U.shiftedVertexProduct e (factorCoordinates e a) = a := funext fun k => by simp [PureShimuraBounds2.U.shiftedVertexProduct, factorCoordinates]
theorem factor_coordinates_assemble {R : Type} (p : Fin j → Vec2 D.n R) : factorCoordinates e (PureShimuraBounds2.U.shiftedVertexProduct e p) = p :=
  funext fun i => funext fun k => by simp [PureShimuraBounds2.U.shiftedVertexProduct, factorCoordinates]

theorem factor_coordinates_ad_mulVec (h : PureShimuraBounds2.U.PowerOfTwoConstraints e) (R : Type) [CommRing R] (a b : Vec2 E.n R) (i : Fin j) :
    factorCoordinates e (ad E.L R a *ᵥ b) i = ad D.L R (factorCoordinates e a i) *ᵥ factorCoordinates e b i := by
  have := h.1 R (factorCoordinates e a) (factorCoordinates e b)
  rw [assemble_factor_coordinates, assemble_factor_coordinates] at this
  rw [this, factor_coordinates_assemble]

def factorProjection (R : Type) [CommRing R] (i : Fin j) : Vec2 E.n R →ₗ[R] Vec2 D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem factor_projection_apply (R : Type) [CommRing R] (i : Fin j) (a : Vec2 E.n R) : factorProjection e R i a = factorCoordinates e a i := rfl
end

section
variable {D : Datum2}
def lieNormalizer (U : RationalSubspace D.n) : RationalSubspace D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [ad_add, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [ad_zero, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [ad_smul, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem lie_normalizer_closed (U : RationalSubspace D.n) : D.Sub (lieNormalizer U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (base_scale_input x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem ad_mem_real_span_of_domain_mem {U : RationalSubspace D.n} {y₀ y : Vec2 D.n ℝ} (hN : D.TorsionMatrixCompatibility U y₀) (hy : y ∈ D.subspaceSlice U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x ∈ project2 U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, ad_add, add_mulVec]
  exact (project2 U).add_mem (hN.2.2 x hx) (realSpan_isSub hN.2.1 _ hy.2 _ (cast_mem_realSpan hx))

theorem compatibility_of_domain_mem {U : RationalSubspace D.n} {y₀ y : Vec2 D.n ℝ} (hN : D.TorsionMatrixCompatibility U y₀) (hy : y ∈ D.subspaceSlice U y₀) : D.TorsionMatrixCompatibility U y :=
  ⟨hy.1, hN.2.1, ad_mem_real_span_of_domain_mem hN hy⟩

theorem linear_image_mem_lie_normalizer {U : RationalSubspace D.n} {y₀ y : Vec2 D.n ℝ} (hN : D.TorsionMatrixCompatibility U y₀) (hy : y ∈ D.subspaceSlice U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ lieNormalizer U := fun u hu => by
  rw [← functional_comp_ad_mulVec]
  exact mem_real_span_iff_rho_add_central.1 (ad_mem_real_span_of_domain_mem hN hy u hu) φ

theorem mem_real_span_point_subalgebra {y : Vec2 D.n ℝ} : y ∈ project2 (D.partner y) := mem_realSpan_sInf_iff.2 fun _ h => h.2

theorem point_subalgebra_closed (y : Vec2 D.n ℝ) : D.Sub (D.partner y) := sInf_isSub fun _ h => h.1

theorem complexify_mem_complex_span {V : RationalSubspace D.n} {w : Vec2 D.n ℝ} (h : w ∈ project2 V) : permutationTags w ∈ degreeBlock V :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem projector_mulVec_eq_half {y w : Vec2 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ permutationTags w = (2 : ℂ)⁻¹ • (Complex.I • permutationTags (ad D.L ℝ y *ᵥ w) + permutationTags w) := by
  have h1 : D.complexAdjoint y *ᵥ permutationTags w = permutationTags (ad D.L ℝ y *ᵥ w) := by rw [Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2]
  have h2 : D.complexAdjoint y *ᵥ permutationTags (ad D.L ℝ y *ᵥ w) = - permutationTags w := by
    rw [Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2, ad_sq_on_pp_eq_neg hy hw]; funext k; simp [permutationTags]
  rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem projector_mulVec_mem_complex_span {V : RationalSubspace D.n} {y w : Vec2 D.n ℝ} (hV : D.TorsionMatrixCompatibility V y) (hw : w ∈ project2 V ⊓ D.pp y) : D.pm y *ᵥ permutationTags w ∈ degreeBlock V := by
  rw [projector_mulVec_eq_half hV.1 hw.2]
  exact (degreeBlock V).smul_mem _ ((degreeBlock V).add_mem ((degreeBlock V).smul_mem _ (complexify_mem_complex_span (ad_mulVec_mem_of_generators hV.2.2 w hw.1))) (complexify_mem_complex_span hw.1))

theorem eq_zero_of_projector_mulVec_eq_zero {y w : Vec2 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ permutationTags w = 0) : w = 0 := by
  rw [projector_mulVec_eq_half hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [permutationTags] using this

theorem real_finrank_le_twice_complex {V : RationalSubspace D.n} {y : Vec2 D.n ℝ} (hV : D.TorsionMatrixCompatibility V y) {S : Submodule ℂ (Vec2 D.n ℂ)}
    (hS : ∀ w ∈ project2 V ⊓ D.pp y, D.pm y *ᵥ permutationTags w ∈ S) : finrank ℝ ↥(project2 V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ permutationTags w := fun _ => rfl
  let f : ↥(project2 V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (project2 V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (eq_zero_of_projector_mulVec_eq_zero hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (Vec2 D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : Datum2} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def tupleLieSubspace (U : RationalSubspace D.n) (p : Fin j → Vec2 D.n ℝ) : RationalSubspace E.n :=
  (⨅ i, ((D.partner (p i) ⊓ lieNormalizer U).comap (factorProjection e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (factorProjection e ℚ i - factorProjection e ℚ i')

theorem mem_tuple_lie_subspace_iff {U : RationalSubspace D.n} {p : Fin j → Vec2 D.n ℝ} {a : Vec2 E.n ℚ} : a ∈ tupleLieSubspace e U p ↔
    (∀ i, factorCoordinates e a i ∈ D.partner (p i) ∧ factorCoordinates e a i ∈ lieNormalizer U) ∧ ∀ i i', factorCoordinates e a i - factorCoordinates e a i' ∈ U := by
  simp only [tupleLieSubspace, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, factor_projection_apply]

theorem tuple_lie_subspace_closed (hP : PureShimuraBounds2.U.PowerOfTwoConstraints e) (U : RationalSubspace D.n) (p : Fin j → Vec2 D.n ℝ) : E.Sub (tupleLieSubspace e U p) := by
  intro a ha b hb
  rw [mem_tuple_lie_subspace_iff] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [factor_coordinates_ad_mulVec e hP]
  · exact ⟨point_subalgebra_closed _ _ (ha.1 i).1 _ (hb.1 i).1, lie_normalizer_closed U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (factorCoordinates e a i) *ᵥ factorCoordinates e b i - ad D.L ℚ (factorCoordinates e a i') *ᵥ factorCoordinates e b i' =
        ad D.L ℚ (factorCoordinates e a i - factorCoordinates e a i') *ᵥ factorCoordinates e b i + ad D.L ℚ (factorCoordinates e a i') *ᵥ (factorCoordinates e b i - factorCoordinates e b i') := by
      rw [ad_sub, sub_mulVec, mulVec_sub]; abel
    rw [e1, ad_mul_vec_antisymm (factorCoordinates e a i - factorCoordinates e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem tuple_mem_real_span_tuple_subspace {U : RationalSubspace D.n} {y₀ : Vec2 D.n ℝ} {p : Fin j → Vec2 D.n ℝ} (hN : D.TorsionMatrixCompatibility U y₀) (hw : ∀ i, p i ∈ D.subspaceSlice U y₀) :
    PureShimuraBounds2.U.shiftedVertexProduct e p ∈ project2 (tupleLieSubspace e U p) := by
  refine mem_real_span_iff_rho_add_central.2 fun φ => (mem_tuple_lie_subspace_iff e).2 ?_
  have s : ∀ i, factorCoordinates e (φ ∘ PureShimuraBounds2.U.shiftedVertexProduct e p) i = φ ∘ p i := fun i => by
    funext k; simp [factorCoordinates, PureShimuraBounds2.U.shiftedVertexProduct]
  simp only [s]
  refine ⟨fun i => ⟨mem_real_span_iff_rho_add_central.1 mem_real_span_point_subalgebra φ, linear_image_mem_lie_normalizer hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ project2 U := by
    have := (project2 U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := mem_real_span_iff_rho_add_central.1 m φ
  convert this using 1
  funext k; simp

theorem tuple_tangent_finrank_bound (hP : PureShimuraBounds2.U.PowerOfTwoConstraints e) (hj : 0 < j) {U : RationalSubspace D.n} {y₀ : Vec2 D.n ℝ} {p : Fin j → Vec2 D.n ℝ}
    (hN : D.TorsionMatrixCompatibility U y₀) (hw : ∀ i, p i ∈ D.subspaceSlice U y₀) :
    finrank ℝ ↥(project2 (tupleLieSubspace e U p) ⊓ E.pp (PureShimuraBounds2.U.shiftedVertexProduct e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(project2 (U ⊓ D.partner (p i)) ⊓ D.pp (p i)) := by
  set W := project2 (tupleLieSubspace e U p) ⊓ E.pp (PureShimuraBounds2.U.shiftedVertexProduct e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] Vec2 D.n ℝ := (factorProjection e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, factorCoordinates e w.1.1 i ∈ project2 (U ⊓ D.partner (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : factorCoordinates e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine mem_real_span_iff_rho_add_central.2 fun φ => ?_
      have m := (mem_tuple_lie_subspace_iff e).1 (mem_real_span_iff_rho_add_central.1 w.1.2.1 φ)
      have z : factorCoordinates e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ factorCoordinates e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨factorCoordinates e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [factor_coordinates_ad_mulVec e hP, factor_coordinates_assemble]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(project2 (U ⊓ D.partner (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((factorProjection e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, factorCoordinates e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← assemble_factor_coordinates e w.1.1]; funext k; simp [PureShimuraBounds2.U.shiftedVertexProduct, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem product_special_dimension_bound : PureShimuraBounds2.U.DimensionUltraproduct := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(project2 (E.partner (PureShimuraBounds2.U.shiftedVertexProduct e p)) ⊓ E.pp (PureShimuraBounds2.U.shiftedVertexProduct e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (project2 (E.partner (PureShimuraBounds2.U.shiftedVertexProduct e p)) ⊓ E.pp (PureShimuraBounds2.U.shiftedVertexProduct e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.partner (PureShimuraBounds2.U.shiftedVertexProduct e p) ≤ tupleLieSubspace e U p := sInf_le ⟨tuple_lie_subspace_closed e hP U p, tuple_mem_real_span_tuple_subspace e hN hw⟩
    have a1 : finrank ℝ ↥(project2 (E.partner (PureShimuraBounds2.U.shiftedVertexProduct e p)) ⊓ E.pp (PureShimuraBounds2.U.shiftedVertexProduct e p)) ≤
        finrank ℝ ↥(project2 (tupleLieSubspace e U p) ⊓ E.pp (PureShimuraBounds2.U.shiftedVertexProduct e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 hmt))
    have a2 := tuple_tangent_finrank_bound e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(project2 (U ⊓ D.partner (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.partner (p i)) (p i)) := fun i => by
      have hV : D.TorsionMatrixCompatibility (U ⊓ D.partner (p i)) (p i) := compatible_inf (compatibility_of_domain_mem hN (hw i)) (compatible_of_admissible (admissible_minimal_subspace (hw i).1))
      refine real_finrank_le_twice_complex hV fun w hw' => ?_
      have m := projector_mulVec_mem_complex_span hV hw'
      rw [complexSpan_inf] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨permutationTags w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨permutationTags w, rfl⟩⟩⟩
    have hSumLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at hSumLe
    omega

end PureShimuraBounds2.U.CoordPolynomial
