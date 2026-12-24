/- Reading edition
Characterizes special points via rational operator models, shows they split over product
domains, that theta quotients at special points are algebraic, and that special points are
dense in weakly special orbits.
-/

import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.PureShimura.P.PartnerSubalgebraMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2.F (coordForm AlgNumbers)
open PureShimura2.LinearGroup.CoordinateAgreement (mem_partner_subalgebra_iff ratio_eq_of_proportional2)
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : Vec2 D.n ℝ} {y' : Vec2 D'.n ℝ}

theorem is_special_point_iff : D.IsSpecialPoint y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, IsKilledByAd D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (mem_partner_subalgebra_iff h).1 (mem_centralizer_iff2.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.partner y ≤ D.lieCenter (D.partner y) := sInf_le ⟨fun z b w c => mem_centralizer_iff2.2 fun x a => by
    rw [base_scale_input, mem_centralizer_iff2.1 b x a, mem_centralizer_iff2.1 c x a, ad_zero, zero_mulVec, mulVec_zero, add_zero], mem_real_span_iff_rho_add_central.2 fun φ => (mem_partner_subalgebra_iff h).2 (c φ)⟩
  exact mem_centralizer_iff2.1 (this b) x a
theorem special_point_paired_iff (h : IsProductDatum e) : E.IsSpecialPoint (prob e y y') ↔ D.IsSpecialPoint y ∧ D'.IsSpecialPoint y' := by
  simp only [is_special_point_iff, h.2.1, comp_baseChangePointMap, operator_model_paired_iff h, forall_and]
  exact and_and_and_comm
theorem theta_quotient_algebraic (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (C : D.ThetaFamilyData) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.IsSpecialPoint y) (i j) :
    C.θ M y i / C.θ M y j ∈ AlgNumbers := by
  have c : Countable AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgNumbers) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((idealUnit AlgNumbers c).2.1 (C.θ M y i / C.θ M y j)
    (((frameworkInput D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (inertia_of_inputs D C σ y z u m h).1, (ratio_eq_of_proportional2 (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem special_points_dense_in_orbit (energyBounds : F.SubvarietyBasicProperties) (hBlock5 : F.BlockLieProducts) (frameworkInput : F.SpecialPointCountabilityAndDensity) {U : RationalSubspace D.n} (o : D.TorsionMatrixCompatibility U y) (c : D.IsSpecialPoint y) :
    D.subspaceSlice U y ⊆ closure {x ∈ D.subspaceSlice U y | D.IsSpecialPoint x} := by
  obtain ⟨a, b⟩ := (hBlock5 D U y).2 o
  rw [((frameworkInput D).2.1 y c.1).1 c] at b
  rw [((energyBounds D U y o).2.1 _ (compatible_of_admissible a) fun x s => ⟨s.1, PrimeFiltrationFamily.lie_image_span_mono le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← PrimeFiltrationFamily.lie_domain_eq_of_admissible s.2]
  exact (frameworkInput D).2.2 _ x (((hBlock5 D _ y).1 a).1 x s)

theorem leftLeaf (idealUnit : Siegel2.F.GaloisTransitivity) (hLower8 : Siegel2.F.ProductExpansionNormBounds) (energyBounds : F.SubvarietyBasicProperties) (hBlock5 : F.BlockLieProducts) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (base : ThetaBaseExistence)
    (hPrimeCase : CharacterizationStatement) (alg : ThetaAlgebraicityFromTorsion) (product_theta_base_assembly : ProductClosedSetsViaThetaProducts) (productCompatibility_holds : ProductCompatibility3) : positiveRepresentationTraceBounds := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((productCompatibility_holds D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := product_theta_base_assembly D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (hPrimeCase E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (hLower8 _ _ E.X _).2 _ _
    {x ∈ E.subspaceSlice G (prob e y y₁) | E.IsSpecialPoint x} (fun x a => PrimeFiltrationFamily.subset_arithmetic_saturation _ _ a.1) (fun x a => ?_) fun f hf hfMem => ?_⟩
  · obtain ⟨x, x', rfl⟩ := exists_paired_vector e x
    obtain ⟨m, m'⟩ := (special_point_paired_iff h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [Siegel2.F.embed2, theta_product_paired_apply, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C p d m _ _) (theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, hfMem w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (special_points_dense_in_orbit energyBounds hBlock5 frameworkInput t.1 ((special_point_paired_iff h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end PureShimura2.LinearGroup.SubmoduleModel
