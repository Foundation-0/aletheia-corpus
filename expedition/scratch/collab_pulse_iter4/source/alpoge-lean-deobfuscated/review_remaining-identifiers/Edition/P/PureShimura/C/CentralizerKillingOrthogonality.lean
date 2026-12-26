/- Reading edition
Shows Killing orthogonality between derivation-stable subspaces and their centralizers,
kernels of adjoint maps as subalgebras, and vanishing of vectors killed by adjoint action
with nonnegative Killing norm.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.M.MinimalLieDomainAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.DomainOrbitGeometry
open Matrix PureShimura2.L
variable {D : Datum2} {x y z : Vec2 D.n ℝ} {U : RationalSubspace D.n} {a : Vec2 D.n ℚ}
theorem killing_orth_centralizer (d : D.shiftDerivation U = U) : ∀ a ∈ project2 U, ∀ z ∈ project2 (D.lieCenter U), bounded_generated_field_properties D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((realSpan_le_iff (W := LinearMap.ker (toBilin' (killingMatrix2 D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((killing_symm _ _).trans (killing_orthogonal_extends_to_real_span (fun x hx => ?_) a m))) c)
  have : D.shiftDerivation U ≤ LinearMap.ker (toBilin' (killingMatrix2 D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← killing_ad_mulVec_left, mem_centralizer_iff2.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem ker_ad_isSub (a : Vec2 D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [base_scale_input, m, m', ad_zero, zero_mulVec, mulVec_zero, add_zero]
theorem mem_real_kernel_of_operator (h : IsKilledByAd D y a) : y ∈ project2 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := mem_real_span_iff_rho_add_central.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, show ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem mem_centralizer_of_le_ker (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.lieCenter U := mem_centralizer_iff2.2 fun x m => by
  rw [ad_mul_vec_antisymm, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem eq_zero_of_ad_kernel_nonneg (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ bounded_generated_field_properties D z z) : z = 0 := by_contra fun d => by
  have := twisted_killing_form_neg h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem eq_zero_of_cast_eq_zero (h : countable_algebraicClosure_rat a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem top_compatible (h : y ∈ D.X) : D.TorsionMatrixCompatibility ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
theorem exists_iterated_contraction : BoundedSymplecticDiagonalization := fun D => by
  have hOverflowBound := polynomial_perturbation_bounds_hold cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds domain_automorphism_properties3
  have hStepBound := minimalLieDomain_of_inputs cayley_param_bijection lie_domain_chart_structure hOverflowBound (energy_valuation_bounds_hold cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => mem_realSpan_centralizer_iff.1 (cast_mem_realSpan k) y (admissible_minimal_subspace h).2.2, fun k =>
    mem_centralizer_of_le_ker (sInf_le ⟨ker_ad_isSub a, mem_real_kernel_of_operator k⟩)⟩, fun _ => eq_zero_of_ad_kernel_nonneg h, fun _ => killing_orth_centralizer⟩⟩
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, hUSpec⟩ := (hStepBound D ⊤ D.y₀).1 (top_compatible hBaseMemX)
  have w : ∀ y ∈ D.X, y ∈ D.subspaceSlice U D.y₀ := fun y m => hUSpec ▸ ⟨m, mem_realSpan_top⟩
  obtain ⟨tt, hPointCondition, -⟩ := (hStepBound D U _).2 t0
  have hPpLe : ∀ y V, D.TorsionMatrixCompatibility V y → (∀ x ∈ D.X, x - y ∈ project2 V) → D.pp y ≤ project2 V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := exists_nearby_point_in_direction cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds v.1 Filter.univ_mem p
    exact (e _ (realSpan_isSub v.2.1) (ad_mulVec_mem_of_generators v.2.2)).1 (k x a)
  have hAdImageMem : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ project2 U := fun y m v => hPpLe y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have hXMem : ∀ y ∈ D.X, y ∈ project2 U := fun y m => by
    obtain ⟨a, ha, c⟩ := (hOverflowBound D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := matrix_ext_of_dot_mul_vec fun u v => by
      rw [← mulVec_mulVec, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 c _ (hAdImageMem y m v), neg_zero, zero_mulVec]
    have e := ad_mulVec_self (L := D.L) (y - a)
    rw [ad_sub, sub_mulVec, mem_realSpan_centralizer_iff.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (eq_zero_of_ad_kernel_nonneg m e (by
      rw [bounded_generated_field_properties, sub_dotProduct, show a ⬝ᵥ _ = 0 from killing_orth_centralizer hPointCondition a ha _ c, killing_symm, killing_eq_trace_ad_mul, z, trace_zero, sub_zero]))]
  have hMemIff : ∀ a, a ∈ D.lieCenter U ↔ ∀ x ∈ D.X, IsKilledByAd D x a := fun a => ⟨fun k x m => mem_realSpan_centralizer_iff.1 (cast_mem_realSpan k) x (hXMem x m), fun k =>
    mem_centralizer_of_le_ker (t0.2 _ (ker_ad_isSub a) (inf_le_right.trans (hPpLe _ _ (compatible_of_admissible ⟨hBaseMemX, ker_ad_isSub a, mem_real_kernel_of_operator (k _ hBaseMemX)⟩) fun x b =>
      sub_mem (mem_real_kernel_of_operator (k x b)) (mem_real_kernel_of_operator (k _ hBaseMemX)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => eq_zero_of_cast_eq_zero (killing_nondegenerate_on_real_span t0.1 _ (cast_mem_realSpan m) fun x b =>
    (killing_symm _ _).trans (killing_orth_centralizer hPointCondition x b _ (cast_mem_realSpan k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, hMemIff, fun y m =>
      ⟨tt y (w y m), hXMem y m, fun V v => ((hStepBound D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := exists_killing_orthogonal_projection (L := D.L) U (fun w a k => eq_zero_of_cast_eq_zero (killing_nondegenerate_on_real_span t0.1 _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (hMemIff _).2 fun x a => killing_nondegenerate_on_real_span (top_compatible a) _ mem_realSpan_top fun v _ => ?_, add_sub_cancel _ _⟩
  rw [killing_ad_mulVec_left, killing_orthogonal_extends_to_real_span k _ (hAdImageMem x a v), neg_zero]

end PureShimura2.LinearGroup.DomainOrbitGeometry
