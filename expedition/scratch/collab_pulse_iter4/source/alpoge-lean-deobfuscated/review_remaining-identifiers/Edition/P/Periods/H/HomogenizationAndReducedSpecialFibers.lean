/- Reading edition
Uses homogenization and evaluation of constant sections to transfer chart relations to
geometric points and establish reducedness of special fibers under a local criterion.
-/

import P.Periods.G.GenericFiberAndSpecialPointLocalRings
import P.AdditionalResults.N.NineteenModuleImportBundle

namespace PeriodLatticeRealization

open AbelianVarietyGalois CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {ι : Type} {c : importedCharts A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def homogenize17 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

theorem homogenize_isHomogeneous8 (k : ι) {n : ℕ} {p : MvPolynomial ι S} (h : p.totalDegree < n) :
    (homogenize17 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

theorem eval_homogenizeOn_of_eq_one (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ) (p : MvPolynomial ι S) :
    eval₂ e x (homogenize17 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [homogenize17, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

theorem eval_homogenizeOn_of_eq_zero (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (homogenize17 k n p) = 0 := by
  rw [homogenize17, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

theorem eval_smul_of_isHomogeneous14 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

theorem ev_eq_eval_ring_hom {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = Torsion5.SchemePointEval.evalRingHom2 h s :=
  Torsion5.SchemePointEval.ev_eq_eval_hom h s

noncomputable def globalSectionsMap (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

theorem fromSpec_comp_eq (hU : IsAffineOpen U) : hU.fromSpec ≫ g = specMap2 (globalSectionsMap g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

theorem ev_constants_eq_base_map {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R} (he : P ≫ g = specMap2 e) (a : S) :
    ev P U (globalSectionsMap g U a) = e a :=
  (Torsion5.AdditionRelationLift.ev_app_le hP g (U := ⊤) le_top _).trans (he ▸ Torsion5.AdditionRelationLift.evTop e a)

theorem isUnit_germ {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (globalSectionsMap g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

theorem isReduced_pullback_quotient (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (specMap2 σ) (specMap2 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) := (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

theorem isReduced_pullback_of_local_radical (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (globalSectionsMap g U)).IsRadical) :
    IsReduced (pullback g (specMap2 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [fromSpec_comp_eq]
  exact isReduced_pullback_quotient _ I (h y)

end

theorem IsIntegralModel.point_comp_structure_map3 (h : IsIntegralModel c G j) {F : Type} [Field F] {i : K →+* F} (P : CoordinateFamily A i) :
    (P.schemeHom ≫ j) ≫ G.hom = specMap2 (i.comp O.subtype) := by
  rw [Category.assoc, h.generic2.w, ← Category.assoc, show P.schemeHom ≫ A.X.hom = specMap2 i from Over.w P.hom,
    ← Spec.map_comp]
  rfl

theorem IsIntegralModel.aeval_homogenized_relation_eq_zero (h : IsIntegralModel c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F) (P : CoordinateFamily A i) x,
      c.IsChartCoordinates P.schemeHom x → x k = 1 → ∀ p, ev (P.schemeHom ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n) (hq : q.totalDegree < n * m)
    (e : φ p ^ m = globalSectionsMap G.hom U π * φ q) (P : GeometricPoint2 A) (y : ι → AlgNumbers) (hy : c.IsChartCoordinates P.schemeHom y) :
    aeval y (map O.subtype (homogenize17 k n p ^ m - C π * homogenize17 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_homogenizeOn_of_eq_zero _ hk hp, eval_homogenizeOn_of_eq_zero _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.IsChartCoordinates P.schemeHom fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.schemeHom ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [ev, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (Torsion5.SchemePointEval.evalRingHom2 hP) e
  rw [map_pow, map_mul, ← ev_eq_eval_ring_hom, ← ev_eq_eval_ring_hom, ← ev_eq_eval_ring_hom, h₁, h₁,
    ev_constants_eq_base_map _ hP (h.point_comp_structure_map3 P)] at h₂
  have h₃ := eval_smul_of_isHomogeneous14 ((algebraMap K AlgNumbers).comp O.subtype)
    (((homogenize_isHomogeneous8 k hp).pow m).sub ((homogenize_isHomogeneous8 k hq).C_mul π)) (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_homogenizeOn_of_eq_one _ (by exact inv_mul_cancel₀ hk),
    eval_homogenizeOn_of_eq_one _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem IsIntegralModel.isReduced_special_fiber [IsDiscreteValuationRing O] (h : IsIntegralModel c G j) {π : O.toSubring}
    (hπ : Irreducible π) (law : HasLocalLawAllExtensions c O.toSubring π) :
    IsReduced (pullback G.hom (specMap2 (IsLocalRing.residue O))) := by
  refine isReduced_pullback_of_local_radical G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, hChart⟩ := h.toChartAtlas y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (isUnit_germ G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.generic2.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := exists_special_point_local_model h.generic2 hj
  let P : CoordinateFamily A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.schemeHom ≫ j = specMap2 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ : ⊤ ≤ (P.schemeHom ≫ j) ⁻¹ᵁ U ∧ ∀ s, ev (P.schemeHom ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ Torsion5.SchemePointEval.ev_spec_map_from_spec hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.schemeHom ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.IsChartCoordinates P.schemeHom x := by
    have h₄ : ev P.schemeHom (c.domain k) (c.ratio k k) = 1 := by rw [c.ratio_self2, ev_eq_eval_ring_hom h₃, map_one]
    exact ⟨fun i => ev P.schemeHom (c.domain k) (c.ratio k i), h₄, k, h₃, by simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := hChart F _ P _ hx h₄
  have hg : IsContentGenerator R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (homogenize_isHomogeneous8 k hp) (homogenize_isHomogeneous8 k hq)
    (h.aeval_homogenized_relation_eq_zero hChart hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (ev_constants_eq_base_map G.hom h₁ (h.point_comp_structure_map3 P) π)
  have h₈ := (eval_homogenizeOn_of_eq_one _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (globalSectionsMap G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end PeriodLatticeRealization
