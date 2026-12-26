/- Reading edition
Glues chart morphisms over an open cover, proves pullback squares for the generic fibre,
and shows Weierstrass charts are smooth when the discriminant is a unit, yielding a smooth
integral model.
-/

import P.AbelianHeights.S.SemistableEllipticModelPlan
import P.AbelianHeights.W.WeierstrassJacobianSmoothness

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.smoothIntegralModelExists
open Dual AlgebraicGeometry NumberField Neron2 AbelianVarietyArithmetic Hypotheses Torsion5 MvPolynomial CategoryTheory Limits

private theorem exists_gluing_of_open_cover {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem is_pullback_of_open_cover {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section importedCharts
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : PeriodLatticeRealization.importedCharts Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def chartScalarMap (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem spec_map_chart_scalar_map (k : ι) : AbelianVarietyGalois.specMap2 (chartScalarMap c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def chartEval (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((chartScalarMap c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem spec_map_comp2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    AbelianVarietyGalois.specMap2 (a.comp b) = AbelianVarietyGalois.specMap2 a ≫ AbelianVarietyGalois.specMap2 b := by
  rw [AbelianVarietyGalois.specMap2, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem eq_of_spec_map_eq {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : AbelianVarietyGalois.specMap2 a = AbelianVarietyGalois.specMap2 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem comp_chart_scalar_map_eq {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (AbelianVarietyGalois.specMap2 a ≫ (c.affine k).fromSpec) ≫ Y.hom = AbelianVarietyGalois.specMap2 e) : a.comp (chartScalarMap c k) = e :=
  eq_of_spec_map_eq (by rw [spec_map_comp2, spec_map_chart_scalar_map, ← h, Category.assoc])

private theorem chart_transition_of_spec_map_eq {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : AbelianVarietyGalois.specMap2 a ≫ (c.affine k).fromSpec = AbelianVarietyGalois.specMap2 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (chartScalarMap c k) = b.comp (chartScalarMap c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, hMapA2⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine k) a
  obtain ⟨hl, hMapB⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine l) b
  refine ⟨?_, comp_chart_scalar_map_eq c ?_, fun i => ?_⟩
  · rw [← hMapA2, ← Torsion5.SchemePointEval.preimage_basic_open_iff_is_unit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spec_map_comp2, spec_map_chart_scalar_map, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← hMapA2, ← hMapA2, ← hMapB]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem map_chart_eval2 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (chartEval c O k p) =
      eval₂ ((a.comp (chartScalarMap c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem exists_denominator_chart_eval [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * chartScalarMap c k (algebraMap O K o) = chartEval c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (chartScalarMap c k) (c.ratio k) := by
    have := hp _ (chartScalarMap c k) (Over.homMk (AbelianVarietyGalois.specMap2 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [AbelianVarietyGalois.specMap2, ← spec_map_chart_scalar_map])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, chartEval, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (chartEval c O k) p', map_mul (chartEval c O k) q', ← hp, ← hq, eval₂_add]
    simp only [chartEval, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, chartEval, eval₂Hom_X']
    ring

private theorem exists_affine_chart_preimage (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : PeriodLatticeRealization.ProjectiveChartModel I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.chartEval8 k) = chartEval c O k)
include hα

private theorem map_dehomogenize_eq_chart_eval (k : ι) (p : MvPolynomial ι O) : α k (M.chartEval8 k p) = chartEval c O k p :=
  RingHom.congr_fun (hα k) p

private theorem map_dehomogenize_var (k i : ι) : α k (M.chartEval8 k (X i)) = c.ratio k i :=
  (map_dehomogenize_eq_chart_eval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem map_dehomogenize_const (k : ι) (o : O) : α k (M.chartEval8 k (C o)) = chartScalarMap c k (algebraMap O K o) :=
  (map_dehomogenize_eq_chart_eval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem chart_is_pullback_of_kernel_torsion [Nontrivial O] [IsFractionRing O K]
    (hVanish33 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.chartEval8 k (C o) * s = 0) (k : ι) :
    IsPullback (AbelianVarietyGalois.specMap2 (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.chart2 k ≫ M.space.hom)
      (AbelianVarietyGalois.specMap2 (algebraMap O K)) := by
  rw [M.chartComp, ← spec_map_chart_scalar_map]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.chartEval8 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (map_dehomogenize_const M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (chartScalarMap c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := exists_denominator_chart_eval c O k s
        exact ⟨(M.chartEval8 k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (map_dehomogenize_const M hα k o)).trans (h.trans (map_dehomogenize_eq_chart_eval M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := hVanish33 k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.chartEval8 k).comp C)
    (chartScalarMap c k) (RingHom.ext fun o => (map_dehomogenize_const M hα k o).symm) (nonZeroDivisors O))

private theorem exists_morphism_of_chart_maps : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = AbelianVarietyGalois.specMap2 (α k) ≫ M.chart2 k := by
  refine exists_gluing_of_open_cover _ (exists_affine_chart_preimage c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := chart_transition_of_spec_map_eq c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [map_dehomogenize_const M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [map_dehomogenize_var M hα] using h2 i
  rwa [spec_map_comp2, spec_map_comp2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = AbelianVarietyGalois.specMap2 (α k) ≫ M.chart2 k)
include hj

private theorem preimage_chart_opens_range (k : ι) : j ⁻¹ᵁ (M.chart2 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := exists_affine_chart_preimage c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chart2 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← map_dehomogenize_var M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem is_pullback_of_chart_kernel_torsion [Nontrivial O] [IsFractionRing O K]
    (hVanish33 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.chartEval8 k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (AbelianVarietyGalois.specMap2 (algebraMap O K)) :=
  is_pullback_of_open_cover M.chart2 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_chart_opens_range M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (chart_is_pullback_of_kernel_torsion M hα hVanish33)

end importedCharts

section Cubic
variable {O : Type} [CommRing O]

private theorem weierstrass_polynomial_is_homogeneous2 (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogeneous_component_mem_span_singleton {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def toImportedCharts {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : ProjectiveCoordCover Y ι) : PeriodLatticeRealization.importedCharts Y ι :=
  ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : ComplexSubfield} [Algebra O K] {A : AbelianVariety3 K} {c : ProjectiveCoordCover A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem chart_eval_weierstrass_polynomial_eq_zero (hA : IsCutOutByEquation A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    chartEval (toImportedCharts c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.isAffineOpen_chart k) (RingHom.id _)
  let P : CoordinateFamily A (chartScalarMap (toImportedCharts c) k) := Additive.ofMul (Over.homMk
    (AbelianVarietyGalois.specMap2 (RingHom.id _) ≫ (c.isAffineOpen_chart k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (AbelianVarietyGalois.specMap2 (RingHom.id _) ≫ ·) (spec_map_chart_scalar_map (toImportedCharts c) k).symm).trans
        ((spec_map_comp2 (RingHom.id _) (chartScalarMap (toImportedCharts c) k)).symm.trans
          (congrArg AbelianVarietyGalois.specMap2 (RingHom.id_comp _))))))
  have h1 : c.FieldInequalityAt P.schemeHom fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (chartScalarMap (toImportedCharts c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem map_mem_chart_ideal_of_chart_eval_eq_zero (hA : IsCutOutByEquation A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : chartEval (toImportedCharts c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.chart2 c hP k
  have hk' := hk.2 u
  have r := Torsion5.SchemePointEval.rep (c.isAffineOpen_chart k) hk'
  have hc : (Torsion5.SchemePointEval.evalRingHom2 hk').comp (chartScalarMap (toImportedCharts c) k) = π.comp C :=
    comp_chart_scalar_map_eq (toImportedCharts c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have hRatioEq : (fun i => Torsion5.SchemePointEval.evalRingHom2 hk' ((toImportedCharts c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.schemeHom (c.U k) (c.t k i) := hy u i
    exact (Torsion5.SchemePointEval.ev_eq_eval_hom hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc hRatioEq).symm.trans
      ((map_chart_eval2 (toImportedCharts c) O (Torsion5.SchemePointEval.evalRingHom2 hk') p).symm.trans ((congrArg (Torsion5.SchemePointEval.evalRingHom2 hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem exists_nonzero_mul_mem_span_of_map_mem {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, denomA, hDenomANzd, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, denomB, hDenomBNzd, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have hMapA2 : map (algebraMap O F) a' = a * C (algebraMap O F denomA) := by rw [← map_C]; exact ha.symm
  have hMapB : map (algebraMap O F) b' = b * C (algebraMap O F denomB) := by rw [← map_C]; exact hb.symm
  refine ⟨denomA * denomB, mul_mem hDenomANzd hDenomBNzd, ?_⟩
  have e : C (denomA * denomB) * p = C denomB * a' * f + C denomA * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, hMapA2, hMapB, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem chart_ring_quotient_presentation (hS : WeierstrassChartSmooth) (hΔ : IsUnit W.Δ)
    (M : PeriodLatticeRealization.ProjectiveChartModel (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.chartEval8 k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.chartEval8 k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.chartEval8 k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.jet_block_map_eq_top k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.eq_zero_of_vanishing_at_finite_set k _ (Ideal.subset_span rfl)
      · show M.chartEval8 k (X k - 1) = 0
        rw [map_sub, M.evalSelf, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem smooth_chart_of_unit_discriminant (hS : WeierstrassChartSmooth) (hΔ : IsUnit W.Δ) (M : PeriodLatticeRealization.ProjectiveChartModel (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.chart2 k ≫ M.space.hom) := by
  rw [M.chartComp, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact chart_ring_quotient_presentation hS hΔ M k

end Cubic

attribute [local instance] PeriodLatticeRealization.ProjectiveChartModel.commRing

theorem weierstrass_model_of_unit_discriminant : smoothIntegralModelExists := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := PeriodLatticeRealization.ProjectiveChartModel.nonempty_chartModel_of_homogeneous _ (homogeneous_component_mem_span_singleton (weierstrass_polynomial_is_homogeneous2 W))
  have hIdealVanish : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, chartEval (toImportedCharts c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (chartEval (toImportedCharts c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (chart_eval_weierstrass_polynomial_eq_zero hA k)) hp
  choose α hα using fun k => M.lift k _ (chartEval (toImportedCharts c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (hIdealVanish k)
  obtain ⟨j, hj⟩ := exists_morphism_of_chart_maps M hα
  have hVanish33 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.chartEval8 k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.jet_block_map_eq_top k s
    obtain ⟨o, ho, hm⟩ := exists_nonzero_mul_mem_span_of_map_mem k W.polynomial p
      (map_mem_chart_ideal_of_chart_eval_eq_zero hA k p ((map_dehomogenize_eq_chart_eval M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.chartEval8 k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.eq_zero_of_vanishing_at_finite_set k _ (Ideal.subset_span rfl)
    · show M.chartEval8 k (X k - 1) = 0
      rw [map_sub, M.evalSelf, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.chart2 M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (smooth_chart_of_unit_discriminant Dual.weierstrass_chart_smooth hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.chartEval8 k).comp C).toAlgebra
    haveI := chart_ring_quotient_presentation Dual.weierstrass_chart_smooth hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, hOEq⟩ := hVanish33 k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact hOEq)
  have hReduced : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, hReduced, is_pullback_of_chart_kernel_torsion M hα hj hVanish33, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : AbelianVarietyGalois.specMap2 (Torsion5.SchemePointEval.evalRingHom2 hk) ≫ ((toImportedCharts c).affine k).fromSpec = P.schemeHom :=
    Torsion5.SchemePointEval.rep ((toImportedCharts c).affine k) hk
  have hc : (Torsion5.SchemePointEval.evalRingHom2 hk).comp (chartScalarMap (toImportedCharts c) k) = e :=
    comp_chart_scalar_map_eq (toImportedCharts c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (Torsion5.SchemePointEval.evalRingHom2 hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.schemeHom ≫ j = (AbelianVarietyGalois.specMap2 (Torsion5.SchemePointEval.evalRingHom2 hk) ≫ ((toImportedCharts c).affine k).fromSpec) ≫ j := by rw [r]
      _ = AbelianVarietyGalois.specMap2 (Torsion5.SchemePointEval.evalRingHom2 hk) ≫ (((toImportedCharts c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = AbelianVarietyGalois.specMap2 (Torsion5.SchemePointEval.evalRingHom2 hk) ≫ (AbelianVarietyGalois.specMap2 (α k) ≫ M.chart2 k) :=
        congrArg (fun g => AbelianVarietyGalois.specMap2 (Torsion5.SchemePointEval.evalRingHom2 hk) ≫ g) (hj k)
      _ = AbelianVarietyGalois.specMap2 ((Torsion5.SchemePointEval.evalRingHom2 hk).comp (α k)) ≫ M.chart2 k := by
        exact ((congrArg (· ≫ M.chart2 k) (spec_map_comp2 (Torsion5.SchemePointEval.evalRingHom2 hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (Torsion5.SchemePointEval.evalRingHom2 hk) (map_dehomogenize_const M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, Torsion5.SchemePointEval.ev_eq_eval_hom hk]
    exact congrArg (y k * Torsion5.SchemePointEval.evalRingHom2 hk ·) (map_dehomogenize_var M hα k i).symm

end ArithmeticCore.AbelianHeights2.Semistable2.smoothIntegralModelExists

namespace ArithmeticCore.AbelianHeights2.Semistable2

theorem smooth_integral_model_exists_holds : smoothIntegralModelExists := smoothIntegralModelExists.weierstrass_model_of_unit_discriminant

end ArithmeticCore.AbelianHeights2.Semistable2
