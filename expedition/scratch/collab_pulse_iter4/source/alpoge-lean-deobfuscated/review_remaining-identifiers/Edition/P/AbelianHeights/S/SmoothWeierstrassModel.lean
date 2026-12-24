/- Reading edition
Glues affine chart morphisms and pullbacks over open covers to identify generic fibers of
projective models, then constructs a smooth integral model for a projective Weierstrass
curve with unit discriminant.
-/

import P.AbelianHeights.G.GoodReductionAbelianVarietyStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AlgebraicGeometry NumberField Neron2 AbelianVarietyArithmetic Hypotheses Torsion5 MvPolynomial CategoryTheory Limits

private theorem exists_glue_hom {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem isPullback_of_openCover2 {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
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

private def chartBaseMap (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem specMap_chartBaseMap (k : ι) : AbelianVarietyGalois.specMap2 (chartBaseMap c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def chartEval (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((chartBaseMap c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem specMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    AbelianVarietyGalois.specMap2 (a.comp b) = AbelianVarietyGalois.specMap2 a ≫ AbelianVarietyGalois.specMap2 b := by
  rw [AbelianVarietyGalois.specMap2, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem specMap_injective {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : AbelianVarietyGalois.specMap2 a = AbelianVarietyGalois.specMap2 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem comp_chartBaseMap_eq {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (AbelianVarietyGalois.specMap2 a ≫ (c.affine k).fromSpec) ≫ Y.hom = AbelianVarietyGalois.specMap2 e) : a.comp (chartBaseMap c k) = e :=
  specMap_injective (by rw [specMap_comp, specMap_chartBaseMap, ← h, Category.assoc])

private theorem chart_transition_relations {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : AbelianVarietyGalois.specMap2 a ≫ (c.affine k).fromSpec = AbelianVarietyGalois.specMap2 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (chartBaseMap c k) = b.comp (chartBaseMap c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, hMapA2⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine k) a
  obtain ⟨hl, hMapB⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine l) b
  refine ⟨?_, comp_chartBaseMap_eq c ?_, fun i => ?_⟩
  · rw [← hMapA2, ← Torsion5.SchemePointEval.preimage_basic_open_iff_is_unit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, specMap_comp, specMap_chartBaseMap, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← hMapA2, ← hMapA2, ← hMapB]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem map_chartEval {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (chartEval c O k p) =
      eval₂ ((a.comp (chartBaseMap c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem exists_clear_denom_chart [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * chartBaseMap c k (algebraMap O K o) = chartEval c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (chartBaseMap c k) (c.ratio k) := by
    have := hp _ (chartBaseMap c k) (Over.homMk (AbelianVarietyGalois.specMap2 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [AbelianVarietyGalois.specMap2, ← specMap_chartBaseMap])) hk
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

private theorem exists_chart_preimage (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : PeriodLatticeRealization.ProjectiveChartModel I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.chartEval8 k) = chartEval c O k)
include hα

private theorem map_modelCoord_eq_chartEval (k : ι) (p : MvPolynomial ι O) : α k (M.chartEval8 k p) = chartEval c O k p :=
  RingHom.congr_fun (hα k) p

private theorem map_modelCoord_X (k i : ι) : α k (M.chartEval8 k (X i)) = c.ratio k i :=
  (map_modelCoord_eq_chartEval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem map_modelCoord_C (k : ι) (o : O) : α k (M.chartEval8 k (C o)) = chartBaseMap c k (algebraMap O K o) :=
  (map_modelCoord_eq_chartEval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem isPullback_chart [Nontrivial O] [IsFractionRing O K]
    (hKerAnnihilated : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.chartEval8 k (C o) * s = 0) (k : ι) :
    IsPullback (AbelianVarietyGalois.specMap2 (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.chart2 k ≫ M.space.hom)
      (AbelianVarietyGalois.specMap2 (algebraMap O K)) := by
  rw [M.chartComp, ← specMap_chartBaseMap]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.chartEval8 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (map_modelCoord_C M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (chartBaseMap c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := exists_clear_denom_chart c O k s
        exact ⟨(M.chartEval8 k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (map_modelCoord_C M hα k o)).trans (h.trans (map_modelCoord_eq_chartEval M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := hKerAnnihilated k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.chartEval8 k).comp C)
    (chartBaseMap c k) (RingHom.ext fun o => (map_modelCoord_C M hα k o).symm) (nonZeroDivisors O))

private theorem exists_generic_fiber_hom : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = AbelianVarietyGalois.specMap2 (α k) ≫ M.chart2 k := by
  refine exists_glue_hom _ (exists_chart_preimage c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := chart_transition_relations c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [map_modelCoord_C M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [map_modelCoord_X M hα] using h2 i
  rwa [specMap_comp, specMap_comp, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = AbelianVarietyGalois.specMap2 (α k) ≫ M.chart2 k)
include hj

private theorem preimage_model_chart_eq (k : ι) : j ⁻¹ᵁ (M.chart2 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := exists_chart_preimage c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chart2 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← map_modelCoord_X M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem isPullback_generic_fiber [Nontrivial O] [IsFractionRing O K]
    (hKerAnnihilated : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.chartEval8 k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (AbelianVarietyGalois.specMap2 (algebraMap O K)) :=
  isPullback_of_openCover2 M.chart2 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_model_chart_eq M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (isPullback_chart M hα hKerAnnihilated)

end importedCharts

section Cubic
variable {O : Type} [CommRing O]

private theorem weierstrass_polynomial_isHomogeneous (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogComponent_mem_span_singleton {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def toImportedCharts {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : ProjectiveCoordCover Y ι) : PeriodLatticeRealization.importedCharts Y ι :=
  ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : ComplexSubfield} [Algebra O K] {A : AbelianVariety3 K} {c : ProjectiveCoordCover A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem chartEval_weierstrass_eq_zero (hA : IsCutOutByEquation A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    chartEval (toImportedCharts c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.isAffineOpen_chart k) (RingHom.id _)
  let P : CoordinateFamily A (chartBaseMap (toImportedCharts c) k) := Additive.ofMul (Over.homMk
    (AbelianVarietyGalois.specMap2 (RingHom.id _) ≫ (c.isAffineOpen_chart k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (AbelianVarietyGalois.specMap2 (RingHom.id _) ≫ ·) (specMap_chartBaseMap (toImportedCharts c) k).symm).trans
        ((specMap_comp (RingHom.id _) (chartBaseMap (toImportedCharts c) k)).symm.trans
          (congrArg AbelianVarietyGalois.specMap2 (RingHom.id_comp _))))))
  have h1 : c.FieldInequalityAt P.schemeHom fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (chartBaseMap (toImportedCharts c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem mem_chart_ideal_of_chartEval_zero (hA : IsCutOutByEquation A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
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
  have hc : (Torsion5.SchemePointEval.evalRingHom2 hk').comp (chartBaseMap (toImportedCharts c) k) = π.comp C :=
    comp_chartBaseMap_eq (toImportedCharts c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have hRatioEq : (fun i => Torsion5.SchemePointEval.evalRingHom2 hk' ((toImportedCharts c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.schemeHom (c.U k) (c.t k i) := hy u i
    exact (Torsion5.SchemePointEval.ev_eq_eval_hom hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc hRatioEq).symm.trans
      ((map_chartEval (toImportedCharts c) O (Torsion5.SchemePointEval.evalRingHom2 hk') p).symm.trans ((congrArg (Torsion5.SchemePointEval.evalRingHom2 hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem exists_mul_mem_chart_ideal {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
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

private theorem smooth_weierstrass_model_chart (hS : WeierstrassChartSmooth) (hΔ : IsUnit W.Δ) (M : PeriodLatticeRealization.ProjectiveChartModel (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.chart2 k ≫ M.space.hom) := by
  rw [M.chartComp, HasRingHomProperty.Spec_iff (P := @Smooth)]
  let := ((M.chartEval8 k).comp C).toAlgebra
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

end Cubic

theorem smooth_weierstrass_model : WeierstrassModelCriterion := by
  intro hS K _ W A c hΔ hA
  obtain ⟨M⟩ := PeriodLatticeRealization.ProjectiveChartModel.nonempty_chartModel_of_homogeneous _ (homogComponent_mem_span_singleton (weierstrass_polynomial_isHomogeneous W))
  have hIdealVanish : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, chartEval (toImportedCharts c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (chartEval (toImportedCharts c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (chartEval_weierstrass_eq_zero hA k)) hp
  choose α hα using fun k => M.lift k _ (chartEval (toImportedCharts c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (hIdealVanish k)
  obtain ⟨j, hj⟩ := exists_generic_fiber_hom M hα
  have hKerAnnihilated : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.chartEval8 k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.jet_block_map_eq_top k s
    obtain ⟨o, ho, hm⟩ := exists_mul_mem_chart_ideal k W.polynomial p
      (mem_chart_ideal_of_chartEval_zero hA k p ((map_modelCoord_eq_chartEval M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.chartEval8 k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.eq_zero_of_vanishing_at_finite_set k _ (Ideal.subset_span rfl)
    · show M.chartEval8 k (X k - 1) = 0
      rw [map_sub, M.evalSelf, map_one, sub_self]
  have := M.proper
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  have smooth : Smooth M.space.hom :=
    IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers (Fin 3) _ M.chart2 M.cover) (smooth_weierstrass_model_chart hS hΔ M)
  exact ⟨⟨M.space.left, M.space.hom, smooth, inferInstance, inferInstance, j, isPullback_generic_fiber M hα hj hKerAnnihilated⟩, M.proper⟩

end ArithmeticCore.AbelianHeights2.Dual
