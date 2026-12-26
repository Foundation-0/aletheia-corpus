/- Reading edition
Builds affine chart data over a field and glues ratio polynomials over a valuation subring
into a flat model, proving chart maps are injective, flat and pullbacks, yielding an
integral model over the valuation ring.
-/

import P.Periods.I.IntegralModelAndDivisionCompatibility
import P.Periods.P.ProjectiveChartsFromHomogeneousIdealsPart2
import P.AdditionalResults.N.NineteenModuleImportBundle

namespace PeriodLatticeRealization

open AbelianVarietyGalois CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem exists_glue_of_spec_compatible {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem isPullback_of_open_cover {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section importedCharts
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : importedCharts Y ι)
  (O : ValuationSubring K)

private noncomputable def importedCharts.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem importedCharts.specMap_const_eq (k : ι) : specMap2 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private noncomputable def importedCharts.chartEvalHom2 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem specMap_comp {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMap2 (a.comp b) = specMap2 a ≫ specMap2 b := by
  rw [specMap2, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem specMap_injective {S : Type} [CommRing S] {a b : R →+* S} (h : specMap2 a = specMap2 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem importedCharts.comp_const_eq_of_spec {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (specMap2 a ≫ (c.affine k).fromSpec) ≫ Y.hom = specMap2 e) : a.comp (c.const k) = e :=
  specMap_injective (by rw [specMap_comp, c.specMap_const_eq, ← h, Category.assoc])

private theorem importedCharts.ratio_compatible_of_spec_eq {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : specMap2 a ≫ (c.affine k).fromSpec = specMap2 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, hAffineSpec⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine k) a
  obtain ⟨hl, hMapB⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine l) b
  refine ⟨?_, c.comp_const_eq_of_spec ?_, fun i => ?_⟩
  · rw [← hAffineSpec, ← Torsion5.SchemePointEval.preimage_basic_open_iff_is_unit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, specMap_comp, c.specMap_const_eq, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← hAffineSpec, ← hAffineSpec, ← hMapB]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem importedCharts.chartEvalHom_comp_apply {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.chartEvalHom2 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem importedCharts.exists_pow_mul_eval_eq_zero {k : ι} {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : c.chartEvalHom2 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.chartEvalHom2 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, hMapB⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine l) b
  have hk : ⊤ ≤ (specMap2 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (Torsion5.SchemePointEval.preimage_basic_open_iff_is_unit hl (c.ratio l k)).2 ((hMapB _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.ratio_compatible_of_spec_eq (Torsion5.SchemePointEval.rep (c.affine k) hk).symm
  have : b (c.chartEvalHom2 O l p) = 0 := by
    rw [c.chartEvalHom_comp_apply, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i => _ from funext h2,
      Torsion5.eval2_smul_of_homogeneous hp, ← c.chartEvalHom_comp_apply, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

private noncomputable def importedCharts.chartIdeal2 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.chartEvalHom2 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem importedCharts.homogeneous_component_mem_ideal : ∀ p ∈ c.chartIdeal2 O, ∀ n, homogeneousComponent n p ∈ c.chartIdeal2 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem importedCharts.value_eq_zero_of_mem_ideal (k : ι) : ∀ p ∈ c.chartIdeal2 O, c.chartEvalHom2 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.chartEvalHom2 O k))).2 (fun _ hx => hx.2 k) hp

private theorem importedCharts.exists_scaled_value_eq (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.chartEvalHom2 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := Torsion5.SchemePointEval.ev_spec_map_from_spec (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (specMap2 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [specMap2, ← c.specMap_const_eq])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, importedCharts.chartEvalHom2, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [importedCharts.chartEvalHom2, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, importedCharts.chartEvalHom2, eval₂Hom_X']
    ring

variable {c O} (M : ProjectiveChartModel (c.chartIdeal2 O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.chartEval8 k) = c.chartEvalHom2 O k)
include hα

private theorem modelEval_eq_chartEval (k : ι) (p : MvPolynomial ι O) : α k (M.chartEval8 k p) = c.chartEvalHom2 O k p :=
  RingHom.congr_fun (hα k) p

private theorem chart_eval_X2 (k i : ι) : α k (M.chartEval8 k (X i)) = c.ratio k i :=
  (modelEval_eq_chartEval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem chart_eval_C2 (k : ι) (o : O) : α k (M.chartEval8 k (C o)) = c.const k o :=
  (modelEval_eq_chartEval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem chart_ring_hom_injective [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.jet_block_map_eq_top k s
  choose N hN using c.exists_pow_mul_eval_eq_zero O hp ((modelEval_eq_chartEval M hα k p).symm.trans hs)
  have := M.eq_zero_of_vanishing_at_finite_set k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_, ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ => Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.chartEvalHom2 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _, mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.evalSelf, one_pow, one_mul] at this

private theorem chart_flat_over_base [Fintype ι] (k : ι) : Flat (M.chart2 k ≫ M.space.hom) := by
  rw [M.chartComp, Flat.SpecMap_iff]
  let := ((M.chartEval8 k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← chart_eval_C2 M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact chart_ring_hom_injective M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem isPullback_chart [Fintype ι] (k : ι) : IsPullback (specMap2 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.chart2 k ≫ M.space.hom) (specMap2 O.subtype) := by
  rw [M.chartComp, ← c.specMap_const_eq]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.chartEval8 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (chart_eval_C2 M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.exists_scaled_value_eq O k s
        exact ⟨(M.chartEval8 k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (chart_eval_C2 M hα k o)).trans (h.trans (modelEval_eq_chartEval M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (chart_ring_hom_injective M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.chartEval8 k).comp C)
    (c.const k) (RingHom.ext fun o => (chart_eval_C2 M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem importedCharts.exists_chart_cover_point (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem exists_map_to_model : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = specMap2 (α k) ≫ M.chart2 k := by
  refine exists_glue_of_spec_compatible _ c.exists_chart_cover_point _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.ratio_compatible_of_spec_eq (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [chart_eval_C2 M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [chart_eval_X2 M hα] using h2 i
  rwa [specMap_comp, specMap_comp, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = specMap2 (α k) ≫ M.chart2 k)
include hj

private theorem preimage_chart_range_eq (k : ι) : j ⁻¹ᵁ (M.chart2 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.exists_chart_cover_point x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chart2 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← chart_eval_X2 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem isPullback_model [Fintype ι] : IsPullback j Y.hom M.space.hom (specMap2 O.subtype) :=
  isPullback_of_open_cover M.chart2 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_chart_range_eq M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (isPullback_chart M hα)

end importedCharts

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {ι : Type} {c : importedCharts A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem exists_integral_model_over_valuation [Fintype ι] (c : importedCharts A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), IsIntegralModel c G j := by
  obtain ⟨M⟩ := ProjectiveChartModel.nonempty_chartModel_of_homogeneous _ (c.homogeneous_component_mem_ideal O)
  choose α hα using fun k => M.lift k _ (c.chartEvalHom2 O k) ((eval₂Hom_X' _ _ _).trans (c.ratio_self2 k)) (c.value_eq_zero_of_mem_ideal O k)
  obtain ⟨j, hj⟩ := exists_map_to_model M hα
  have hDomainTop : ∀ {F : Type} [Field F] {i : K →+* F} (P : CoordinateFamily A i) {k}, ⊤ ≤ P.schemeHom ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, ev P.schemeHom _ s = a s) ∧ specMap2 (a.comp (α k)) ≫ M.chart2 k = P.schemeHom ≫ j ∧
        ∀ p, a (α k (M.chartEval8 k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := Torsion5.SchemePointEval.rep (c.affine k) hk
    refine ⟨Torsion5.SchemePointEval.evalRingHom2 hk, Torsion5.SchemePointEval.ev_eq_eval_hom hk, ?_, fun p => ?_⟩
    · rw [specMap_comp, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [modelEval_eq_chartEval M hα, c.chartEvalHom_comp_apply, c.comp_const_eq_of_spec ((congrArg (· ≫ _) r).trans (Over.w P.hom))]
  have chart2 : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.IsChartCoordinates P x → ∀ k, x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * ev P _ (c.ratio k l) := fun h k hk =>
    have := Torsion5.ProjectiveCoordCover.FieldInequalityAt.chart2 ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self2, c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, isPullback_model M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩, fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.chart2 M.cover) (chart_flat_over_base M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.chart2 k ''ᵁ ⊤) := (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.chart2 k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := Torsion5.factor_through_open_immersion _ hU
    have hk : ⊤ ≤ P.schemeHom ⁻¹ᵁ c.domain k := by
      rw [← preimage_chart_range_eq M hα hj, ← Scheme.Hom.comp_preimage, ← hQ, ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (specMap2 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := hDomainTop P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← specMap_comp] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.ratio_self2, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩, one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← chart_eval_X2 M hα]
    exact (RingHom.congr_fun (specMap_injective h1) _).symm ▸ (φ (M.chartEval8 k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := chart2 hx k hk
    obtain ⟨a, ha, h3, h4⟩ := hDomainTop P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.jet_block_map_eq_top k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show ev P.schemeHom _ (c.ratio k l) = x l / 1 * (1 / x k) by rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨specMap2 ((a.comp (α k)).codRestrict R mem) ≫ M.chart2 k, by
      rw [← Category.assoc, ← specMap_comp]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.chart2 k ''ᵁ ⊤, k, (Torsion5.immersionSectionHom _).comp (M.chartEval8 k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (Torsion5.immersion_section_hom_surjective _).comp fun s => ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.jet_block_map_eq_top k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, preimage_chart_range_eq M hα hj]
    · obtain ⟨hk', hx'⟩ := chart2 hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := hDomainTop P hk'
      rw [← h3]
      refine ((Torsion5.ev_immersion_section_hom _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end PeriodLatticeRealization
