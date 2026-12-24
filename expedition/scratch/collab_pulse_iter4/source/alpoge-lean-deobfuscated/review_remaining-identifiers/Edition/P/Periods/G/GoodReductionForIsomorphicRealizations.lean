/- Reading edition
Transfers good reduction across isomorphisms to characterize it away from primes above two
for abelian varieties realizing a standard certificate.
-/

import P.Periods.P.PadicThetaCriterionForGoodReduction
import P.Periods.T.TorsionClassLatticeCriterion
import P.Periods.A.AbelianVarietyIsomorphismFromCharts

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix AbelianVarietyGalois

variable {g k m n : ℕ} {K : ComplexSubfield}

def ThetaCertificate.IsGaloisFixed (c : ThetaCertificate g k m) (γ : RingAut AlgNumbers) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * certificateDenominator g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem ThetaCertificate.IsValidCertificate2.exists_realization [NumberField K] {c : ThetaCertificate g k m} (v : c.IsValidCertificate2 K n) :
    ∃ A : AbelianVariety3 K, dim A = g ∧ c.PresentsVariety A ∧ ∀ w, ¬ placeDividesInt w 2 → (GoodReduction3 A w ↔
      ∀ E : CoordinateRankEmbedding w, HasDominantRepresentative E.e c.thetaNullValue ∧ ∀ s : absoluteGaloisGroup K, ActsByResiduePower E.e 1 s.1 → c.IsGaloisFixed s.1) := by
  obtain ⟨e, Ω, κ, hOmegaPos, hKappaNe, table⟩ := v.is_theta_value_table
  have k₀ := v.ne_zero
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : scaledShiftPoint (certificateDenominator g k) (up (0 : LayeredIndex (Fin g) (16 * k * certificateDenominator g k))) = 0 :=
    (congrArg _ latticePoint_zero).trans (smul_zero _)
  have hy (b) : PeriodLatticeRealization.thetaNullValue 8 Ω b = κ * e (c.thetaNullValue b) := by
    obtain ⟨b', q⟩ := exists_rescaled_characteristic (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_const_eq_translate hOmegaPos, translateWitt, sym_zero_right, zero_add, torsionPoint_eq_inv_smul b', q,
      show localShiftPoint ((2 * k) • up b) = (2 * k) • localShiftPoint (up b) from map_nsmul (latticeHom g) _ _, PeriodLatticeRealization.thetaNullValue, torsionPoint_eq_inv_smul]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := periodRepresentationOfLattice hOmegaPos k₀ (L := c.classLattice) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_theta_basis hKappaNe M₀ (dvd_mul_right _ _) (fun b => by
    rw [show PeriodLatticeRealization.thetaNullValue 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ hKappaNe]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.hSpan35.trans (by
      simp only [c.class_iff_mem_scaled_lattice k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have cone := @h.span_relations_iff _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := hOmegaPos.exists_differential_equiv_rat
  have hValueUp (l) {a} (q : 16 • a = scaledShiftPoint (certificateDenominator g k) (up l)) : LatticeDescription e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have hOrigin : LatticeDescription e c.origin (f 0) := by
    simpa only [origin, map_zero] using hValueUp 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : AbelianVarietyGalois.Invariant2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, hTSpec, coord, hCoordSpec⟩ := galois_action_criterion K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨hOrigin.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.hLattice10.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.hLattice10.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
  have rep (Q : GeometricPoint2 A) : ∃ a, CoordinateFamily.map A e rfl Q = F.exp (T (P a)) :=
    ((F.uniformization2.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have hLift (l x) (hl : up l = (4 * certificateDenominator g k) • x) : ∃ R : GeometricPoint2 A,
      CoordinateFamily.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • latticeHom g x))) ∧ ∀ γ : absoluteGaloisGroup K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (certificateDenominator g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := hValueUp l (a := (4 : ℝ)⁻¹ • latticeHom g x) (by
      rw [scaledShiftPoint, hl, show localShiftPoint (_ • x) = _ • latticeHom g x from map_nsmul (latticeHom g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (hTSpec _ _ y).imp fun R hR => ⟨hR, fun γ => hCoordSpec R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 hOrigin, fun y => ?_⟩, fun w odd =>
    (F.good_reduction_iff_enumeration k₀ ⟨hOmegaPos, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, hKappaNe, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun hArg Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have equations3 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.equations3, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (equations3 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (equations3 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : LatticeDescription e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (hTSpec _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact mem_periodLattice_iff.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := mem_periodLattice_iff.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := hLift l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.classLattice, ∃ R : GeometricPoint2 A,
        CoordinateFamily.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • latticeHom g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := reduce2 (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : LayeredIndex (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := exists_rescaled_characteristic (s := 4 * certificateDenominator g k) (t := 16 * k * certificateDenominator g k) (by positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := hLift l _ hl
        refine ⟨R, ?_, (iff γ).2 (hArg l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • latticeHom g u = k • latticeHom g u by module,
            (ker _).2 ((mem (k • latticeHom g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem Isomorphic2.good_reduction_of_isomorphic {A B : AbelianVariety3 K} (i : Isomorphic2 A B) {w : FinitePlace6 K} (h : GoodReduction3 B w) : GoodReduction3 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg CoordinateFamily.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change specOverMap _ (galois_comp_algebra_map γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem ThetaCertificate.IsValidCertificate2.good_reduction_iff_enumeration [NumberField K] {c : ThetaCertificate g k m} (v : c.IsValidCertificate2 K n) {A : AbelianVariety3 K}
    (d : c.PresentsVariety A) (w : FinitePlace6 K) (h : ¬ placeDividesInt w 2) : GoodReduction3 A w ↔
      ∀ E : CoordinateRankEmbedding w, HasDominantRepresentative E.e c.thetaNullValue ∧ ∀ s : absoluteGaloisGroup K, ActsByResiduePower E.e 1 s.1 → c.IsGaloisFixed s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.exists_realization
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(isomorphic_of_same_chart_points b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).good_reduction_of_isomorphic,
    (isomorphic_of_same_chart_points a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).good_reduction_of_isomorphic⟩ (good w h)

end PeriodLatticeRealization
