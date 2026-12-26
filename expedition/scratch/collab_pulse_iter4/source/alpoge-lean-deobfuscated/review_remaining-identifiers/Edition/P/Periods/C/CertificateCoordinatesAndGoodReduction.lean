/- Reading edition
Relates Galois fixation of torsion to ratios of certificate coordinates and characterizes
a certificate condition at 3x using good reduction at places where 3x is a unit.
-/

import P.Periods.C.ComputableGoodReductionEnumeration
import P.Periods.L.LevelNineGoodReductionCriterion

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix AbelianVarietyGalois NumberField

variable {g k m n : ℕ} {K : ComplexSubfield}

theorem up_injective : Function.Injective (up : LayeredIndex (Fin g) m → _) := fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

theorem exists_up_eq_of_smul_eq_up {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) {a : LayeredIndex (Fin g) t} {x} (e : up a = s • x) :
    ∃ b : LayeredIndex (Fin g) r, up b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) : ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v hWitness using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext hWitness)⟩

theorem ThetaCertificate.IsValidCertificate2.exists_abelianVariety_of_isStandard [NumberField K] {c : ThetaCertificate g k m} (v : c.IsValidCertificate2 K n) :
    ∃ (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (F : UniformizationData A e g) (Ω : _) (κ : ℂ), c.PresentsVariety A ∧
      IsPeriodLatticeCommensurable F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, up l = 0 → ∀ b, thetaChar Ω (point2 b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * certificateDenominator g k → ∀ γ : absoluteGaloisGroup K, (∀ P : GeometricPoint2 A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, up l = s • (up a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, hOmegaPos, hKappaNe6, table⟩ := v.is_theta_value_table
  have k₀ := v.ne_zero
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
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
  have hThetaPoint (b) : thetaChar Ω (point2 b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, theta_const_eq_translate hOmegaPos, translateWitt, sym_zero_right, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := periodRepresentationOfLattice hOmegaPos k₀ (L := c.classLattice) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_theta_basis hKappaNe6 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show PeriodLatticeRealization.thetaNullValue 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ hKappaNe6]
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
  have hLiftExists {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * certificateDenominator g k) (l x) (hl : up l = s • x) : ∃ R : GeometricPoint2 A,
      CoordinateFamily.map A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • latticeHom g x))) ∧ ∀ γ : absoluteGaloisGroup K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (certificateDenominator g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := hValueUp l (a := (r : ℝ)⁻¹ • latticeHom g x) (by
      rw [scaledShiftPoint, hl, show localShiftPoint (_ • x) = _ • latticeHom g x from map_nsmul (latticeHom g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (hTSpec _ _ y).imp fun R hR => ⟨hR, fun γ => hCoordSpec R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : V (Fin g)) : r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 hOrigin, fun y => ?_⟩,
    ⟨hOmegaPos, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, hKappaNe6,
    fun l hl => up_injective (hl.trans rfl : up l = up 0) ▸ hThetaPoint,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun hTable2 Q hQ => ?_⟩⟩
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
  · obtain ⟨R, hR, iff⟩ := hLiftExists r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.classLattice, ∃ R : GeometricPoint2 A,
        CoordinateFamily.map A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • latticeHom g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ := reduce2 (m := r * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : LayeredIndex (Fin g) (r * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := exists_rescaled_characteristic (s := s) (t := 16 * k * certificateDenominator g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := hLiftExists r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (hTable2 l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem ThetaCertificate.IsValidCertificate2.certificate_iff_good_reduction_at_units {K : ComplexSubfield} [NumberField K] {g k m n : ℕ} {c : ThetaCertificate g k m} (v : c.IsValidCertificate2 K n)
    (nine : 9 ∣ k) (hLattice10 : ∀ B : AbelianVariety3 K, dim B = g → c.PresentsVariety B → HasCompatiblePeriodRepresentations B) {A : AbelianVariety3 K} (d : c.PresentsVariety A)
    (x : 𝓞 K) : c.ThreeTorsionConditions K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → GoodReduction3 A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, hKappaNe6, table, hTable2⟩ := v.exists_abelianVariety_of_isStandard
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have hDivNine : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * certificateDenominator g (9 * k)) := ⟨by simp [certificateDenominator, relationDegree2, k₀]⟩
  choose u hu using exists_rescaled_characteristic (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : LatticeDescription e (fun b => c.table 0 (u b)) (PeriodLatticeRealization.thetaNullValue 9 Ω) := ⟨κ, hKappaNe6, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (thetaChar Ω) ?_) (table 0 rfl (u b))
    rw [torsionPoint_eq_inv_smul (u b), hu, show localShiftPoint ((16 * k) • up b) = (16 * k) • localShiftPoint (up b) from map_nsmul (latticeHom g) _ _, torsionPoint_eq_inv_smul]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : GoodReduction3 A w ↔ GoodReduction3 B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(isomorphic_of_same_chart_points b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).good_reduction_of_isomorphic,
      (isomorphic_of_same_chart_points a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).good_reduction_of_isomorphic⟩
  have good {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) := (iso w).trans
    (F.good_reduction_iff_level_nine k₀ cover rep (hLattice10 B F.dim_eq d') fun o =>
      (norm_eq_one_iff_not_mem E _).1 h (w.asIdeal.mul_mem_right x (by simpa [placeDividesInt] using o)))
  have three := hTable2 3 (16 * certificateDenominator g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * relationDegree2 g (16 * (9 * k))), by rw [certificateDenominator]; ring⟩)
  have lift {a : LayeredIndex (Fin g) (16 * (9 * k))} {t} (h : up a = (16 * k) • t) : ∃ b, u b = a ∧ up b = t :=
    (exists_up_eq_of_smul_eq_up (r := 9) s₀ (by ring) h).imp fun b q => ⟨up_injective (by rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (norm_eq_one_iff_not_mem E' _).2 ((norm_eq_one_iff_not_mem E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j => h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ := h.separation2 0 rfl (u a) (u b) ⟨_, hDivNine ▸ hu a⟩ ⟨_, hDivNine ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ := lift (t := up b + 3 • t) (by rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : CoordinateRankEmbedding (AbelianVarietyArithmetic.ArithmeticAuxiliaries.embeddingPrime (ι.comp (algebraMap K AlgNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := up_injective hl
  obtain ⟨a, rfl, -⟩ := lift (hDivNine ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (hDivNine ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end PeriodLatticeRealization
