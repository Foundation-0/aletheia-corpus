/- Reading edition
Proves an element divisible by every power of p vanishes, approximates algebraic numbers
by p-power multiples of ring elements, and assembles component bounds descending.
-/

import P.PureShimura.R.ResidueAgreementSubringOfTwoPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.PadicChartDescent
open Matrix PureShimura2.normProduct CompatibleTransport IsLocalRing Filter Topology
open matrixSubring2 (FrameChartExistence)
theorem eq_zero_of_dvd_all_pow {p : ℕ} {A : Type} [CommRing A] (c : fiberTranslationCentralizer p A) {r : A} (h : ∀ n : ℕ, (p : A) ^ n ∣ r) : r = 0 :=
  IsHausdorff.haus c.toIsHausdorff r fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n
theorem exists_pow_mul_eq (hBoundedQuotient : boundedQuotientFamily) {p : ℕ} [Fact p.Prime] (v : Place2 p) (V : fiberTranslationCentralizer p v.V) {A : Type} [CommRing A] (c : fiberTranslationCentralizer p A) {z : ℂ}
    (a : IsAlgebraic ℚ z) (k : z ∈ decompositionFixedSubring v) : ∃ (m : ℕ) (r : A), ∀ x : A →+* v.V, (x r : ℂ) = p ^ m * z := by
  have hp : p.Prime := Fact.out
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨m, o⟩ : ∃ m : ℕ, (p : ℂ) ^ m * z ∈ v.V := by
    obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a).exists_integral_multiple
    obtain ⟨w, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v.V) i.tower_top
    obtain ⟨m, n', c, rfl⟩ := WfDvdMonoid.max_power_factor n0 (Nat.prime_iff_prime_int.1 hp).irreducible
    obtain ⟨s, t, q⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 c
    obtain ⟨u, u1⟩ := ((residue_ne_zero_iff_isUnit (n' : v.V)).1 fun y => by
      simpa [residue_p_eq_zero, y, -map_intCast, -map_natCast] using congrArg (fun t : ℤ => residue v.V t) q).exists_right_inv
    have hCastMulUnit : (n' : ℂ) * u = 1 := congrArg Subtype.val u1
    rw [zsmul_eq_mul] at e
    push_cast at e
    exact ⟨m, (by linear_combination (u : ℂ) * e + (p ^ m * z) * hCastMulUnit : algebraMap v.V ℂ w * u = p ^ m * z) ▸ (w * u).2⟩
  have st : ∀ n : ℕ, ∃ t : ℤ, ((p : ℂ) ^ m * z - t) / p ^ n ∈ v.V := fun n => by
    induction n with
    | zero => exact ⟨0, by simpa using o⟩
    | succ n ih =>
      obtain ⟨t, w⟩ := ih
      obtain ⟨t', w'⟩ := (hBoundedQuotient p v.V hp v.lt).1 _ w (mem_algebraicClosure_iff.1 (div_mem (sub_mem (mul_mem (pow_mem (natCast_mem _ p) m)
        (mem_algebraicClosure_iff.2 a)) (intCast_mem _ t)) (pow_mem (natCast_mem _ p) n))) fun σ u => by
          simp [show σ z = z from Subring.mem_iInf.1 (Subring.mem_iInf.1 k σ) u]
      exact ⟨t + p ^ n * t', by convert w' using 1; push_cast; field_simp; ring⟩
  choose t ht using st
  have d : ∀ n, (p : v.V) ^ n ∣ ⟨_, o⟩ - t n := fun n => ⟨⟨_, ht n⟩, Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero n p0)).symm⟩
  have hPowDvdCast : ∀ (n : ℕ) (b : ℤ), (p : v.V) ^ n ∣ b → (p : ℤ) ^ n ∣ b := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro b ⟨w, e⟩
      obtain ⟨b, rfl⟩ := ih b ⟨_, e.trans (by rw [pow_succ, mul_assoc])⟩
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, pow_succ, mul_assoc] at e
      refine pow_succ (p : ℤ) n ▸ mul_dvd_mul_left _ (by_contra fun y => ?_)
      obtain ⟨s, t, q⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 y
      simpa [residue_p_eq_zero, mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) e, -map_intCast, -map_natCast] using
        congrArg (fun t : ℤ => residue v.V t) q
  obtain ⟨r, hr⟩ := IsPrecomplete.prec c.toIsPrecomplete (f := fun n => (t n : A)) fun {i j} l => by
    simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using map_dvd (Int.castRingHom A)
      (hPowDvdCast i (t i - t j) (by simpa using dvd_sub ((pow_dvd_pow _ l).trans (d j)) (d i)))
  refine ⟨m, r, fun x => congrArg Subtype.val (sub_eq_zero.1 (eq_zero_of_dvd_all_pow V (r := ⟨_, o⟩ - x r) fun n => ?_)).symm⟩
  have : (p : A) ^ n ∣ t n - r := by simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hr n
  simpa using dvd_add (d n) (by simpa using map_dvd x this : (p : v.V) ^ n ∣ t n - x r)

theorem hom_isSaturated (cl : UniversalLiftExists) (hBoundedQuotient : boundedQuotientFamily) (slotDegree : chartDataProperties) : ChartAdmissibilityStatement := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have s1 : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.On2 x y E ∧ IsUnit (x r) := fun r n => by
    obtain ⟨r₀, w, o⟩ := h.cp.2.2.1 r
    obtain ⟨x, y, t, u⟩ := (slotDegree D C s K W l H N A p v V M R δ).2.2.2 R (.id R) δ.inducedMap r₀ fun ⟨w', e⟩ =>
      n ⟨w + ι w', by rw [mul_add, ← o, e, map_mul, map_natCast, sub_add_cancel]⟩
    obtain ⟨x, rfl, -⟩ := ((cl p _ _ _ Fact.out δ.inducedMap).2 _ ι h.cp).2.2.2.2.1 _ x V.pr.2.2.1
    refine ⟨x, y, _, (h.on _ _ _).2 ⟨t, rfl⟩, (residue_ne_zero_iff_isUnit _).1 ?_⟩
    rw [eq_add_of_sub_eq o, map_add, map_add, map_mul, map_mul, map_natCast x, residue_p_eq_zero, zero_mul, zero_add]
    exact (residue_ne_zero_iff_isUnit _).2 u
  have s2 : ∀ r, (∀ x y E, a.On2 x y E → x r = 0) → r = 0 := fun r z => eq_zero_of_dvd_all_pow a.torsion_bound_of_projection_inputs fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, rfl⟩ := ih
      refine pow_succ (p : a.R) n ▸ mul_dvd_mul_left _ (by_contra fun y => ?_)
      obtain ⟨x, y, E, o, u⟩ := s1 r y
      simpa [u.ne_zero, (Fact.out : p.Prime).ne_zero] using z x y E o
  have pt : ∀ x y E, a.On2 x y E → W.CoordinateFamily y (flattenMatrix v ((x.comp ι).comp δ.φ)) := fun x y E o => ((h.on _ _ _).1 o).1.upper_companion δ.hModLoc.le
  refine ⟨s1, s2, fun f₀ e => ?_, ?_⟩
  · have c : ThetaRatioCoordinates a (W.i δ.j) fun l => ι (δ.φ (f₀ l)) := fun x y E o => have t := pt x y E o
      ⟨A.selectCoordinateBlock t, fun l => (t _).model_hom_ext_of_projection (e l ▸ A.hasValue_ratio_theta t.mem_hom_iff_intertwines (A.selectCoordinateBlock t).2.1 l)⟩
    refine ⟨c, fun i f c' l => sub_eq_zero.1 (s2 _ fun x y E o => Subtype.ext ?_)⟩
    have := (c' x y E o).1.2.1
    rw [map_sub, map_mul]
    change (x (f l) : ℂ) * x _ - x _ = 0
    rw [(c' x y E o).2, (c x y E o).2, (c x y E o).2]
    field_simp
    ring
  let comparisonPred := fun (b : W.F) (r : Localization.Away (p : a.R)) => ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.On2 x y E →
    z.comp (algebraMap _ _) = flattenMatrix v x → W.consistentBlockSum y b (z r)
  have un : ∀ {b r r'}, comparisonPred b r → comparisonPred b r' → r = r' := fun {b r r'} q q' => by
    obtain ⟨n, w, e⟩ := IsLocalization.Away.surj (p : a.R) (r - r')
    rw [s2 w fun x y E o => Subtype.ext (by
      have u := IsLocalization.Away.lift_comp (S := Localization.Away (p : a.R)) (p : a.R) (g := flattenMatrix v x) (by simpa using p0)
      refine (DFunLike.congr_fun u w).symm.trans ?_
      rw [RingHom.comp_apply, ← e, map_mul, map_sub, (q x y E _ o u).model_hom_ext_of_projection (q' x y E _ o u), sub_self, zero_mul]
      rfl), map_zero] at e
    exact sub_eq_zero.1 (((IsLocalization.Away.algebraMap_isUnit (p : a.R)).pow n).mul_left_eq_zero.1 e)
  have r1 : comparisonPred 1 1 := fun x y E z o _ => (map_one z).symm ▸ consistentBlockSum_one (pt x y E o).mem_hom_iff_intertwines
  have hCompZero : comparisonPred 0 0 := fun x y E z o _ => (map_zero z).symm ▸ consistentBlockSum_zero (pt x y E o).mem_hom_iff_intertwines
  have hCompMul : ∀ {b b' r r'}, comparisonPred b r → comparisonPred b' r' → comparisonPred (b * b') (r * r') := fun q q' x y E z o u =>
    (map_mul z _ _).symm ▸ (q x y E z o u).mul (q' x y E z o u)
  have hCompAdd : ∀ {b b' r r'}, comparisonPred b r → comparisonPred b' r' → comparisonPred (b + b') (r + r') := fun q q' x y E z o u =>
    (map_add z _ _).symm ▸ (q x y E z o u).add (q' x y E z o u)
  have hCompGenerator : ∀ b : W.S δ.j, comparisonPred b (algebraMap a.R _ (ι (δ.φ b))) := fun b x y E z o u =>
    (congrArg (W.consistentBlockSum y b) (DFunLike.congr_fun u _)).mpr (pt x y E o b)
  choose κ hκ using show W.S δ.j ⊔ constantLift W.F (decompositionFixedSubring v) ≤
    { carrier := {b | ∃ r, comparisonPred b r}
      one_mem' := ⟨_, r1⟩
      zero_mem' := ⟨_, hCompZero⟩
      neg_mem' := fun ⟨r, q⟩ => ⟨-r, fun x y E z o u => (map_neg z _).symm ▸ (q x y E z o u).consistentBlockSum_neg⟩
      mul_mem' := fun ⟨_, q⟩ ⟨_, q'⟩ => ⟨_, hCompMul q q'⟩
      add_mem' := fun ⟨_, q⟩ ⟨_, q'⟩ => ⟨_, hCompAdd q q'⟩ } from sup_le (fun b u => ⟨_, hCompGenerator ⟨b, u⟩⟩) (lift_le2 fun c u => by
    obtain ⟨m, r, e⟩ := exists_pow_mul_eq hBoundedQuotient v V.pr.2.2.1 a.torsion_bound_of_projection_inputs (mem_algebraicClosure_iff.1 c.2) u
    obtain ⟨w, e'⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : a.R)) (p : a.R)).pow m).exists_right_inv
    refine ⟨algebraMap a.R _ r * w, fun x y E z o q => (congrArg (W.consistentBlockSum y _) ?_).mpr (A.eval_apply2 (pt x y E o).mem_hom_iff_intertwines c)⟩
    have := congrArg z e'
    rw [map_mul, map_pow, map_natCast, map_natCast, map_one] at this
    rw [map_mul, show z (algebraMap a.R _ r) = _ from (DFunLike.congr_fun q r).trans (e x), mul_right_comm, this, one_mul])
  exact ⟨⟨⟨⟨fun b => κ b.2, un (hκ _) r1⟩, fun b b' => un (hκ _) (hCompMul (hκ b.2) (hκ b'.2))⟩, un (hκ _) hCompZero,
    fun b b' => un (hκ _) (hCompAdd (hκ b.2) (hκ b'.2))⟩, RingHom.ext fun b => un (hκ _) (hCompGenerator b), fun x y E z o u b => hκ b.2 x y E z o u⟩

theorem widthFactor (de : existsWeightZeroQuotient) (hBridgeInput : EtaleCoordinateProperties) (cl : UniversalLiftExists) (im : AnalyticEtaleLifting) (co : FrameChartExistence) (hProjBound2 : ChartAdmissibilityStatement) : ValuativeCertificate := by
  classical
  rintro D C s K W l H N A p _ v V 𝒢 - M a ⟨R, _, δ, ι, h⟩
  obtain ⟨d, a₀, b⟩ := base_proof δ de co A
  have inj := ((cl p _ _ _ Fact.out δ.inducedMap).2 _ ι h.cp).1
  refine ⟨_, _, ((hProjBound2 D C s K W l H N A p v V M R δ a ι h).2.2.1 (fun l => ⟨_, A.ratio_mem_baseChart l⟩) fun _ => rfl).1, ⟨ι.range, fun _ => ⟨_, rfl⟩,
    fun j => ⟨⟨_, (h.t j).1.symm⟩, fun c => ⟨_, (congrFun (b.coeffs_and_derivations h j).1 c).symm⟩⟩, fun r => (h.cp.2.2.1 r).elim fun r₀ u =>
      ⟨_, ⟨r₀, rfl⟩, u⟩, fun x y E w o ar hCondition => ?_⟩, fun g u => ?_⟩
  · obtain ⟨t, rfl⟩ := (h.on _ _ _).1 o
    obtain ⟨ε, e⟩ := A.arithmetic_action_preserves_curve δ.j y _ w (t.upper_companion δ.hModLoc.le) ar hCondition
    obtain ⟨ξ, x0, e'⟩ := im _ _ δ.φ ε (flattenMatrix v (x.comp ι)) (GaussianFiltrationData.intervalProjection2 hBridgeInput A δ).1 ((t.upper_companion δ.hModLoc.le).model_hom_ext_of_projection (hCondition ▸ e.self_of_nhds.1))
      (e.mono fun _ q => q.2.1)
    have k : ∀ z r, Function.extend ι (ξ z) (flattenMatrix v x) (ι r) = ξ z r := fun z => inj.extend_apply _ _
    refine ⟨fun z => Function.extend ι (ξ z) (flattenMatrix v x), fun z => δ.g.map (ξ z) * W.E δ.j (w z), fun r => ?_, by
      beta_reduce; rw [x0, hCondition], ?_⟩
    · by_cases m : ∃ r₀, ι r₀ = r
      · obtain ⟨r₀, rfl⟩ := m
        exact (k 0 r₀).trans (DFunLike.congr_fun x0 r₀)
      · exact Function.extend_apply' _ _ _ m
    filter_upwards [e, e', e'.eventually_nhds] with z ⟨t₁, _, t₂⟩ ⟨q, hDiff22⟩ q'
    obtain ⟨c1, c2⟩ := b.ch (ξ z) (.mk' (fun r => deriv (ξ · r) z) fun r r' => by
      simp only [map_add]; exact deriv_add (hDiff22 r) (hDiff22 r')) fun r r' => by
      simp only [AddMonoidHom.mk'_apply, map_mul]; exact (deriv_mul (hDiff22 r) (hDiff22 r')).trans (add_comm _ _)
    simp only [AddMonoidHom.mk'_apply] at c1 c2
    simp only [fun j => (h.t j).1, fun j => (b.coeffs_and_derivations h j).1, Function.comp_apply, k]
    refine ⟨((A.fr δ.j _ _ t₁).2.1 _ (q ▸ equivariantBasisChanges_map2 _ δ.iso)).1, fun j => (DFunLike.congr_fun q _).trans ((t₁ _).model_hom_ext_of_projection
      (A.hasValue_ratio_theta t₁.mem_hom_iff_intertwines (A.theta_zero_ne_zero t₁.mem_hom_iff_intertwines t₁.le) j)), ?_, fun i j => ?_⟩
    · rintro _ ⟨r, rfl⟩
      simp only [fun j => (b.coeffs_and_derivations h j).2, k]
      refine ⟨fun j => ⟨_, rfl⟩, c1 r ▸ (hDiff22 r).hasDerivAt, ?_⟩
      rintro _ ⟨r', rfl⟩
      simp only [← map_add, ← map_mul, k, and_self]
    · have de : ∀ r, deriv (ε · r) z = deriv (ξ · (δ.φ r)) z := fun r =>
        Filter.EventuallyEq.deriv_eq (q'.mono fun _ u => (DFunLike.congr_fun u.1 r).symm)
      simp only [de, ← q] at t₂
      rw [← Matrix.mul_assoc]
      have hMulEq := congrArg (· * W.E δ.j (w z)) c2
      beta_reduce at hMulEq
      rw [Matrix.add_mul, Matrix.mul_assoc] at hMulEq
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun n _ => (hDiff22 (δ.g i n)).hasDerivAt.mul (t₂ n j)).congr_deriv
        (Finset.sum_add_distrib.trans (congrFun₂ hMulEq i j))
  · obtain ⟨n, c, f, e⟩ := V.witnessRelation M δ.j g δ.hModLoc.exists_finite_valuation_conditions.1 δ.wittAdditionPullback u
    let T : Subring W.F :=
      { carrier := {b | ∃ (J : Type) (_ : Fintype J) (c : J → v.V) (r : J → a.R), ∀ x y E, a.On2 x y E →
          W.consistentBlockSum y b (∑ i, c i * x (r i) : v.V)}
        one_mem' := ⟨Unit, inferInstance, 1, 1, fun x y E o => by simpa using consistentBlockSum_one ((h.on _ _ _).1 o).1.mem_hom_iff_intertwines⟩
        zero_mem' := ⟨Unit, inferInstance, 0, 0, fun x y E o => by simpa using consistentBlockSum_zero ((h.on _ _ _).1 o).1.mem_hom_iff_intertwines⟩
        neg_mem' := fun ⟨J, _, c, r, q⟩ => ⟨J, inferInstance, -c, r, fun x y E o => by simpa using (q x y E o).consistentBlockSum_neg⟩
        mul_mem' := fun ⟨J, _, c, r, q⟩ ⟨J', _, c', r', q'⟩ => ⟨J × J', inferInstance, fun i => c i.1 * c' i.2, fun i => r i.1 * r' i.2,
          fun x y E o => by
            simp only [map_mul, mul_mul_mul_comm (c _) (c' _), Fintype.sum_prod_type, ← Finset.sum_mul_sum]
            exact (q x y E o).mul (q' x y E o)⟩
        add_mem' := fun ⟨J, _, c, r, q⟩ ⟨J', _, c', r', q'⟩ => ⟨J ⊕ J', inferInstance, Sum.elim c c', Sum.elim r r', fun x y E o => by
          rw [Fintype.sum_sum_type]; exact (q x y E o).add (q' x y E o)⟩ }
    have l1 : δ.S ≤ T := fun b m => ⟨Unit, inferInstance, 1, fun _ => ι (δ.lam ⟨b, m⟩), fun x y E o => by
      simpa using ((h.on _ _ _).1 o).1 ⟨b, m⟩⟩
    choose J _ c' r q using sup_le (δ.hModLoc.le.trans l1) (δ.hModLoc.full.trans (sup_le l1 (lift_le2 fun c m => ⟨Unit, inferInstance,
      fun _ => ⟨_, m⟩, 1, fun x y E o => by simpa using A.eval_apply2 ((h.on _ _ _).1 o).1.mem_hom_iff_intertwines c⟩)))
    let k := (Fintype.equivFin (Σ i, J (f i).2)).symm
    refine ⟨_, fun i => c (k i).1 * c' _ (k i).2, fun i => r _ (k i).2, fun x y E o => ?_⟩
    have t := exists_point4 ((h.on _ _ _).1 o).1.mem_hom_iff_intertwines fun b m => (q m x y E o).mem_hom_iff_intertwines
    rw [e y _ t, k.sum_comp fun i => c i.1 * c' _ i.2 * x (r _ i.2), Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum, fun i => (t (f i)).model_hom_ext_of_projection (q (f i).2 x y E o)]
    exact (map_sum v.V.subtype (fun i => c i * ∑ j, c' (f i).2 j * x (r (f i).2 j)) _).symm

end PureShimura2.extendLie.PadicChartDescent
