/- Reading edition
Defines constant-coefficient compatibility of maps into truncated power series and proves
that Hensel-type relations for polynomial roots admit lifts through good extensions, by
induction on precision.
-/

import P.PureShimura.M.ModPReductionsAndEtaleCharts
import P.PureShimura.S.SeparableRootsAndEtaleNeighborhoods
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AuxiliaryHypothesis
open LatticeModel LatticeModel.AuxiliaryHypothesis Polynomial
open MvPowerSeries (constantCoeff)
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {W : Type} [CommRing W] {U : degreeFactor2 p W m}

variable (U) in
def IsExpBounded (θ : U.S →+* FormalCoordinateData m W) : Prop := U.ExponentVector (constantCoeff.comp θ) θ
variable (U) in
def Good (𝓡 : (U.S →+* FormalCoordinateData m W) → FormalCoordinateData m W → Prop) : Prop := ∃ (h : U.S) (V : degreeFactor2 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ harm U V π ∧ ∀ θ u, 𝓡 θ u → IsExpBounded U θ → IsUnit (θ h) → ∃ θ' : V.S →+* FormalCoordinateData m W, θ'.comp π = θ ∧ θ' y = u
variable {𝓡 : (U.S →+* FormalCoordinateData m W) → FormalCoordinateData m W → Prop}

theorem IsExpBounded.hom_isSaturated (e2 : NormalizedThetaEstimates) (w : IsPadicHenselRing p W) (d : U.Db) {θ} (h : IsExpBounded U θ) : IsSaturated2 p θ := fun a ha => by
  obtain ⟨s, s1, s2⟩ := (e2 p W m U w _ (show (constantCoeff.comp θ).comp U.j = _ by
    rw [RingHom.comp_assoc, h.1]; exact MvPowerSeries.constantCoeff_comp_C)).2 θ h a 0
    (Ideal.span_mono (by simp) (mem_span_singleton.2 ha))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 s2
  by_contra h
  refine not_dvd_mul_of_prime d (a := s) (fun h' => not_dvd_one_of_prime w.2.2.1.isPrime ?_) h ⟨x, by linear_combination -e⟩
  have := map_dvd (constantCoeff.comp θ) h'
  rw [map_natCast] at this
  exact this.trans s1.dvd

theorem Good.of_finite_cover4 (d : U.Db) {α : Type} {s : Set α} (hs : s.Finite) (𝓢 : α → (U.S →+* FormalCoordinateData m W) → FormalCoordinateData m W → Prop)
    (h : ∀ a ∈ s, Good U (𝓢 a)) (c : ∀ θ u, 𝓡 θ u → IsExpBounded U θ → ∃ a ∈ s, 𝓢 a θ u) : Good U 𝓡 := by
  haveI := hs.fintype
  choose g V π y h1 h2 h3 using fun a : s => h a a.2
  refine ⟨∏ a, g a, piChart V, RingHom.pi π, y, Finset.prod_induction _ (fun x => ¬ (p : U.S) ∣ x) (fun _ _ => not_dvd_mul_of_prime d) (not_dvd_one_of_prime d)
    fun a _ => h1 a, ⟨RingHom.ext fun x => funext fun a => RingHom.congr_fun (h2 a).1 x, fun i => funext fun a => (h2 a).2 i⟩,
    fun θ u a b e => ?_⟩
  obtain ⟨i, hi, a⟩ := c θ u a b
  obtain ⟨θ', e1, e2⟩ := h3 ⟨i, hi⟩ θ u a b (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) e)
  exact ⟨θ'.comp (Pi.evalRingHom (fun a => (V a).S) ⟨i, hi⟩), e1, e2⟩

theorem Good.pull (w : IsPadicHenselRing p W) (d : U.Db) {V : degreeFactor2 p W m} {π} (hm : harm U V π) {h : U.S} (h0 : ¬ (p : U.S) ∣ h)
    (hProd5 : ∀ b, ¬ (p : V.S) ∣ b → ∃ a c, ¬ (p : U.S) ∣ a ∧ (p : V.S) ∣ π a - b * c) {𝓢} (g : Good V 𝓢)
    (c : ∀ θ u, 𝓡 θ u → IsUnit (θ h) → ∃ θ' : V.S →+* FormalCoordinateData m W, θ'.comp π = θ ∧ 𝓢 θ' u) : Good U 𝓡 := by
  obtain ⟨b, V', π', y, h1, h2, h3⟩ := g
  obtain ⟨a, x, a0, e⟩ := hProd5 b h1
  refine ⟨h * a, V', π'.comp π, y, not_dvd_mul_of_prime d h0 a0, chartMorphism_trans hm h2, fun θ u r X un => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨θ', rfl, r'⟩ := c θ u r un.1
  replace e := map_dvd θ' e
  rw [map_natCast, map_sub, map_mul] at e
  obtain ⟨thetaNext, rfl, e2⟩ := h3 θ' u r' ⟨by rw [← hm.1]; exact X.1, rfl, fun i => by rw [← hm.2]; exact X.2.2 i⟩
    (isUnit_of_mul_isUnit_left (isUnit_of_dvd_sub2 (mvPowerSeries w.2.1).2 un.2 e))
  exact ⟨thetaNext, rfl, e2⟩

def firstRadius (N : ℕ) (P : U.S[X]) (y : U.S) (n : ℕ) (θ : U.S →+* FormalCoordinateData m W) (u : FormalCoordinateData m W) : Prop :=
  P.eval₂ θ u = 0 ∧ ¬ (p : FormalCoordinateData m W) ^ N ∣ P.derivative.eval₂ θ u ∧ (p : FormalCoordinateData m W) ^ n ∣ u - θ y

variable (el : liftingProperty) (ex : liftExists4) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (w : IsPadicHenselRing p W) (d : U.Db)

include e1 e2 w d in
theorem base_proof (N : ℕ) (P : U.S[X]) (y : U.S) : Good U (firstRadius N P y N) := by
  by_cases h : ∃ θ u, firstRadius N P y N θ u ∧ IsExpBounded U θ
  swap
  · exact .of_finite_cover4 d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) fun θ u a b => (h ⟨θ, u, a, b⟩).elim
  obtain ⟨witness, u₀, ⟨a1, a2, a3⟩, hWitnessSpec⟩ := h
  have hIntegral56 : TorsionApproximation p (FormalCoordinateData m W) := mvPowerSeries w.2.1
  have n1 : ¬ (p : U.S) ^ N ∣ P.derivative.eval y := fun e => a2 (by
    have a := map_dvd witness e
    have b := a3.trans (sub_dvd_eval_sub u₀ (witness y) (P.derivative.map witness))
    rw [eval_map, eval_map, eval₂_hom] at b
    rw [map_pow, map_natCast] at a
    simpa using dvd_add a b)
  obtain ⟨a, c, hc, c0⟩ := exists_pow_mul_not_dvd ⟨N, n1⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = a + r + 1 := Nat.exists_eq_add_of_lt (not_le.1 fun e => n1 (hc ▸ (pow_dvd_pow _ e).mul_right c))
  obtain ⟨H, hH⟩ := binomExpansion (P.map C) (C y) (C ((p : U.S) ^ (a + r + 1)) * X)
  have T : ∀ (θ : U.S →+* FormalCoordinateData m W) v, P.eval₂ θ (θ y + p ^ (a + r + 1) * v) = θ (P.eval y) +
      p ^ (a + (a + r + 1)) * (θ c * v + p * (C ((p : U.S) ^ r) * H * X ^ 2).eval₂ θ v) := fun θ v => by
    have := congrArg (eval₂ θ v) hH
    rw [derivative_map, eval_map, eval_map, eval_map, eval₂_hom, eval₂_hom, hc, ← comp, eval₂_comp] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at this ⊢
    simp only [map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  generalize C ((p : U.S) ^ r) * H * X ^ 2 = Q at T
  obtain ⟨b, hb⟩ : (p : U.S) ^ (a + (a + r + 1)) ∣ P.eval y := pow_dvd_of_pow_dvd_map (hWitnessSpec.hom_isSaturated e2 w d) hIntegral56.1 _ (by
    obtain ⟨v, e⟩ := a3
    rw [sub_eq_iff_eq_add'.1 e, T, add_eq_zero_iff_eq_neg] at a1
    rw [a1, dvd_neg]; exact dvd_mul_right _ _)
  obtain ⟨V, π, hm, un, -, -, hV⟩ := (e1 p W m U w).2.2.2.2.1 c
  obtain ⟨c', hc'⟩ := un.exists_right_inv
  obtain ⟨v₀, hV0Spec⟩ := exists_fixed_of_contracting V.pad.2 (fun (v : Unit → V.S) _ => -c' * (π b + p * Q.eval₂ π (v ()))) fun k v v' z _ => by
    have := (mem_span_pow_iff_dvd.1 (z ())).trans (sub_dvd_eval_sub _ _ (Q.map π))
    rw [eval_map, eval_map] at this
    rw [mem_span_pow_iff_dvd, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact (mul_dvd_mul_left _ this).mul_left _
  refine ⟨c, V, π, π y + p ^ (a + r + 1) * v₀ (), c0, hm, ?_⟩
  rintro θ u ⟨b1, -, v, e⟩ - un
  obtain ⟨θ', rfl, -⟩ := hV _ θ hIntegral56.2 un
  refine ⟨θ', rfl, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e] at b1 ⊢
  rw [T, hb, map_mul, map_pow, map_natCast, ← mul_add, (hIntegral56.1.pow _).left.mul_left_eq_zero_iff] at b1
  have b2 := congrArg θ' (congrFun hV0Spec ())
  have hEval24 := congrArg θ' hc'
  simp only [map_mul, map_add, map_neg, map_natCast, map_pow, hom_eval₂, map_one, RingHom.comp_apply] at b1 b2 hEval24 un ⊢
  obtain ⟨s, hs⟩ := sub_dvd_eval_sub (θ' (v₀ ())) v (Q.map (θ'.comp π))
  rw [eval_map, eval_map] at hs
  have hUnit14 : IsUnit (θ' (π c) + p * s) := isUnit_of_dvd_sub2 hIntegral56.2 un ⟨-s, by ring⟩
  rw [sub_eq_zero.1 (hUnit14.mul_right_eq_zero.1 (show _ * (θ' (v₀ ()) - v) = 0 by
    linear_combination -b1 - p * hs - θ' (π c) * b2 - (θ' (π b) + p * eval₂ (θ'.comp π) (θ' (v₀ ())) Q) * hEval24))]

include el ex e1 e2 w d in
theorem good_firstRadius_of_succ (N n : ℕ) (ih : ∀ V : degreeFactor2 p W m, V.Db → ∀ P y, Good V (firstRadius N P y (n + 1))) (P : U.S[X]) (y : U.S) :
    Good U (firstRadius N P y n) := by
  have hIntegral56 : TorsionApproximation p (FormalCoordinateData m W) := mvPowerSeries w.2.1
  set Q := P.comp (C y + C ((p : U.S) ^ n) * X) with hQ
  have ev : ∀ (F : U.S[X]) (θ : U.S →+* FormalCoordinateData m W) v, (F.comp (C y + C ((p : U.S) ^ n) * X)).eval₂ θ v =
      F.eval₂ θ (θ y + p ^ n * v) := fun F θ v => by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, map_natCast]
  by_cases hZero24 : Q = 0
  · refine .of_finite_cover4 d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) ?_
    rintro θ u ⟨-, a, v, e⟩ -
    have := congrArg (fun F => (derivative F).eval₂ θ v) hZero24
    simp only [hQ, derivative_comp, derivative_add, derivative_C, derivative_C_mul_X, zero_add, eval₂_mul, eval₂_C, ev,
      derivative_zero, eval₂_zero] at this
    rw [map_pow, map_natCast, (hIntegral56.1.pow _).left.mul_left_eq_zero_iff, ← sub_eq_iff_eq_add'.1 e] at this
    exact (a (this ▸ dvd_zero _)).elim
  obtain ⟨a, Q₁, h1, h2⟩ := exists_pow_mul_not_dvd (π := C (p : U.S)) (x := Q) ((exists_not_pow_dvd U.pad (leadingCoeff_ne_zero.2 hZero24)).imp fun k h e =>
    h (by rw [← C_pow, C_dvd_iff_dvd_coeff] at e; exact e _))
  obtain ⟨k, _, _, _, q, hq⟩ := upper_companion w
  haveI := Fact.mk w.1
  haveI := (e1 p W m U w).1
  haveI : IsDomain (FormalCoordinateData m k) := NoZeroDivisors.to_isDomain _
  have ρ := hq.tensorEval (m := m)
  have hQ1MapNe : Q₁.map (reductionModP p _) ≠ 0 := fun e => h2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (isModPReduction_mk.2 _).1 (by
    rw [← coeff_map, e, coeff_zero]))
  refine .of_finite_cover4 d (s := {I : Ideal (U.S ⧸ pIdeal p U.S)[X] | (I.IsPrime ∧ Q₁.map (reductionModP p _) ∈ I ∧ ∀ c, C c ∈ I → c = 0) ∧ ∃ G ∈ I, derivative G ∉ I})
    ((finite_primes_containing_poly hQ1MapNe).subset fun I h => h.1) (fun I θ u => firstRadius N P y n θ u ∧ ∃ (v : _) (g : U.S ⧸ pIdeal p U.S →+* FormalCoordinateData m k), u = θ y + p ^ n * v ∧
      g.comp (reductionModP p _) = (MvPowerSeries.map q).comp θ ∧ ∀ r ∈ I, r.eval₂ g (MvPowerSeries.map q v) = 0) ?_ fun θ u r X => ?_
  · rintro I ⟨⟨_, -, alpha_add_three_le_two_pow_I_two⟩, G, hGSpec, hGBound⟩
    obtain ⟨T, _, _, f, x, s, f1, s0, f2, hCombined3⟩ := exists_etale_neighborhood_of_simple_root alpha_add_three_le_two_pow_I_two hGSpec hGBound
    obtain ⟨B, _, i, t, b1, b2, hEval24, hUnit14⟩ := ex p _ T f U.pad.1 f1
    have ht : IsReductionModP p t := ⟨b2, fun x => by rw [← RingHom.mem_ker, hEval24, mem_span_singleton]⟩
    have intervalProjection2 : isEtaleModP p i := (modEtale_iff_exists_etale isModPReduction_mk ht).2 ⟨f, f1, hUnit14.symm⟩
    obtain ⟨x, rfl⟩ := b2 x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine .pull w d (V := ext U i b1 intervalProjection2) (π := i) ⟨rfl, fun _ => rfl⟩ (mt (isModPReduction_mk.2 s).2 s0) (fun (b : B) exists_injective_family_of_distinct_fibers => ?_)
      (ih _ (show (pIdeal p B).IsPrime from hEval24 ▸ RingHom.ker_isPrime t) (P.map i) (i y + (p : B) ^ n * x)) ?_
    · obtain ⟨a, a0, c, e⟩ := f2 _ (mt (ht.2 b).1 exists_injective_family_of_distinct_fibers)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, rfl⟩ := b2 c
      exact ⟨a, c, mt (isModPReduction_mk.2 a).2 a0, ht.eq.1 ((RingHom.congr_fun hUnit14 a).trans (e.trans (map_mul t _ _).symm))⟩
    · rintro θ _ ⟨⟨r1, r2, -⟩, v, g, rfl, g1, g2⟩ un
      obtain ⟨g', rfl, hgSpec⟩ := hCombined3 _ g _ ((RingHom.congr_fun g1 s).symm ▸ un.map (MvPowerSeries.map q) :) g2
      obtain ⟨θ', t1, rfl⟩ := exists_lift7 el w.1 b1 intervalProjection2 hIntegral56.2 ρ θ (g'.comp t) (by rw [RingHom.comp_assoc, hUnit14]; exact g1)
      refine ⟨θ', rfl, (eval₂_map i θ' _).trans r1, fun e => r2 ?_, ?_⟩
      · rw [← eval₂_map, ← derivative_map]; exact e
      · show _ ∣ θ' (i y) + _ - θ' (i y + (p : B) ^ n * x)
        rw [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ (ρ.eq.1 (hgSpec.symm.trans (RingHom.congr_fun t1 x).symm))
  · obtain ⟨v, e⟩ := r.2.2
    rw [sub_eq_iff_eq_add'] at e
    obtain ⟨g, g1⟩ := (isModPReduction_mk (p := p)).branchSelector ((MvPowerSeries.map q).comp θ) ρ.natCast_eq_zero2
    have z : (Q₁.map (reductionModP p _)).eval₂ g (MvPowerSeries.map q v) = 0 := by
      have := r.1
      rw [e, ← ev, ← hQ, h1, eval₂_mul, eval₂_pow, eval₂_C, map_natCast, (hIntegral56.1.pow _).left.mul_left_eq_zero_iff] at this
      rw [eval₂_map, g1, ← hom_eval₂, this, map_zero]
    refine ⟨RingHom.ker (eval₂RingHom g (MvPowerSeries.map q v)), ⟨⟨RingHom.ker_isPrime _, z, fun c h => ?_⟩, ?_⟩,
      r, v, g, e, g1, fun _ h => h⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (isModPReduction_mk.2 c).2 (X.hom_isSaturated e2 w d c ((ρ.2 _).1 ((RingHom.congr_fun g1 c).symm.trans ((eval₂_C g (MvPowerSeries.map q v)).symm.trans h))))
    · obtain ⟨f, f1, f2⟩ := (modEtale_iff_exists_etale hq.right_base_of_compatible_forms isModPReduction_mk).1 U.intervalProjection2
      have hCombined3 : ∀ x, g (f (MvPolynomial.map q x)) = MvPowerSeries.map q (θ (MvPolynomial.eval₂Hom U.j U.t x)) := fun x =>
        (congrArg g (RingHom.congr_fun f2 x)).trans (RingHom.congr_fun g1 _)
      obtain ⟨P₀, P0, hP⟩ := exists_relation_over_etale_base f1 g _ hQ1MapNe z
      obtain ⟨G, hGDeriv, G2⟩ := exists_separable_relation4 (p := p) (MvPowerSeries.pderiv (R := k)) (fun i => g (f (.X i))) (fun i j => by
        rw [← MvPolynomial.map_X q, hCombined3, MvPolynomial.eval₂Hom_X', X.2.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          map_add, MvPowerSeries.pderiv_C, zero_add, MvPowerSeries.pderiv_X, Pi.single_apply]
        simp only [eq_comm]) _ (g.comp f) (fun c => by
        obtain ⟨c, rfl⟩ := hq.1 c
        rw [RingHom.comp_apply, ← MvPolynomial.map_C q, hCombined3, MvPolynomial.eval₂Hom_C,
          show θ (U.j c) = MvPowerSeries.C c from RingHom.congr_fun X.1 c, MvPowerSeries.map_C]; rfl) (fun _ => rfl) P0 hP
      exact ⟨G.map f, (eval₂_map f g _).trans hGDeriv, fun h => G2 (by rw [← eval₂_map, ← derivative_map]; exact h)⟩

include el ex e1 e2 in
theorem gauss_lemma2 : RootAdjunctionStatement := fun p W _ m U w d P P0 => by
  have hIntegral56 : TorsionApproximation p (FormalCoordinateData m W) := mvPowerSeries w.2.1
  have all : ∀ N j n, n + j = N → ∀ V : degreeFactor2 p W m, V.Db → ∀ P y, Good V (firstRadius N P y n) := fun N j => by
    induction j with
    | zero => rintro n rfl V d; exact base_proof e1 e2 w d n
    | succ j ih => exact fun n e V d => good_firstRadius_of_succ el ex e1 e2 w d N n (ih (n + 1) (by omega))
  haveI := hermitianDomain2 U.pad d
  haveI := hermitianDomain2 w.2.1 w.2.2.1.isPrime
  haveI : IsDomain (FormalCoordinateData m W) := NoZeroDivisors.to_isDomain _
  haveI := (e1 p W m U w).1
  haveI : CharZero U.S := charZero_of_inj_zero fun n hn => by_contra fun n0 => by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow, (U.pad.1.pow _).left.mul_left_eq_zero_iff] at hn
    have := (Nat.coprime_ordCompl w.1 n0).cast (R := U.S)
    rw [hn, isCoprime_zero_right] at this
    exact not_dvd_one_of_prime d this.dvd
  obtain ⟨h, V, π, y, a, b, c⟩ : Good U fun θ u => P.eval₂ θ u = 0 := by
    refine .of_finite_cover4 d (finite_primes_containing_poly P0) (fun I θ u => ∀ r ∈ I, r.eval₂ θ u = 0) ?_ fun θ u r X =>
      ⟨RingHom.ker (eval₂RingHom θ u), ⟨RingHom.ker_isPrime _, r, fun c h => eq_zero_of_dvd_all_pow U.pad.2 fun k => mem_span_pow_iff_dvd.2
        (pow_dvd_of_pow_dvd_map (X.hom_isSaturated e2 w d) hIntegral56.1 k (by rw [(eval₂_C θ u).symm.trans h]; exact dvd_zero _))⟩, fun _ h => h⟩
    rintro I ⟨_, hIMem, alpha_add_three_le_two_pow_I_two⟩
    obtain ⟨G, g1, g2⟩ := exists_derivative_not_mem alpha_add_three_le_two_pow_I_two P0 hIMem
    obtain ⟨c, c0, b, e⟩ := exists_const_dvd_in_quotient P0 hIMem (mt Ideal.Quotient.eq_zero_iff_mem.1 g2)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨N, hN⟩ := exists_not_pow_dvd U.pad c0
    refine .of_finite_cover4 d (Set.finite_singleton ()) (fun _ => firstRadius N G 0 0) (fun _ _ => all N N 0 (zero_add N) U d G 0) fun θ u r X =>
      ⟨(), rfl, r G g1, fun h => hN (pow_dvd_of_pow_dvd_map (X.hom_isSaturated e2 w d) hIntegral56.1 N ?_), by simp⟩
    have := r _ e
    rw [eval₂_sub, eval₂_C, eval₂_mul, sub_eq_zero] at this
    exact this ▸ h.mul_right _
  refine ⟨h, V, π, y, a, b, fun z _ un θ u e r => ?_⟩
  obtain rfl := e.2.1
  exact c θ u r e (MvPowerSeries.isUnit_iff_constantCoeff.2 un)

end PureShimura2.FrobeniusChartsAndTransfer.AuxiliaryHypothesis
