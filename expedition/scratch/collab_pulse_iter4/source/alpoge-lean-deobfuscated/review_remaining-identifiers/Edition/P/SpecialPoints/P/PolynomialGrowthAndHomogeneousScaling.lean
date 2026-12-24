/- Reading edition
Establishes closure properties for bounds by powers of q + 2, proves homogeneous
evaluation scaling identities and combines auxiliary hypotheses into a joint conclusion.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.PureShimura.D.DifferentialAndWronskianJetBounds
import P.PureShimura.P.PolynomialRelationsAmongAnalyticFunctions
import P.PureShimura.C.ClosedSetsAndOrbitTransport

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.CoordPolynomial
open Matrix MvPolynomial PureShimura2 PureShimura2.Datum2 PureShimura2.H Setup6
open PureShimura2.heightSubmodule hiding flagWeightsSatisfy
open PureShimuraBounds2.H (Le)
open Siegel2.FrobeniusProjectiveFiltration (IsBoundedMonic intPolyEval)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix)

def HasShiftedPowerBound (b : ℕ) (f : ℕ → ℕ) : Prop := ∀ q, f q ≤ (q + 2) ^ b
section
variable {R j k : ℕ} {f g : ℕ → ℕ}
theorem shifted_power_bound_const {a : ℕ} (h : a ≤ A j R) : HasShiftedPowerBound (A j R) fun _ => a := fun q =>
  h.trans (Nat.lt_pow_self (by omega)).le
theorem shifted_power_bound_id (B : ScaleAtLeast65536 R) : HasShiftedPowerBound (A j R) fun q => q := fun q =>
  (Nat.le_add_right q 2).trans (Nat.le_self_pow (by have := Setup6.constantLift (j := j) B (show 1 ≤ 65536 by norm_num); omega) _)
theorem shifted_power_bound_mono (h : HasShiftedPowerBound (A j R) f) (e : j ≤ k) : HasShiftedPowerBound (A k R) f := fun q =>
  (h q).trans (Nat.pow_le_pow_right (by omega) (Setup6.ack_iterate_mono_index e))
theorem shifted_power_bound_mul (B : ScaleAtLeast65536 R) (h : HasShiftedPowerBound (A j R) f) (h' : HasShiftedPowerBound (A j R) g) : HasShiftedPowerBound (A (j + 1) R) fun q => f q * g q := fun q =>
  (Nat.mul_le_mul (h q) (h' q)).trans ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (Setup6.ad B le_rfl le_rfl)))
theorem shifted_power_bound_pow (B : ScaleAtLeast65536 R) (h : HasShiftedPowerBound (A j R) f) (m : ℕ) (hm : m ≤ A j R) : HasShiftedPowerBound (A (j + 1) R) fun q => f q ^ m := fun q =>
  (Nat.pow_le_pow_left (h q) m).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (Setup6.segmentProfile B le_rfl hm)))
theorem shifted_power_bound_add (B : ScaleAtLeast65536 R) (h : HasShiftedPowerBound (A j R) f) (h' : HasShiftedPowerBound (A j R) g) : HasShiftedPowerBound (A (j + 1) R) fun q => f q + g q := fun q =>
  (Nat.add_le_add (h q) (h' q)).trans ((by rw [pow_succ', ← two_mul]; exact Nat.mul_le_mul_right _ (by omega) :
    (q + 2) ^ A j R + (q + 2) ^ A j R ≤ (q + 2) ^ (A j R + 1)).trans
      (Nat.pow_le_pow_right (by omega) (Setup6.ad B le_rfl (Setup6.constantLift B (by norm_num)))))
end

theorem complex_coefficient_bound_mono {z : ℂ} {R R' : ℕ} (l : R ≤ R') (h : PureShimuraBounds2.flagWeightsSatisfy R z) : PureShimuraBounds2.flagWeightsSatisfy R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem complex_invariant_mono3 {α : Type} [FiniteCoords ℂ α] {R R' : ℕ} {S : α → Prop} (l : R ≤ R') (h : coeffBound2 R S) : coeffBound2 R' S :=
  fun w a w' a' e => h w a w' a' fun P Q p q =>
    e P Q ⟨p.1.trans l, fun m => complex_coefficient_bound_mono l (p.2 m)⟩ ⟨q.1.trans l, fun m => complex_coefficient_bound_mono l (q.2 m)⟩

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem map_homogeneous_eq_scaled_map {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem eval_weighted_polynomial_scaled {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : isWeightedHomogeneous j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [map_homogeneous_eq_scaled_map Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem assemble_joint_consequence (ch : PureShimura2.N.BoundedFrobeniusPrime) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (complexDimension2 : PureShimura2.F.IndependentFormCountBound) (hAnalytic32 : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure) (cn : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance)
    (cos : PureShimura2.heightSubmodule.FiniteCosetRepresentatives) (sym : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4) (bounded_growth : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy) (hDom6 : PureShimuraBounds2.heightSubmodule.auxiliaryConstruction) (rel : PureShimuraBounds2.heightSubmodule.BoundedSeminormKernelGenerators) (hOrd3 : PureShimuraBounds2.heightSubmodule.HomogeneousZeroEstimate)
    (hBound61 : PureShimuraBounds2.heightSubmodule.HeightBoundedSubspaces) : PureShimuraBounds2.heightSubmodule.DoubleCoverWithSmallBoundary := fun D C c k wt R ζ z y α hBound hCond => by
  classical
  have B : ScaleAtLeast65536 R := hBound.sd.1.1
  have hn : D.n ≤ A 0 R := hBound.sd.1.2.1.1
  have hr : c.N + k + C.r 3 ≤ R := hBound.sd.2.2.2
  obtain ⟨Ω, _, _, weightedSections, τ, e, K, c₀, t, dom, loc, e0, ⟨hC0Spec, hc₀⟩, hStruct, tt, ⟨I, hI⟩, sz⟩ := hDom6 D C c k wt R ζ z y α hBound
  replace bounded_growth := fun q g (h : DomainSizeBound D q g) => bounded_growth D C c k wt g h.1.1
  have h1 : c.N + 1 ≤ A 1 R := Setup6.ad (j := 0) B (show c.N ≤ R by omega) (Setup6.constantLift B (by norm_num))
  have hk : k ≤ A 1 R := Setup6.standardProductBasis (show k ≤ R by omega)
  have hr1 : C.r 3 ≤ A 1 R := Setup6.standardProductBasis (show C.r 3 ≤ R by omega)
  have hNkLeA : (c.N + 1) * k + 1 ≤ A 3 R := Setup6.ad B (Setup6.segmentProfile B h1 hk) (Setup6.constantLift B (by norm_num))
  have hIR : Fintype.card (LayeredIndex C c) ≤ A 3 R := by
    simp only [LayeredIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Setup6.segmentProfile B (Setup6.scale2 B hr1 h1) (Setup6.segmentProfile B h1 hr1)
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  rw [hj] at hNkLeA
  simp only [hj] at sz bounded_growth ⊢
  generalize wronskianProductTerm C c k = β at sz bounded_growth ⊢
  have hCoordinateWeight : ∀ i, D.IsAutomorphicForm 3 (k * 1) (exceptionRateNNReal C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : Vec2 D.n ℝ → relMatrix D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (relMatrix D).val.toRingHom
  have hEvalCompAeval : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* Ω) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  have cone : natSmulCancels (offsetBound D (C.θ 3)) := fun p ⟨x, m, s, s0, hp⟩ s' hsPos =>
    ⟨x, m, s' * s, mul_ne_zero hsPos s0, by rw [hp, smul_smul]⟩
  obtain ⟨c₁, hc₁, ord⟩ := hOrd3 Ω _ weightedSections dom loc _ (fun i => e * τ (t i)) I (A 21 R) (Setup6.hundred_le_lam B)
      (Setup6.standardProductBasis (by simp only [Fintype.card_fin]; omega)) hI fun a => by
    obtain ⟨P, p0, v⟩ := LinearGroup.FunctionalRelations.rel hAnalytic32 complexDimension2 three_pos dvd_rfl (EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.periodModel_top_basepoint_eq ch overflow_le_bucket_capacity c)
      (G := fun o => exceptionRateNNReal C (o.elim a I)) fun o => hCoordinateWeight _
    obtain ⟨e', hE, Q, q0, h, w⟩ := rel (Fin (C.r 3)) (Option (Fin (c.N + 1))) (offsetBound D (C.θ 3)) (Option.elim · a I) (A 1 R)
      (Setup6.hundred_le_lam B) (le_trans (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
        (Setup6.ad (j := 0) B (le_refl R) (Setup6.constantLift B (show 2 ≤ 65536 by norm_num))))
      (complex_invariant_mono3 (Setup6.standardProductBasis (j := 1) le_rfl) hCond) cone ⟨P, p0, by rintro _ ⟨x, m, s, -, rfl⟩; exact v x m s⟩
    exact ⟨e', hE.trans_eq Setup6.A_comp_eq_add, Q, q0, h, (map_homogeneous_eq_scaled_map _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((hStruct _).2 fun x m =>
      (DFunLike.congr_fun (hEvalCompAeval (Option.elim · a I) x) Q).trans (w _ ⟨x, m, 1, one_ne_zero, (one_smul ℂ _).symm⟩)))⟩
  obtain ⟨c₂, hc₂, hBound61⟩ := hBound61 (A 250 R) K (C.r 3) (Setup6.hundred_le_lam B) hC0Spec (Setup6.standardProductBasis (by omega))
  have hc1Le : c₁ ≤ A 51 R := hc₁.trans_eq Setup6.A_comp_eq_add
  have hc2Le : c₂ ≤ A 280 R := hc₂.trans_eq Setup6.A_comp_eq_add
  have hCubicBound : HasShiftedPowerBound (A 282 R) fun q => 3 * q ^ 3 :=
    shifted_power_bound_mul B (shifted_power_bound_const (Setup6.constantLift B (by norm_num))) (shifted_power_bound_pow B (shifted_power_bound_id B) 3 (Setup6.constantLift B (by norm_num)))
  have g1 : HasShiftedPowerBound (A 284 R) fun q => (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (LayeredIndex C c) :=
    shifted_power_bound_mul B (shifted_power_bound_pow B hCubicBound _ (Setup6.up (Setup6.scale2 B hn (Setup6.constantLift B (by norm_num))))) (shifted_power_bound_const (Setup6.up hIR))
  have g2 : HasShiftedPowerBound (A 288 R) fun q => c₁ * (j * (c₂ * ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (LayeredIndex C c))) *
      ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (LayeredIndex C c))) :=
    shifted_power_bound_mul B (shifted_power_bound_const (Setup6.up hc1Le)) (shifted_power_bound_mul B (shifted_power_bound_mul B (shifted_power_bound_const (Setup6.up hNkLeA)) (shifted_power_bound_mul B (shifted_power_bound_const (Setup6.up hc2Le)) g1))
      (shifted_power_bound_mono g1 (by norm_num)))
  have hShiftedBound := shifted_power_bound_pow (j := 295) B (shifted_power_bound_add (j := 294) B (shifted_power_bound_add (j := 293) B (shifted_power_bound_add (j := 292) B
    (shifted_power_bound_add (j := 291) B (shifted_power_bound_mono g2 (by norm_num)) (shifted_power_bound_pow (j := 290) B (shifted_power_bound_add (j := 289) B
      (shifted_power_bound_add (j := 288) B g2 (shifted_power_bound_id B)) (shifted_power_bound_const (Setup6.constantLift B (by norm_num)) : HasShiftedPowerBound (A 289 R) fun _ => 2)) c₀ (Setup6.up hc₀)))
    (shifted_power_bound_const (Setup6.up hNkLeA) : HasShiftedPowerBound (A 292 R) fun _ => j)) (shifted_power_bound_mono g1 (by norm_num)))
    (shifted_power_bound_const (Setup6.constantLift B (by norm_num)) : HasShiftedPowerBound (A 294 R) fun _ => 2)) c₂ (Setup6.up hc2Le)
  refine ⟨A 296 R, Setup6.ack_iterate_mono_index (by norm_num), fun q q0 => ?_⟩
  obtain ⟨T, t1, t2, hTSpec⟩ := cos D q q0
  let b : ∀ g, DomainSizeBound D q g → LayeredIndex C c → relMatrix D := fun g h a => ⟨z • β g a, (relMatrix D).smul_mem (bounded_growth q g h a).1 z⟩
  obtain ⟨S, s0, hSetDescription⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (LayeredIndex C c) ∧
      ∀ f, f ∈ S ↔ ∃ g h a, f = D.X.restrict (b g h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (hTSpec _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((bounded_growth q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  have num := hShiftedBound q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (LayeredIndex C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ (k * j) (b α h a).1 x = (b _ ((hTSpec α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((bounded_growth q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, hSymmetryCondition, hSymmetryConclusion⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (hSetDescription f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (hSetDescription _).2 ⟨_, (hTSpec α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, hIterates, hFinalBound⟩ := hBound61 Ω _ weightedSections ({g // DomainSizeBound D q g ∧ (modularAction D g y = y ∧ extendedDegree (ValuedField R) q α g)} × LayeredIndex C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) hSymmetryCondition fun f =>
    (eval_weighted_polynomial_scaled _ _ (hC id) (hX id) hSymmetryCondition _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((hStruct _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (hEvalCompAeval id x)).trans
        ((hSymmetryConclusion ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((hSetDescription _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    hIterates, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : relMatrix D → relMatrix D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have hFunctionEval : ∀ f x, (F f).1 x = p'.eval₂ (intPolyEval (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', hCardLe, hMemIff⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (intPolyEval (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (hSetDescription u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (hFunctionEval _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (hSetDescription _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => hFunctionEval _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, hPolynomialBound, hSymmetryCondition2, hSymmetryConclusion2⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨index, α, h, a, rfl⟩ := (hMemIff f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) x ≠ 0 := fun x m => (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (LinearGroup.UniformStatement.isAut_unipotent_real g) m).1
    refine (hMemIff _).2 ⟨fun k => index (funext fun x => ?_), _, (hTSpec α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (LinearGroup.UniformStatement.isAut_unipotent_real g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * castMap2 γ) ((hTSpec α h).2 γ g) a)).1 x * _
    rw [hFunctionEval, hFunctionEval, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact eval_weighted_polynomial_scaled _ _ (RingHom.ext_int _ _) (fun i => by simpa [intPolyEval, exceptionRateNNReal, EntrywiseAnalyticAt.domainActionMatrix] using (hCoordinateWeight i).2 γ g x x.2) hIterates _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : relMatrix D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((hMemIff f).1 m).2; ⟨_, e⟩
  have m := (hMemIff _).2 ⟨fun k => ne ((hFunctionEval _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have hTauCongr : ∀ f f' : relMatrix D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((hStruct _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← hPolynomialBound]
    refine (map_homogeneous_eq_scaled_map _ _ (hC id) (hX id) (hSymmetryCondition2 0)).trans (congrArg _ ((hTauCongr _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (hEvalCompAeval id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((hSymmetryConclusion2 ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : weightedSections.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := hFinalBound (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : Ω), eval_weighted_polynomial_scaled (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) hIterates,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    hTauCongr (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (hSymmetryCondition2 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact ExpansionCoefficientBounds.flat_mul fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (hPolynomialBound.trans_le (hCardLe.trans s0)))))))
  exact ((hMemIff f).1 f1).1 ((hG f f1).trans (funext fun x => (hStruct _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))


end PureShimuraBounds2.heightSubmodule.CoordPolynomial
