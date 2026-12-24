/- Reading edition
Clears coefficient denominators using a common algebraic parameter and combines chart
derivative identities with torsion value estimates to represent powers of theta
Wronskians.
-/

import P.SpecialPoints.T.ThetaSetupBoundCalculus
import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.B.BoundedPolynomialEquationModels
import P.PureShimura.A.AutomorphicIntegralNormalization
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup
open Matrix MvPolynomial PureShimura2 PureShimura2.Datum2 HeightSizeComparisons Filter Topology K

open Finsupp in
theorem parameter_bound_factorial_smul {σ : Type} {b c R : ℕ} {ζ : ℂ}
    (q : ∀ z : ℂ, flagWeightsSatisfy b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, flagWeightsSatisfy c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : productCoeff b G) : isDefinable ![ζ] R ((c.factorial : ℂ) • G) := by
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties using fun m => q _ (h.2 m)
  choose w hWidthBound periodVector3 using fun t : (σ →₀ ℕ) × ℕ => termModel.exists_int_eq_factorial_mul2 everyAtom.algebraic_height_properties (complement_mul_add t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (Finsupp.single (.inl 0) t.2 + mapDomain .inr t.1) (w t),
    termModel.size_bound_of_distinct_monomials (fun t t' e => ?_) (fun t u => ?_) fun t => (hWidthBound t).trans (Nat.cast_le.2 l'), ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain Sum.inr m (.inl (0 : Fin 1)) = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e (.inl 0)
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective Sum.inr_injective e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj Sum.inr_injective]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  rw [map_sum, Finset.sum_product]
  refine ((congrArg _ G.as_sum).trans Finset.smul_sum).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_monomial, ← theta_structure_properties m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (cartanForm_map_one m)), Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj Sum.inr_injective, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), periodVector3, monomial_eq,
    smul_eq_mul, Rat.smul_def, ← mul_assoc, C_mul, C_pow, mul_assoc]
  rfl
theorem exists_common_algebraic_parameter : CommonAlgebraicParameter := fun R B => by
  obtain ⟨-, -, ζ, z, -, -, q, -⟩ := everyAtom.kerFixedField R {z | flagWeightsSatisfy R z} B fun _ h => h
  have k := fun r (P : MvPolynomial (Fin r) ℂ) => parameter_bound_factorial_smul (G := P) q (Setup6.ad B le_rfl (Setup6.standardProductBasis le_rfl)) (R := A 2 R) (by
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Setup6.constantLift (j := 1) B (by decide : 2 ≤ 65536))
    refine le_trans ?_ (Setup6.scale2 B le_rfl le_rfl)
    rw [e, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    clear e
    induction c with
    | zero => decide
    | succ c h => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (by omega) _)))
  refine ⟨ζ, _, z, Nat.factorial_pos _, Setup6.toPoint2 B le_rfl, k, fun r S d p m p' e => d () p () p' (fun P Q u v => ?_) m⟩
  have f := fun {P} => termModel.productCoeff_rename2 (K := ℂ) (P := P) (f := (Prod.fst : Fin r × Unit → _)) (le_trans (by decide) B) Prod.fst_injective
  have := e _ (parameter_poly_bound_mono (parameter_poly_bound_sub (k r _ (f u)) (k r _ (f v))) (Setup6.ad B le_rfl le_rfl))
  simp only [map_sub, smul_eval, eval_rename, sub_eq_zero, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : (_ : ℂ) ≠ 0)] at this
  exact this

theorem val_of_cleared_denominator (F S) : TorsionValuesFromExplicitBounds F S := fun g nm D M R sd l b lb y ⟨cm, ay⟩ => by
  replace sd := ValuationMatrixBounds.bounded_datum_mono2 sd lb
  replace l : logT M b := ⟨l.1, l.2.1, l.2.2.trans lb⟩
  have z : realMatrix (0 : SquareMatrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.inducedMap D D 0 y M M b sd sd l l (fun _ _ => termModel.coefficient_bound_of_small_int (n := 0) (l.1.trans_le l.2.2) zero_le_one Int.cast_zero.symm) ay
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], cm.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact cm.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M b sd l).r
  have B : ScaleAtLeast65536 (F b) := sd.1.trans (J.le_ground_apply g b)
  have n := ((S.C D).base M l.1 l.2.1).1.model.ne y cm.1
  obtain ⟨i, i0⟩ := Function.ne_iff.1 n
  generalize (S.C D).θ M = θ at *
  have := everyAtom.complex_equivalence_extension.hcLe3 B
  have : levelPowerOperator (hcLe3 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 B) d).comp
  have e : coeffBound2 (A 9 (F b)) fun x : V _ => x i = 1 ∧ ∃ a, scaledThetaPairs D.X θ (fun _ => θ y) (a, x) := predicate_bound_at_level (hcLe3 B) 9
  refine ⟨n, _, inv_ne_zero i0, fun j => AlgebraicHeight.alg_bound_mono (((ValuationMatrixBounds.complex_bounded_witness (Setup6.hundred_le_lam B) (le_affineLineGrading_of_le (hcLe3 B) _ 9) e (x := (θ y i)⁻¹ • θ y)
    ⟨inv_mul_cancel₀ i0, _, y, cm.1, 1, _, one_ne_zero, inv_ne_zero i0, rfl⟩).2 ((Set.countable_singleton ((θ y i)⁻¹ • θ y)).mono ?_)).1 (j, ()))
    (Setup6.A_comp_eq_add.trans_le (Setup6.nat_le_iterate_of_bound g (by decide)))⟩
  rintro _ ⟨u, _, _, -, _, t, -, -, ⟨⟩⟩
  exact congrArg (· • θ y) (eq_inv_of_mul_eq_one_left u)

variable {D : Datum2} {M k r : ℕ} {θ : Vec2 D.n ℝ → V r}
theorem weight_property_of_expansion (lv : PureShimura2.F.CanonicalHeights2) (h : scaleFactor5.ExpansionTermIndex M k θ) : HasLocalProductExpansion.LaurentPoly D M θ k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, p, e⟩ =>
  ⟨((h.1.choose_spec.1.full.choose_spec.2 j f).2 ⟨P, p, e⟩).1, fun γ a y u => by
    rw [e _ ((((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩), e y u, pow_mul, ← MixedShimura2.toFiltration_smul2 p]
    exact congrArg (eval · P) (_root_.funext fun i => (h.2.2.1 i).2 γ a y u)⟩⟩⟩
theorem directional_deriv_eq_chart_fderiv (c : FunctionalTranscendence.ThetaCoordinateChange D) {f y} (m : D.IsHolomorphicAtIdentity f) (u : y ∈ D.X) (p) :
    W.directionalDeriv D (c.B.col p) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1) := by
  obtain ⟨a, -, e⟩ := c.bij.2 y u
  have i : Set.InjOn (D.co D.y₀) D.X := fun x v x' v' q => (c.bij.2 x v).2.1.symm.trans ((congrArg c.pt (c.op.2.2.2.1
    ((c.bij.2 x v).2.2.trans (q.trans (c.bij.2 x' v').2.2.symm)))).trans (c.bij.2 x' v').2.1)
  rw [← (((EntrywiseAnalyticAt.P.holomorphic_iff_chart c).1 m).differentiableAt (c.op.1.mem_nhds a)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((show Tendsto (fun s : ℂ => c.cd y + s • (Pi.single p 1 : Fin c.N → ℂ)) (𝓝 0) (𝓝 (c.cd y)) from
    Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (c.op.1.mem_nhds a)).mono fun s v => congrArg f ?_)
  obtain ⟨x, w⟩ := c.bij.1 _ v
  rw [← i.leftInvOn_invFunOn x, ← (c.bij.2 _ x).2.2, w, mulVec_add, mulVec_smul, mulVec_single_one, e]
theorem wronskian_rep_of_torsion_bounds (lv : PureShimura2.F.CanonicalHeights2) (wz : LinearGroup.WronskianNonvanishing) (F S) : WronskiansFromTorsionValues F S := fun g nm wo hWitnessAux va D M R sd l c k hChartBounds bs => by
  have b := ((S.C D).base M l.1 l.2.1).1
  have e : c.N = W.domainComplexDimension D := (wz D M _ _ _ l.1 l.2.1 b c _ EntrywiseAnalyticAt.P.base_point_mem_domain).1.trans PureShimura2.ModularFunctionBounds.GradedRelations.dim_top_eq_domainDim
  have r := J.le_ground_apply g
  have h := fun β => wo D R (hWitnessAux D R sd).1 (hWitnessAux D R sd).2 (F (F R)) ((r _).trans (r _)) M k _ _ β ⟨l.1, l.2.1, l.2.2.trans ((r _).trans (r _))⟩
    ((Setup6.ad (j := 8) (sd.1.trans (r R)) (Setup6.standardProductBasis (hChartBounds.trans (r R))) (Setup6.standardProductBasis (nm.nm D M R sd l).r)).trans (g.le _)) ⟨bs.2.2.2.1, weight_property_of_expansion lv bs⟩
    fun x u => va D M R sd l x (((r _).trans (r _)).trans u)
  have p := fun i y u => directional_deriv_eq_chart_fderiv c (y := y) (b.holomorphic i).1 u
  obtain ⟨N, B, Ω, pt, cd, op, h1, h2, h3, h4⟩ := c
  obtain rfl : N = W.domainComplexDimension D := e
  obtain ⟨t, P, t0, q⟩ := h B.col ⟨mulVec_injective_iff.1 op.2.2.2.1, fun i => congrArg (·.col i) op.2.2.2.2⟩
  refine ⟨t, P, t0, fun I => ⟨(q I).1, fun m => AlgebraicHeight.alg_bound_mono ((q I).2.1 m) ?_, fun y u => Eq.trans (congrArg (fun A => det A ^ k)
    (congrArg of (_root_.funext fun j => congrArg _ (_root_.funext fun i => (p (I j) y u i).symm)))) ((q I).2.2 y u)⟩⟩
  exact ((J.ground_iterate99 g).mono (J.ground_iterate_mono_count g (a := 2) (b := 99) (by decide) R)).trans (J.ground_iterate_mono_count (J.ground_iterate99 g) (a := 2) (b := 99) (by decide) R)

end PureShimuraBounds2.ThetaChartSetup
