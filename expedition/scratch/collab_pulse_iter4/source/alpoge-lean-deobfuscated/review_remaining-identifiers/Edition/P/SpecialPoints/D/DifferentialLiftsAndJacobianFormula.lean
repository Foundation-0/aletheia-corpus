/- Reading edition
Defines a subring of lifts of polynomial growth functions, proves closure under
derivations and establishes a Jacobian formula involving a power of a derivative
determinant.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.P.PowerDenominatorsAndJacobianIdentities
import P.PureShimura.F.FunctionFieldEmbeddingIntoLocalData
import P.PureShimura.F.FrameRankAndDescentLemmas
import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy
import P.PureShimura.R.RationalIsogenyCongruenceLemmas
import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.DifferentialLifts
open Matrix Finset Filter Topology PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents Is)
open EntrywiseAnalyticAt.P (relMatrix)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ψ : T.F →+* μ.M} {f f' : Vec2 D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "complexScalarMap" => algebraMap ℂ (DifferentialFieldModel.M μ)

variable (μ) in
def HasCompatibleGaloisLift (f : Vec2 D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, consistentBlockSum μ y a (f y)
variable (μ) in
theorem HasCompatibleGaloisLift.ex (h : f ∈ D.polynomialGrowthFunctions) : ∃ a, HasCompatibleGaloisLift μ f a :=
  (μ.denominator_mul_inv_height_pow_le f h 1 (relMatrix D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem HasCompatibleGaloisLift.eq (h : HasCompatibleGaloisLift μ f a) (h' : HasCompatibleGaloisLift μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  eq_of_specializations fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem HasCompatibleGaloisLift.mul (h : HasCompatibleGaloisLift μ f a) (h' : HasCompatibleGaloisLift μ f' a') : HasCompatibleGaloisLift μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem HasCompatibleGaloisLift.pow (h : HasCompatibleGaloisLift μ f a) (n : ℕ) : HasCompatibleGaloisLift μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => consistentBlockSum.one2 hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem HasCompatibleGaloisLift.const (z : ℂ) : HasCompatibleGaloisLift μ (fun _ => z) (complexScalarMap z) := fun _ hy => consistentBlockSum.const hy z
theorem HasCompatibleGaloisLift.shiftDerivation (h : HasCompatibleGaloisLift μ f a) (p : Fin K.N) :
    HasCompatibleGaloisLift μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨xi_mem_local_ring hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def differentialDeterminant (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem HasCompatibleGaloisLift.local_constancy_of_analytic_ring {Θ : Fin (K.N + 1) → Vec2 D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, HasCompatibleGaloisLift μ (Θ i) (Z i)) :
    HasCompatibleGaloisLift μ (LinearGroup.chartJetDet K.toThetaCoordinateChange Θ) (differentialDeterminant Z) := fun y hy => by
  unfold differentialDeterminant LinearGroup.chartJetDet
  refine entrywiseSpecializes.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).shiftDerivation p y hy]
theorem HasCompatibleGaloisLift.mul6 (h : HasCompatibleGaloisLift μ (sectionEval o F) a) (h' : HasCompatibleGaloisLift μ (sectionEval o G) a') : HasCompatibleGaloisLift μ (sectionEval o (F * G)) (a * a') := fun y hy => by
  rw [sectionEval_mul]; exact h.mul h' y hy
theorem HasCompatibleGaloisLift.pow3 (h : HasCompatibleGaloisLift μ (sectionEval o F) a) (n : ℕ) : HasCompatibleGaloisLift μ (sectionEval o (F ^ n)) (a ^ n) := fun y hy => by
  rw [sectionEval, map_pow]; exact h.pow n y hy
theorem extended_degree_pow (h : T.extendedDegree j F) (n : ℕ) : T.extendedDegree (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def polynomialGrowthLiftSubring : Subring μ.M where
  carrier := {a | ∃ f ∈ D.polynomialGrowthFunctions, HasCompatibleGaloisLift μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (relMatrix D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (relMatrix D).one_mem, fun _ hy => consistentBlockSum.one2 hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (relMatrix D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (relMatrix D).zero_mem, fun _ hy => consistentBlockSum.topPath hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (relMatrix D).neg_mem p, fun y hy => (q y hy).neg2 hy⟩
theorem constant_mem_growth_lifts (z : ℂ) : complexScalarMap z ∈ polynomialGrowthLiftSubring μ := ⟨_, (relMatrix D).algebraMap_mem z, HasCompatibleGaloisLift.const z⟩
theorem basis_deriv_mem_growth_lifts (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (p : Fin K.N) (a : μ.M) (h : a ∈ polynomialGrowthLiftSubring μ) : μ.ξ (K.Bᵀ p) a ∈ polynomialGrowthLiftSubring μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := hFinMod D K.toThetaCoordinateChange
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (FunctionalTranscendence.WronskianJacobian.mem_polynomialGrowth_of_eqOn hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.shiftDerivation p⟩
theorem deriv_mem_growth_lifts (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (x : Vec2 D.n ℂ) (a : μ.M) (h : a ∈ polynomialGrowthLiftSubring μ) : μ.ξ x a ∈ polynomialGrowthLiftSubring μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := hFinMod D K.toThetaCoordinateChange
  have v : ∀ p, μ.v p ∈ polynomialGrowthLiftSubring μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map complexScalarMap *ᵥ μ.v) i j ∈ polynomialGrowthLiftSubring μ :=
    sum_smul_int_matrix_apply_mem D.L.c (mul_vec_apply_mem (A := K.B.map complexScalarMap) (fun k p => constant_mem_growth_lifts (K.B k p)) v)
  have two := constant_mem_growth_lifts (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (basis_deriv_mem_growth_lifts hFinMod p a h)
  rw [congrFun (μ.periodVariable x) p]
  exact mul_vec_apply_mem (A := K.A.map complexScalarMap) (fun p i => constant_mem_growth_lifts (K.A p i)) (mul_vec_apply_mem (x := complexScalarMap ∘ x) (one_sub_add_smul_sq_apply_mem Z two) fun k => constant_mem_growth_lifts (x k)) p
theorem jacobian_det_mem_growth_lifts (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ polynomialGrowthLiftSubring μ) : differentialDeterminant Z ∈ polynomialGrowthLiftSubring μ := by
  unfold differentialDeterminant
  refine (PowerOfTwoConstraints.det (e := 0) fun i j => .of_mem ?_).mem_of_one
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, basis_deriv_mem_growth_lifts hFinMod p _ (h i)]
theorem derivation_coordinate_mul_eq_one (c : matrixSubring2.FiniteCoords μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem eval_section_transform (g : T.G) (hF : T.extendedDegree j F) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    sectionEval o (T.ρ g⁻¹ F) y * D.idx5 (ratMatrixToComplex (o.mat g)) y ^ (T.k * j) = sectionEval o F (realMatrix (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.ev_smul_action g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, sectionEval, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (hIgnore : hasSplitHeight μ o m ψ)
include hIgnore
theorem rescaleUnit {u : T.F} (hF : T.extendedDegree j F) (hG : T.extendedDegree j G) (e : T.φ u * T.ι G = T.ι F) (h : HasCompatibleGaloisLift μ (sectionEval o F) a)
    (h' : HasCompatibleGaloisLift μ (sectionEval o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := iota_injective (by rw [← e, z, map_zero, mul_zero])
    have k : HasCompatibleGaloisLift μ (fun _ => 0) 0 := fun _ hy => consistentBlockSum.topPath hy
    rw [h.eq k fun y _ => by rw [z', sectionEval, map_zero], h'.eq k fun y _ => by rw [z, sectionEval, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := exists_domain_sectionEval_ne_zero (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.fixedPoints ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine eq_of_eventually_same_value hy (((eventually_sectionEval_ne_zero μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (hIgnore.val (o.sec x) u (sectionEval o F x / sectionEval o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := consistentBlockSum.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (baseElem : μ.M),
    (∀ i, T.extendedDegree 1 (z i)) → z 0 ≠ 0 → T.extendedDegree (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.detPowerForm t → (∀ i, HasCompatibleGaloisLift μ (sectionEval o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    HasCompatibleGaloisLift μ (sectionEval o J) baseElem → baseElem = l * differentialDeterminant Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((discrete_value_height_bounds_holds T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((discrete_value_height_bounds_holds T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := hIgnore.co _ a₀
  obtain ⟨ν, hν⟩ := HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (j := 1) T.hNeZeroUnit.2)
  have w0 := (isUnit_det_of_left_inverse (derivation_coordinate_mul_eq_one c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z baseElem hOneLeZ2 z0 hJacHom ht hj hDataZ hIndexJ => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (FinitenessStatement.realPeriodCoords ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have hZStep : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (rescaleUnit hIgnore (hOneLeZ2 (b.cast h).succ) (hOneLeZ2 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 z0)]) (hDataZ b.succ) (hDataZ 0)).symm
  have d := extended_degree_pow (hOneLeZ2 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have hDetEq := rescaleUnit hIgnore (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) hJacHom (homogeneous_mul2 d (j' := 1) T.hNeZeroUnit.2)
    (by rw [hj, AuxiliaryBounds.detPowerForm, map_mul T.ι, map_pow T.ι]; ring) hIndexJ ((HasCompatibleGaloisLift.pow3 (F := z 0) (hDataZ 0) _).mul6 hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← hDetEq, differentialDeterminant, derivationMatrix_det_factor (fun p => μ.ξ (K.Bᵀ p)) Z _ hZStep, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ w0)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit hIgnore

theorem jacobian_eq_const_mul_det_pow (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (el : scaleFactor5.SpecialPointStructure2) (hModelExists : ChartDerivations2) (ln : BoundedLocalDataPrimes) : jacobianPowerRepresentation := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := hModelExists D K
  obtain ⟨ψ, hIgnore⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam hIgnore h
  obtain ⟨c, hCSpec, r⟩ := exists_common_point fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, sectionEval o (m.J I) y =
      μ.val c l * LinearGroup.chartJetDet K.toThetaCoordinateChange (fun i => sectionEval o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.mem_const_range_iff _).2 ⟨1, _, _, m.hOneLeZ2 (I b.succ), m.hOneLeZ2 (I 0), rfl⟩
    have e := m.jac I t ht
    have hJacHom := ModPFrobenius.P.homogeneous_degree_of_index (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have hValZero : sectionEval o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have hJZero : m.J I = 0 := iota_injective (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have w0 : LinearGroup.chartJetDet K.toThetaCoordinateChange (fun i => sectionEval o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun hValZero y) (fun p => ?_) j
          show fderiv ℂ (fun v => sectionEval o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [hValZero]; simp
      rw [hJZero, w0, zero_pow T.kpos.ne', mul_zero, sectionEval, map_zero]
    have hEvalSmul : ∀ g, scaleFactor5.padicGL D g → sectionEval o (m.J I) (realMatrix g *ᵥ c) =
        μ.val c l * LinearGroup.chartJetDet K.toThetaCoordinateChange (fun i => sectionEval o (m.z (I (i.cast (congrArg (· + 1) h))))) (realMatrix g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (isBoundedMeasurable2.exists_denomIso_of_equivariant hg.1)
      obtain ⟨π, p, -⟩ := (discrete_value_height_bounds_holds T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z hDataZ using fun i : Fin (K.N + 1) => HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (can.2.1 1 _ (m.hOneLeZ2 (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨baseElem, hIndexJ⟩ := HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (can.2.1 _ _ hJacHom))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z baseElem (fun i => can.2.1 1 _ (m.hOneLeZ2 _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ hJacHom)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (ext_iota _ _) (ext_iota _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← ext_iota _ (m.J I), ← ext_iota _ (m.z (I 0)), e, map_mul, map_pow]) hDataZ hIndexJ
      have v : sectionEval o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (hIndexJ c hCSpec).2.symm.trans ((congrArg (μ.val c) q).trans (consistentBlockSum.mul hCSpec ⟨r (), rfl⟩ ((HasCompatibleGaloisLift.local_constancy_of_analytic_ring hDataZ).pow T.k c hCSpec)).2)
      have w := (heightSubmodule.P.wronskian_congr_on_domain K.toThetaCoordinateChange (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (heightSubmodule.P.det_ne_zero_of_equivariant cn hg.1 hx))
        (eval_section_transform (o := o) g (m.hOneLeZ2 (I (i.cast (congrArg (· + 1) h)))) hx)) hCSpec).trans
        (heightSubmodule.P.wronskian_slash_eq K.toThetaCoordinateChange hc ce cn (k := T.k * 1) hg.1 hCSpec fun i => (sectionEval_mem_growth_class o (m.hOneLeZ2 (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (heightSubmodule.P.det_ne_zero_of_equivariant cn hg.1 hCSpec))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← eval_section_transform g hJacHom hCSpec, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, hYSpec⟩ := (hc D.n D.L c (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.mem_periodPoints_of_mem_domain hCSpec)).2.2.2.2.2.1 y ((ce D c hCSpec).1.ge hy)
    have cl := mem_closure_image (f := fun g : SquareMatrix D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c hCSpec Y ((ce D c hCSpec).2.1.le hY))
    rw [← hYSpec] at cl
    choose Z hDataZ using fun i : Fin (K.N + 1) => HasCompatibleGaloisLift.ex μ (sectionEval_mem_growth_class o (m.hOneLeZ2 (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, hWSpec, hWEval⟩ := jacobian_det_mem_growth_lifts hFinMod fun i => ⟨_, sectionEval_mem_growth_class o (m.hOneLeZ2 _), hDataZ i⟩
    have hG := (relMatrix D).sub_mem (sectionEval_mem_growth_class o hJacHom) ((relMatrix D).mul_mem ((relMatrix D).algebraMap_mem (μ.val c l)) ((relMatrix D).pow_mem
      (FunctionalTranscendence.WronskianJacobian.mem_polynomialGrowth_of_eqOn hWSpec fun y hy => (HasCompatibleGaloisLift.local_constancy_of_analytic_ring hDataZ y hy).2.symm.trans (hWEval y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((EntrywiseAnalyticAt.P.continuousOn_of_holomorphic2 K.toThetaCoordinateChange hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (hEvalSmul g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c hCSpec
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.theta_tangent_eq_zero_of_proportional (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c hCSpec).trans (by rw [z, zero_mul]), mul_zero])
end PureShimuraBounds2.C.DifferentialLifts
