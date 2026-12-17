/- Reading edition
Specifies compatibility between Witt remainder data and two separating plane charts and
identifies the functional on represented pluricanonical sections with the corresponding
remainder value.
-/

module
public import P.Arithmetic.R.RegularWittLiftFunctional
public import P.Arithmetic.S.SeparatingChartCoverProperties
public import P.Arithmetic.W.WittLiftDerivativeIdentities
public import P.Arithmetic.B.BezoutResidueCutoff
public import P.Arithmetic.T.TraceFormulasForPlaneModels

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K]

variable {M : WittCurveModel p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
structure WittRemainderData.TableCompatibility (D : WittRemainderData p k) (c c' : SeparatingPlaneChart M E) : Prop where
  hGEq22 : D.G = c.G
  isPlaneModel : IsPlaneModel (M.red c.x) (M.red c.y) (reduceCoeffs2 c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  hCoeffDvd2 : D.m ∣ 1 - D.a * D.n
  good : ∀ P : Place2 k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.Good P
  hStep25 : ∀ P : Place2 k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.Good P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (weightedCurveOperator (reduceCoeffs2 D.G) (reduceCoeffs2 D.den) (reduceCoeffs2 D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem RegularLiftFamily.functional_eq_witt_remainder_value (F : RegularLiftFamily M E) (hx : IsSeparatingElement k M.base_proof) {D : WittRemainderData p k}
    {c c' : SeparatingPlaneChart M E} (hD : D.TableCompatibility c c') {h : K} (hh : h ∈ pluricanonicalSpace k M.base_proof (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / derivativeWrt k M.base_proof (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.liftFunctional h = D.value2 B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.isPlaneModel.transcendental
  have hEvalNeZero : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := hEvalNeZero _ hD.ne_zero
  have hMNeZero : aeval x D.m ≠ 0 := hEvalNeZero _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.exists_lift_x_coord_zero
  obtain ⟨φ', hφ'⟩ := c'.exists_lift_x_coord_zero
  let ψ : Place2 k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.IsLocallyBoundedLift E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).regular_of_lift_x_le_one (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.hStep25 P hP).regular_of_lift_x_le_one (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.HasLocalDifferentialWitness E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).point_condition_of_chart_cover hx
    · exact (hD.hStep25 P hP).point_condition_of_chart_cover hx
  have hfin : {P | (ψ P).secondCoordinate c.x ≠ 0}.Finite := by
    refine ((finite_valuation_ne_one3 (k := k) hx0).union (finite_valuation_ne_one3 (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.lift_functional_change_parameter hx hc hh c.is_separating_parameter2 hψ hfin]
  set g := h / derivativeWrt k M.base_proof x ^ (p + 1) * φ'.secondCoordinate c.x
  have hoff : ((h / derivativeWrt k M.base_proof x ^ (p + 1)) • fun P => (ψ P).secondCoordinate c.x) = exceptionalPlaceCutoff x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, exceptionalPlaceCutoff, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.hCoeffDvd2
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have hBound := lift_eval_quotient_numerator (M := M) (derivative_self hx) ((isSeparating_iff_derivative_ne_zero hx).1 c.is_separating_parameter2)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.hGEq22] at hBound
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (weightedCurveOperator (reduceCoeffs2 D.G) (reduceCoeffs2 D.den) (reduceCoeffs2 D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have hGEq : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * wittQuotientNumerator D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.secondCoordinate c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.secondCoordinate c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * hBound
  have hg : ∀ P : Place2 k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [hGEq, Valuation.map_neg]
    exact valuation_aevalAeval_le_one P hP (valuation_root_le_one_of_monic P (reduce_coeffs_monic c.monic) c.aeval_aeval_reduce_coeffs_eq_zero hP) _
  rw [residue_cutoff_eq_bezout_infinity c.is_separating_parameter2 hab (by omega) hg]
  have hPowSplit : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.scaledWittRemainderNumerator B r) := by
    simp only [WittRemainderData.scaledWittRemainderNumerator, map_mul, map_pow, aevalAeval_C] at hGEq ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * hGEq +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * hPowSplit
  have hDProp : IsPlaneModel x y (reduceCoeffs2 D.G) := hD.hGEq22 ▸ hD.isPlaneModel
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hXiMNeZero : aeval ξ D.m ≠ 0 := fun h0 => hMNeZero (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.scaledWittRemainderNumerator B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have hTraceEq : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.scaledWittRemainderNumerator B r * derivative (reduceCoeffs2 D.G)) %ₘ reduceCoeffs2 D.G).coeff
        ((reduceCoeffs2 D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, hDProp.trace_eq_coeff_mul_derivative c.is_separating_parameter2, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [pole_functional_eq_neg_remainder_coeff c.is_separating_parameter2 (hD.monic.pow p) hTraceEq, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
