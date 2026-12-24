/- Reading edition
Gathers facts on specialized powers, finite-place norms, monotone smallness of unit
families, and bounded monomials, combining them into a height step for small unit
families.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
import P.Arithmetic.R.RationalPlacesFactsProof
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.B.BoundedPairLogJacobianSize

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2 val_eq_phi_of_mem23 val_mul_of_mem pair_bounded_mono)

namespace UnitHeightStep

theorem bound_factorial_eq_one_of_le {F : Type} [Field F] [NumberField F] (w : IndexSet F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorialPNat c) = 1) : w.bound (factorialPNat a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorialPNat c = factorialPNat a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (product_formula_properties_hold F).2.1 w
  rw [he, (hl (factorialPNat a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorialPNat a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem val_pow2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [val_eq_phi_of_mem23 z ha, val_eq_phi_of_mem23 z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem abs_norm_mul_le_one {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have hValNeZero : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero hValNeZero).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hValNeZero]
  set k := (WithZero.unzero hValNeZero).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with hNDef8
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [hNDef8]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem small_unit_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : IsFrame2 g P T u) : IsFrame2 g' P T u :=
  ⟨fun l => alg_of_size_mono2 h (hu.1 l), hu.2⟩

theorem monomial_bounded {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded2 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end UnitHeightStep

open UnitHeightStep in
theorem unit_height_step : UnitHeightStep := by
  intro G G' hLift hL hSSpec hContainment g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw hSlotAdd hu1
  subst hQ
  have hG := hLift.1
  have hP : PairBounded2 g P T := hreg.1
  have hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, AlgOfSize2 g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : AlgOfSize2 g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := LogJacobianWitnessAssembly.dimension_le_of_pair_bounded hP
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have hIterLe : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.iterate_growth_le_tower hi le_rfl
  have hAlgMono : ∀ i, i ≤ 6 → ∀ x, AlgOfSize2 (G^[i] g) (P.x ∘ T) x → AlgOfSize2 g₂ E.y x :=
    fun i hi x hx => alg_of_size_mono2 (hIterLe i hi) hx
  have hGLe : G g₂ ≤ G' g := hLift.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, AlgOfSize2 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (alg_of_size_mono2 (hLift.le (i := i) le_rfl (by omega)) hx)
  have hLogJacobian : AlgOfSize2 (G^[3] g) (P.x ∘ T) (P.logJacobian2 u) :=
    (LogJacobianWitnessAssembly.algOfSize_logJacobian hG hL hP hT hb hu.1).1
  have hc : AlgOfSize2 (G^[4] g) (P.x ∘ T) (b * P.logJacobian2 u ^ e) := by
    have hw' : ∀ l, AlgOfSize2 (G^[3] g) E.y (![b, P.logJacobian2 u] l) := by
      intro l
      fin_cases l
      · exact alg_of_size_mono2 (hG.le_growth_iterate 3 g) hb
      · exact hLogJacobian
    have hMonomialEq : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.logJacobian2 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.logJacobian2 u ^ e) =
        aeval ![b, P.logJacobian2 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, monomial_bounded _ hMonomialEq ?_,
      monomial_bounded 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.add_le_iterate 3 g
    omega
  obtain ⟨O, hOSpec4, hO⟩ := hSSpec E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (hIterLe 0 (by norm_num)))
    (fun f hf => hz f (alg_of_size_mono2 hGLe hf)) (bound_factorial_eq_one_of_le _ hGLe hw)
  have hunit : ∀ x, AlgOfSize2 g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have hValuationOne : ∀ x, AlgOfSize2 g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have hGoodSeq : ContainsCoords O t := ⟨hOSpec4, fun j => (hO (t j) (hAlgMono 0 (by norm_num) _ (ht j))).1.mpr (hSlotAdd j)⟩
  rcases hContainment g P T e s t b O u hreg hGoodSeq hu fun l => hunit _ (hAlgMono 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    hLt20 | ⟨u', hu', huBound7, hlt⟩
  ·
    refine ⟨u, small_unit_mono (hLift.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.logJacobian2 u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr hLt20 ((hO _ (hAlgMono 4 (by norm_num) _ hc)).2.mpr h)
    have hbMem := hA 0 (by norm_num) b hb
    have hLogJacMem := hA 3 (by norm_num) _ hLogJacobian
    rwa [val_mul_of_mem z hbMem (z.A.pow_mem hLogJacMem e), val_pow2 z hLogJacMem, map_mul, map_pow] at h1
  ·
    have hJ' : AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 u') :=
      (LogJacobianWitnessAssembly.algOfSize_logJacobian hG hL (pair_bounded_mono (hG.le_growth_iterate 1 g) hP) hT
        (alg_of_size_mono2 (hG.le_growth_iterate 1 g) hb) hu'.1).1
    have hDenomNe : P.logJacobian2 u' ≠ 0 := hu'.2
    set q := P.logJacobian2 u / P.logJacobian2 u' with hq
    have hQuotient : AlgOfSize2 (G^[6] g) (P.x ∘ T) q := by
      have hinv : AlgOfSize2 (G^[5] g) E.y (P.logJacobian2 u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have hLogJacobianU : AlgOfSize2 (G^[5] g) E.y (P.logJacobian2 u) := alg_of_size_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) hLogJacobian
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ hLogJacobianU hinv).2.1
    have hValLt : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.logJacobian2 u') ≤ O.valuation q * O.valuation (P.logJacobian2 u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ hDenomNe] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (hAlgMono 6 le_rfl _ hQuotient)).2).mp hValLt
    have hValEq14 : z.val (P.logJacobian2 u) = z.val q * z.val (P.logJacobian2 u') := by
      rw [← val_mul_of_mem z (hA 6 le_rfl _ hQuotient) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ hDenomNe]
    refine ⟨u', small_unit_mono (hLift.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => hValuationOne _ (hAlgMono 1 (by norm_num) _ (hu'.1 l)) (huBound7 l), Or.inr ?_⟩
    have hN := abs_norm_mul_le_one w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show IndexSet.logNorm2 (Sum.inr w : IndexSet F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, hValEq14, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end ArithmeticCore.ProofSteps
