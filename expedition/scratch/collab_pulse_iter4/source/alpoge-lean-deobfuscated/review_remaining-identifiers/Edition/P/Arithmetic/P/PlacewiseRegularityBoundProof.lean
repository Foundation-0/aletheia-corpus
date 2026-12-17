/- Reading edition
Constructs a valuation subring matching a finite place on elements of bounded size,
compares membership and unit conditions, and proves a regularity or unit improvement
alternative.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
import P.Arithmetic.U.UnitHeightStep
import P.Arithmetic.P.PlacewiseRegularityBounds
import P.Arithmetic.P.PlacewiseReductionStep

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps Real
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2 val_eq_phi_of_mem23 val_mul_of_mem)

namespace PlacewiseRegularityBound

variable {a : ℕ} {G : ℕ → ℕ}

theorem exists_valuationSubring_of_place {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : RationalPoint2 P.K F} (hz : PointHeightTransfer2 s N E P T z) (w : FinitePlace F)
    (hw : IndexSet.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, AlgOfSize2 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | AlgOfSize2 s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | AlgOfSize2 s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, ContainsCoords O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, hMemSpec, hProp⟩ := key
  exact ⟨O, hMemSpec.1, fun x hx => ⟨fun h => hMemSpec.2 ⟨x, hx, h⟩, fun h => hProp x ⟨hx, h⟩⟩⟩

theorem mem_valuationSubring_iff_place (hG : ShiftChainCondition a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsBoundedCoordinateBasis a P T)
    {F : Type} [Field F] [NumberField F] {z : RationalPoint2 P.K F} (hz : ContainsAlgebraicElementsOfSize s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, AlgOfSize2 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : AlgOfSize2 h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have hhLeG : h ≤ G h := by have := hG.val_add_le h; omega
  have hxs : AlgOfSize2 s (P.x ∘ T) x := alg_of_size_mono2 (hhLeG.trans hs) hx
  have hxi : AlgOfSize2 s (P.x ∘ T) x⁻¹ :=
    alg_of_size_mono2 hs (hG.independence3 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have hInvMem : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← val_mul_of_mem z hxA hInvMem, mul_inv_cancel₀ h0, PlacewiseReduction.val_one2]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have hValZero : w (z.val 0) = 0 := by rw [PlacewiseReduction.val_zero2, map_zero]
  refine ⟨⟨fun hMem => ?_, (hO x hxs).1⟩, ⟨fun hWitness => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hValZero] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact PlacewiseReduction.false_of_valuation_inv_lt O h0 ((O.valuation_le_one_iff x).mpr hMem) ((hO _ hxi).2 hlt)
  · by_contra hNegOne2
    push_neg at hNegOne2
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hValZero] at hNegOne2
      exact absurd hNegOne2 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ hNegOne2
    exact PlacewiseReduction.false_of_valuation_inv_lt O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem valuation_eq_one_iff_place (hG : ShiftChainCondition a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsBoundedCoordinateBasis a P T)
    {F : Type} [Field F] [NumberField F] {z : RationalPoint2 P.K F} (hz : ContainsAlgebraicElementsOfSize s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, AlgOfSize2 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : AlgOfSize2 h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := mem_valuationSubring_iff_place hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem regularity_or_unit_improvement (hG : ShiftChainCondition a G) (descentStep2 : ValuationUnitImprovement a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsBoundedCoordinateBasis a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : isUnitStepSetup k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : RationalPoint2 P.K F} (hz : ContainsAlgebraicElementsOfSize s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (hRatMem5 : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, AlgOfSize2 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (hWitness : IsFrame2 k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.logJacobian2 v)) ^ e ∨ ∃ v', IsFrame2 (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 v)) ≤ w (z.val (P.logJacobian2 v')) := by
  have hIterLe : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.iterate_mono_in_count hi le_rfl).trans hs
  have hGIterLe : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact hIterLe (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, AlgOfSize2 (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (alg_of_size_mono2 (hIterLe i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, AlgOfSize2 (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => mem_valuationSubring_iff_place hG hT hz w hO (hGIterLe i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, AlgOfSize2 (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => valuation_eq_one_iff_place hG hT hz w hO (hGIterLe i hi) hx
  have hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T := hreg.2.1
  have hb : AlgOfSize2 k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, AlgOfSize2 k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hIsIntegral : ContainsCoords O t := ⟨hRatMem5, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have hValOne : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (hWitness.1 l)).mpr (hv1 l)
  have hAlgSize : AlgOfSize2 (G^[4] k) (P.x ∘ T) (P.logJacobian2 v) := hG.alg_of_size_log_jacobian5 hT hD hWitness.1
  rcases descentStep2 k P T e r t b O v hT hreg hIsIntegral hWitness hValOne with hCase | ⟨v', hv', hValSpec5, hlt⟩
  · left
    have hc : AlgOfSize2 (G^[5] k) (P.x ∘ T) (b * P.logJacobian2 v ^ e) := by
      have hw' : ∀ l, AlgOfSize2 (G^[4] k) (P.x ∘ T) (![b, P.logJacobian2 v] l) := by
        intro l
        fin_cases l
        · exact alg_of_size_mono2 (hG.le_growth_iterate 4 k) hb
        · exact hAlgSize
      have hMonomialEq : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.logJacobian2 v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.logJacobian2 v ^ e) =
          aeval ![b, P.logJacobian2 v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, UnitHeightStep.monomial_bounded _ hMonomialEq ?_,
          UnitHeightStep.monomial_bounded 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.add_le_iterate 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.logJacobian2 v ^ e)) :=
      not_lt.mp fun hLt => not_lt.mpr hCase (((hiff 5 (by norm_num) _ hc).2).mpr hLt)
    have hAZero := hA 0 (by norm_num) b hb
    have hAFour := hA 4 (by norm_num) _ hAlgSize
    rwa [val_mul_of_mem z hAZero (z.A.pow_mem hAFour e), UnitHeightStep.val_pow2 z hAFour, map_mul, map_pow] at h1
  · right
    have hJ' : AlgOfSize2 (G^[5] k) (P.x ∘ T) (P.logJacobian2 v') := by
      rw [Function.iterate_succ_apply]
      exact hG.alg_of_size_log_jacobian5 hT hD hv'.1
    have hLogJacNe : P.logJacobian2 v' ≠ 0 := hv'.2
    have am := hG.independence3 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.logJacobian2 v / P.logJacobian2 v' with hq
    have hqAlg : AlgOfSize2 (G^[7] k) (P.x ∘ T) q := by
      have hinv : AlgOfSize2 (G^[6] k) (P.x ∘ T) (P.logJacobian2 v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have hLogJacAlg : AlgOfSize2 (G^[6] k) (P.x ∘ T) (P.logJacobian2 v) :=
        alg_of_size_mono2 (hG.iterate_mono_in_count (by norm_num) le_rfl) hAlgSize
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ hLogJacAlg hinv).2.1
    have hqValLt : O.valuation q < 1 := by
      by_contra hNegOne2
      push_neg at hNegOne2
      have h2 : O.valuation (P.logJacobian2 v') ≤ O.valuation q * O.valuation (P.logJacobian2 v') :=
        le_mul_of_one_le_left' hNegOne2
      rw [← map_mul, hq, div_mul_cancel₀ _ hLogJacNe] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ hqAlg).2).mp hqValLt
    have hValMul : z.val (P.logJacobian2 v) = z.val q * z.val (P.logJacobian2 v') := by
      rw [← val_mul_of_mem z (hA 7 (by norm_num) _ hqAlg) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ hLogJacNe]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (hValSpec5 l), ?_⟩
    have hN := UnitHeightStep.abs_norm_mul_le_one w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show IndexSet.logNorm2 (Sum.inr w : IndexSet F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, hValMul, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end PlacewiseRegularityBound

open PlacewiseRegularityBound in
theorem placewise_regularity_bound : EffectiveTranscendence.PlacewiseRegularityBound := by
  intro a G G' hS descentStep2 g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, hRatMem5, hO⟩ := exists_valuationSubring_of_place hz w hw
  have key : ∀ j ≤ L, ∃ u', IsFrame2 (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.logJacobian2 u')) ^ e ∨
        exp (j * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u)) ≤ w (z.val (P.logJacobian2 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hWitness, hv1, hAlternative⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.iterate_mono_in_count (by omega) le_rfl
      rcases hAlternative with hstop | hLeStep
      · exact ⟨v, ArithmeticCore.ProofSteps.PlacewiseRegularityBound.small_unit_mono hmono hWitness, hv1, Or.inl hstop⟩
      · have hIterSucc : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hIterEight : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.iterate_growth_le_tower (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases regularity_or_unit_improvement hG descentStep2 hT (ArithmeticCore.ProofSteps.PlacewiseRegularityBound.regular_data_mono (hG.le_growth_iterate j g) hreg) hz.generic2
          w hRatMem5 hO hIterEight ht hWitness hv1 with hstop | ⟨v', hv', hValSpec5, hvPrimeAux⟩
        · exact ⟨v, ArithmeticCore.ProofSteps.PlacewiseRegularityBound.small_unit_mono hmono hWitness, hv1, Or.inl hstop⟩
        · refine ⟨v', hIterSucc ▸ hv', hValSpec5, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u))
              = exp (IndexSet.logNorm2 (.inr w)) *
                  (exp ((j : ℝ) * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 v)) :=
                mul_le_mul_of_nonneg_left hLeStep (exp_pos _).le
            _ ≤ w (z.val (P.logJacobian2 v')) := hvPrimeAux
  obtain ⟨u', hu', huProp, hAlternative⟩ := key L le_rfl
  exact ⟨u', ArithmeticCore.ProofSteps.PlacewiseRegularityBound.small_unit_mono ((hS.iterate_growth_le_tower (by omega : L ≤ 99 * L) g).trans hs) hu',
    huProp, hAlternative⟩

end ArithmeticCore.EffectiveTranscendence
