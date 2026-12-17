/- Reading edition
Proves multiplicativity of point values on products with powers and uses norm power
identities to establish a local height step for unit powers.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
import P.Arithmetic.V.ValuationJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace UnitPowerHeightStep

theorem place_norm_pow (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem val_mul_pow {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [val_mul_of_mem z hb (z.A.pow_mem ha e), val_eq_phi_of_mem23 z (z.A.pow_mem ha e), val_eq_phi_of_mem23 z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end UnitPowerHeightStep

open UnitPowerHeightStep ArithmeticCore.ProofSteps.ValuationJacobianBound in
theorem unit_power_height_step : EffectiveTranscendence.UnitPowerHeightStep := by
  intro hPL a G G' hG hBound g s N E P T e r n t b hFirst2 hIntegral hs F _ _ z w hz ht
  obtain ⟨-, hFirst, he, hIntegralBound11, hIntegralSpec, -, -⟩ := id hIntegral
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) hFirst2.1 hFirst2.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, IsFrame2 (G g) P T u → AlgOfSize2 (G^[5] g) (P.x ∘ T) (P.logJacobian2 u) :=
    fun u hu => hT.alg_of_size_log_jacobian5 hFirst2 hFirst hu.1
  have hSize : ∀ u i, IsFrame2 (G g) P T u → AlgOfSize2 (G^[6] g) (P.x ∘ T) (b i * P.logJacobian2 u ^ e) := by
    intro u i hu
    have hw : ∀ l, AlgOfSize2 (G^[5] g) (P.x ∘ T) (![b i, P.logJacobian2 u] l) := by
      intro l
      fin_cases l
      · exact alg_of_size_mono2 (hT.le_growth_iterate 5 g) (hIntegralSpec i)
      · exact hL u hu
    have hMonomialEq : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.logJacobian2 u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.logJacobian2 u ^ e) =
        aeval ![b i, P.logJacobian2 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one4 _ hMonomialEq ?_,
      bounded_monomial_one4 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.add_le_iterate 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, IsFrame2 (G g) P T u ∧ c = b i * P.logJacobian2 u ^ e}
  have hAB : ∀ x ∈ A ∪ B, AlgOfSize2 s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact alg_of_size_mono2 (hgs 0 (by norm_num)) (hIntegralBound11 j)
    · exact alg_of_size_mono2 (hgs 6 (by norm_num)) (hSize u i hu)
  have hValuation : ∀ O : ValuationSubring P.K, ContainsCoords O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := hBound g P T e r n t b hFirst2 hIntegral O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB hValuation w (by rintro x ⟨j, rfl⟩; exact ht j)
  have hbMem : b i ∈ z.A := hz.generic2 _ (alg_of_size_mono2 (hgs 0 (by norm_num)) (hIntegralSpec i))
  have hJacMem : P.logJacobian2 u ∈ z.A := hz.generic2 _ (alg_of_size_mono2 (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [val_mul_pow z hJacMem hbMem, (hnorm _ _).1, place_norm_pow hPL w] at hc
  have hJacNeZero : z.val (P.logJacobian2 u) ≠ 0 := by
    intro h0
    have hIterLeS : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.val_inv_of_alg_of_size_ne_zero hFirst2.1.1 hIterLeS hz.generic2 (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hbNeZero : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => alg_of_size_mono2 (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, hbNeZero, hJacNeZero, hc⟩

end ArithmeticCore.EffectiveTranscendence
