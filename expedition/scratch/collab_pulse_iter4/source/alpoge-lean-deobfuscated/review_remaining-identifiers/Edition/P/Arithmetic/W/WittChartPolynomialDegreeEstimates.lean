/- Reading edition
Bounds degrees of polynomial determinants, partial derivatives, and completed Witt chart
systems, then combines these estimates with a numerical inequality for the chart
construction.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements
import P.Vojta.W.WittChartLeadingCoefficientAssembly
import P.Arithmetic.A.AuxiliaryPolynomialChartVanishingPart2
import P.Arithmetic.J.JacobianClearedChartFiltration
import P.Arithmetic.W.WittChartSubstitutionAndWeightBounds

namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.AuxVar WittAuxiliary
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial evalWittPolynomial)
open Fintype (card)

private lemma det_totalDegree_le {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hProdDegLe : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma pderiv_totalDegree_le {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma map_totalDegree_le {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma reductionDet_totalDegree_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n d : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (reductionDet (p := p) f).totalDegree ≤ n * d := by
  unfold reductionDet
  exact (map_totalDegree_le _ _).trans
    (det_totalDegree_le _ _ fun i j => (pderiv_totalDegree_le _ _).trans (hf i))

private lemma extendedSystem_totalDegree_le {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (reindexPolynomials e ρ i).totalDegree ≤ 2 ^ δ := by
  unfold reindexPolynomials
  rcases e.symm i with s | k
  · simp only [Sum.elim_inl, totalDegree_X]
    exact Nat.one_le_two_pow
  · simp only [Sum.elim_inr]
    exact (totalDegree_rename_le _ _).trans (hρ k)

private lemma wittChartLinearForm_totalDegree_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) (i : Fin n) :
    (wittChartLinearForm (p := p) (K := K) hn a i).totalDegree ≤ 1 := by
  unfold wittChartLinearForm
  split_ifs
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private noncomputable def candidateSystem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n B : ℕ}
    (hn : 0 < n) (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K)
  | none => reindexPolynomials e ρ
  | some a => wittChartLinearForm hn fun i => (a i : ℕ) + 1

private lemma degree_count_arith {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (hYAddLe : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith

theorem auxiliary_polynomials_reduction : AuxiliaryPolynomialsReduction := by
  intro hLimit hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB hYAddLe hy
  set n := card (σ ⊕ ν) with hnDef
  set e := Fintype.equivFin (σ ⊕ ν)
  have hn : 0 < n := by
    rw [hnDef, Fintype.card_sum]
    omega
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  let sys : Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K) :=
    candidateSystem hn e ρ
  have hDegLe : ∀ o i, (sys o i).totalDegree ≤ 2 ^ δ := by
    rintro (_ | a) i
    · exact extendedSystem_totalDegree_le e ρ hρ i
    · exact (wittChartLinearForm_totalDegree_le (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (hDegLe o)
  have hΔ : ∀ o, (reductionDet (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => reductionDet_totalDegree_le _ (hDegLe o)
  have hAux := chart_count_le_double_exponential g δ l y n B hg hB (by nlinarith)
  have hCardOption : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, hqPos, hc, ht, hw, hProp, hk⟩ := exists_auxiliary_chart_polynomial2 p K hLimit n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => reductionDet (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [hCardOption]; exact hAux)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨homogenizedWittLift p K e (2 ^ l) D q, ⟨witt_reduction_statement p K _ _ e _ _ q ht' hqPos,
    positive_char_polynomial_statement p K _ _ e _ _ q hc ht',
    witt_specialization_statement_holds p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact witt_specialization_estimate p K ⟨ArithmeticCore.UniformSelection.Approximation3.approximation_field_condition p K ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.approximation_over_prime_characteristic p K (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p) ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.prime_characteristic_approximation_property p K (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p) ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization⟩
      _ e l g _ _ _ q hg (by omega)
      (le_trans hg (by rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
      hc ht' hw hProp
  · exact chart_filtration_of_low_row_vanishing p K σ ν ρ g δ l y e (η none) (hη none).2
      (fun v => (hη none).1 v) hg hρ q hc hw (hk none)
  · intro a ha
    have hpos : ∀ i, 0 < a (e.symm i) := fun i => (ha _).1
    let a' : Fin n → Fin B := fun i => ⟨a (e.symm i) - 1, by have := ha (e.symm i); omega⟩
    have ha' : (fun i => ((a' i : ℕ) + 1)) = a ∘ e.symm := by
      funext i
      simp only [a', Function.comp_apply]
      have := hpos i
      omega
    have hSysSome : sys (some a') = wittChartLinearForm hn (a ∘ e.symm) := by
      simp only [sys, candidateSystem]
      rw [ha']
    have hp2 : 2 ^ l < p := by have := Nat.one_le_two_pow (n := l); omega
    have ha0 : (a (e.symm ⟨0, hn⟩) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hdvd
      have h1 := (ha (e.symm ⟨0, hn⟩)).1
      have h2 := (ha (e.symm ⟨0, hn⟩)).2
      have := Nat.le_of_dvd h1 hdvd
      omega
    intro I hI
    have key := witt_chart_cleared_weight_estimate p K (σ ⊕ ν) hn e (2 ^ l) D
      (W * p ^ 2 ^ l) (l - y - 4) a ha0 (η (some a'))
      (by intro A _ _ x v; have := (hη (some a')).2 A x v; rwa [hSysSome] at this) q hc ht' hw
      (by
        intro b hb
        have := hk (some a') b
        rw [hSysSome] at this
        refine this ?_
        obtain ⟨i, hi⟩ := hb
        refine ⟨i, ?_⟩
        have : (l - y - 4) * p ^ 2 ^ l + (y + 4) * p ^ 2 ^ l = l * p ^ 2 ^ l := by
          rw [← add_mul]; congr 1; omega
        omega) I hI
    have hnum := degree_count_arith hn hg hYAddLe
    have h2 := Nat.mul_le_mul_right (p ^ 2 ^ l) hnum
    calc slotDegree p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2

end ArithmeticCore.FixedDegree2
