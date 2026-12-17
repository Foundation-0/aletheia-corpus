/- Reading edition
Shows that bounded integer polynomials stay bounded after removing powers of a variable,
bounds such powers by the size bound, and gives bounded relations with a coefficient not
divisible by that variable.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
public import P.Vojta.P.PolynomialNormAndCoefficientBounds
public import P.Vojta.G.GrowthFunctionAndSpecializationLemmasPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace IntegralClosure4

section Size
variable {σ : Type}

theorem bounded_of_X_mul {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : Bounded2 h (X i * c)) :
    Bounded2 h c :=
  PolynomialBoundProperties.bounded_of_injective_coeff_degree_le (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem bounded_of_X_pow_mul {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, Bounded2 h (X i ^ a * c) → Bounded2 h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => bounded_of_X_pow_mul i a (bounded_of_X_mul i (by rwa [pow_succ', mul_assoc] at hc))

theorem exponent_le_of_X_pow_dvd {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded2 h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have hdNe : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) hdNe, totalDegree_X_pow] at this
  omega

theorem exists_bounded_factor_not_X_dvd {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded2 h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ Bounded2 h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := exponent_le_of_X_pow_dvd hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', exponent_le_of_X_pow_dvd hc0 hc ⟨c', hc'⟩, hc', bounded_of_X_pow_mul i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem aeval_mem_subring2 {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem exists_bounded_relation_not_divisible [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : AlgOfSize2 h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, Bounded2 h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, hHNeZero, hHBounded, hHSpec⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (PolynomialBoundProperties.univariate_bound_option_equiv_left hHBounded).2
  have hqNe : q ≠ 0 := by
    rw [hq]; exact fun h0 => hHNeZero ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra imported_bound_spec; push_neg at imported_bound_spec; exact hqNe (Polynomial.ext fun l => by simp [imported_bound_spec l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := exponent_le_of_X_pow_dvd hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => bounded_of_X_pow_mul i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := ArithmeticCore.V.Main7.Compatibility.SimpleRootTowerLift.eval_map_option_equiv_left2 z a H
    rw [hHSpec, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end IntegralClosure4

end ArithmeticCore.ProofSteps
