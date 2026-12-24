/- Reading edition
For n ≥ 1 with the prescribed star orders, b₈ has p-adic order n + 4. For
odd n assume p^(n+4) ∤ b₆, and for even n assume p^(n+5) ∤ a₄² − 4a₂a₆.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

section AuxEstimates4

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma pow_add_dvd_mul (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma pow_dvd_mul_of_le_add (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add_dvd_mul hx hy)

private lemma exact_pow_dvd_add_of_higher_dvd (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma exact_pow_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma pow_succ_dvd_pow_mul_iff (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma exact_pow_dvd_mul (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, hvSpec⟩ := hy
  rw [pow_succ_dvd_pow_mul_iff hq] at hu hvSpec
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    pow_succ_dvd_pow_mul_iff hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu hvSpec⟩

end AuxEstimates4

theorem exact_b8_order_of_star_conditions : StarB8ExactOrder := by
  intro p _ W n _ ⟨⟨h1, h2, h3, h4, hValuation⟩, h2'⟩ hStarCond
  suffices h : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ from h
  rcases Nat.even_or_odd n with he | ho
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa [SatisfiesStarCondition2, Nat.not_odd_iff_even.2 he] using hStarCond
    obtain ⟨k, rfl⟩ := he
    have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
      dvd_sub (sq W.a₄ ▸ pow_dvd_mul_of_le_add (by omega) h4 h4)
        (pow_dvd_mul_of_le_add (by omega) (dvd_mul_of_dvd_right h2 4) hValuation)
    rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
        (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
    refine exact_pow_dvd_add_of_higher_dvd (exact_pow_dvd_neg_iff.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
    · exact pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul h1 h1) hValuation
    · exact pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul h1 h3) h4
    · exact pow_dvd_mul_of_le_add (by omega) h2 (pow_add_dvd_mul h3 h3)
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
      simpa [SatisfiesStarCondition2, ho] using hStarCond
    obtain ⟨k, rfl⟩ := ho
    have hB6Dvd : (p : ℤ_[p]) ^ (2 * k + 1 + 3) ∣ W.b₆ := by
      rw [b₆, sq]
      exact dvd_add (pow_dvd_mul_of_le_add (by omega) h3 h3) (dvd_mul_of_dvd_right hValuation 4)
    have hValuationAux := exact_pow_dvd_mul PadicInt.prime_p ⟨h2, h2'⟩ ⟨hB6Dvd, ht⟩
    rw [show 1 + (2 * k + 1 + 3) = 2 * k + 1 + 4 by omega] at hValuationAux
    rw [show W.b₈ = W.a₂ * W.b₆ + (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ - W.a₄ * W.a₄) by
      rw [b₈, b₆]; ring]
    refine exact_pow_dvd_add_of_higher_dvd hValuationAux (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul h1 h1) hValuation
    · exact pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul h1 h3) h4
    · exact pow_dvd_mul_of_le_add (by omega) h4 h4

end ArithmeticResults
