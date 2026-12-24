/- Reading edition
Expands the discriminant in terms of the b-invariants to exclude divisibility by 3⁶, 3⁷
and 3⁸ for Tate types II, III and IV respectively.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements

public section

namespace ArithmeticResults

open ConductorCount2 WeierstrassCurve

private lemma prime_three_padic_int : Prime (3 : ℤ_[3]) := by
  simpa using PadicInt.prime_p (p := 3)

private lemma three_dvd_of_dvd_mul_of_not_dvd {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) {x : ℤ_[3]}
    (h : (3 : ℤ_[3]) ∣ c * x) : (3 : ℤ_[3]) ∣ x := by
  refine (prime_three_padic_int.dvd_or_dvd h).resolve_left fun hc' => hc ?_
  have := (PadicInt.pow_p_dvd_int_iff (p := 3) 1 c).mp (by simpa using hc')
  simpa using this

private lemma four_delta_eq_b_invariants (W : WeierstrassCurve ℤ_[3]) :
    4 * W.Δ = -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
      36 * W.b₂ * W.b₄ * W.b₆ := by
  rw [Δ]
  linear_combination (-W.b₂ ^ 2) * W.b_relation

private lemma three_pow_dvd_of_four_delta_eq {W : WeierstrassCurve ℤ_[3]} {x : ℤ_[3]} {k e : ℕ}
    (h : 4 * W.Δ = 3 ^ k * x) (hΔ : (3 : ℤ_[3]) ^ (k + e) ∣ W.Δ) : (3 : ℤ_[3]) ^ e ∣ x := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero k prime_three_padic_int.ne_zero), ← pow_add, ← h]
  exact dvd_mul_of_dvd_right hΔ 4

private lemma type_ii_factor_not_dvd_by_three_cubed {β γ δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -3 * β ^ 2 * (β * δ - γ ^ 2) - 32 * γ ^ 3 - 36 * δ ^ 2 + 36 * β * γ * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨g, rfl⟩ : 3 ∣ γ := prime_three_padic_int.dvd_of_dvd_pow (n := 3) (three_dvd_of_dvd_mul_of_not_dvd
    (c := 32) (by norm_num) ⟨-β ^ 2 * (β * δ - γ ^ 2) - 12 * δ ^ 2 + 12 * β * γ * δ - 9 * k,
      by push_cast; linear_combination -hk⟩)
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 4 * δ ^ 2 + 12 * β * g * δ - 3 * k,
        mul_left_cancel₀ prime_three_padic_int.ne_zero (by linear_combination -hk)⟩
    exact prime_three_padic_int.dvd_of_dvd_pow ((prime_three_padic_int.dvd_or_dvd h).resolve_right hδ)
  refine hδ (prime_three_padic_int.dvd_of_dvd_pow (n := 2) (three_dvd_of_dvd_mul_of_not_dvd (c := 4) (by norm_num)
    ⟨-3 * b ^ 3 * δ + 9 * b ^ 2 * g ^ 2 - 32 * g ^ 3 + 12 * b * g * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma type_iii_factor_not_dvd_by_three_four {β γ δ : ℤ_[3]} (hγ : ¬ 3 ∣ γ) :
    ¬ (3 : ℤ_[3]) ^ 4 ∣
      -9 * β ^ 3 * δ + 3 * β ^ 2 * γ ^ 2 - 32 * γ ^ 3 - 324 * δ ^ 2 + 108 * β * γ * δ := by
  rintro ⟨k, hk⟩
  exact hγ (prime_three_padic_int.dvd_of_dvd_pow (n := 3) (three_dvd_of_dvd_mul_of_not_dvd (c := 32) (by norm_num)
    ⟨-3 * β ^ 3 * δ + β ^ 2 * γ ^ 2 - 108 * δ ^ 2 + 36 * β * γ * δ - 27 * k,
      by push_cast; linear_combination -hk⟩))

private lemma type_iv_factor_not_dvd_by_three_cubed {β g δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -β ^ 3 * δ + 3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 36 * δ ^ 2 + 36 * β * g * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨β ^ 2 * g ^ 2 - 32 * g ^ 3 - 12 * δ ^ 2 + 12 * β * g * δ - 9 * k,
        by linear_combination -hk⟩
    exact prime_three_padic_int.dvd_of_dvd_pow ((prime_three_padic_int.dvd_or_dvd h).resolve_right hδ)
  obtain ⟨h, rfl⟩ : 3 ∣ g := prime_three_padic_int.dvd_of_dvd_pow (n := 3) (three_dvd_of_dvd_mul_of_not_dvd
    (c := 32) (by norm_num) ⟨-3 * b ^ 3 * δ + 3 * b ^ 2 * g ^ 2 - 4 * δ ^ 2 + 12 * b * g * δ -
      3 * k, by push_cast; exact mul_left_cancel₀ prime_three_padic_int.ne_zero (by linear_combination -hk)⟩)
  refine hδ (prime_three_padic_int.dvd_of_dvd_pow (n := 2) (three_dvd_of_dvd_mul_of_not_dvd (c := 4) (by norm_num)
    ⟨-b ^ 3 * δ + 9 * b ^ 2 * h ^ 2 - 96 * h ^ 3 + 12 * b * h * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma type_ii_three_pow_six_not_dvd_delta : TateDiscriminantOrderLt 3 .importedTypeII 6 := by
  intro W hW
  simp only [IsTateForm2, HasCuspAtOrigin2, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨β, h₂⟩⟩, hTail⟩ := hW
  have hδ : ¬ (3 : ℤ_[3]) ∣ 3 * x₃ ^ 2 + 4 * x₆ := by
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := three_dvd_of_dvd_mul_of_not_dvd (c := 4) (x := x₆) (by norm_num)
      ⟨k - x₃ ^ 2, by push_cast; linear_combination hk⟩
    exact hTail ⟨m, by rw [h₆]; ring⟩
  exact fun hΔ => type_ii_factor_not_dvd_by_three_cubed (β := β) (γ := 2 * x₄ + W.a₁ * x₃) hδ
    (three_pow_dvd_of_four_delta_eq (k := 3) (by rw [four_delta_eq_b_invariants, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma type_iii_three_pow_seven_not_dvd_delta : TateDiscriminantOrderLt 3 .importedTypeIII 7 := by
  intro W hW
  simp only [IsTateForm2, HasCuspAtOrigin2, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, hb8NotDvd⟩ := hW
  have hγ : ¬ (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    rintro ⟨g, hg⟩
    have h₈ : 4 * W.b₈ = 3 ^ 3 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) := by
      rw [b_relation, b₄, b₆, h₂, h₃, h₄, h₆]
      linear_combination (-9 * (2 * x₄ + W.a₁ * x₃ + 3 * g)) * hg
    exact hb8NotDvd ⟨7 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) - W.b₈, by linear_combination 7 * h₈⟩
  exact fun hΔ => type_iii_factor_not_dvd_by_three_four (β := β) (δ := x₃ ^ 2 + 4 * y₆) hγ
    (three_pow_dvd_of_four_delta_eq (k := 3) (by rw [four_delta_eq_b_invariants, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma type_iv_three_pow_eight_not_dvd_delta : TateDiscriminantOrderLt 3 .importedTypeIV 8 := by
  intro W hW
  simp only [IsTateForm2, HasCuspAtOrigin2, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, ⟨z, h₈⟩, hRest⟩ := hW
  have hB6Eq : W.b₆ = 9 * (x₃ ^ 2 + 4 * y₆) := by
    rw [b₆, h₃, h₆]
    ring
  have hδ : ¬ (3 : ℤ_[3]) ∣ x₃ ^ 2 + 4 * y₆ := fun ⟨m, hm⟩ =>
    hRest ⟨m, by rw [hB6Eq]; linear_combination 9 * hm⟩
  obtain ⟨g, hg⟩ : (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    refine prime_three_padic_int.dvd_of_dvd_pow (n := 2) ⟨β * (x₃ ^ 2 + 4 * y₆) - 4 * z, ?_⟩
    have := W.b_relation
    rw [b₄, hB6Eq, h₂, h₃, h₄, h₈] at this
    exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination this)
  have hB4Eq : W.b₄ = 9 * g := by
    rw [b₄, h₃, h₄]
    linear_combination 3 * hg
  exact fun hΔ => type_iv_factor_not_dvd_by_three_cubed (β := β) (g := g) hδ
    (three_pow_dvd_of_four_delta_eq (k := 5) (by rw [four_delta_eq_b_invariants, hB4Eq, hB6Eq, h₂]; ring) hΔ)

theorem three_adic_tate_discriminant_bounds : ThreeUnstarredDiscriminantBounds :=
  ⟨type_ii_three_pow_six_not_dvd_delta, type_iii_three_pow_seven_not_dvd_delta, type_iv_three_pow_eight_not_dvd_delta⟩

end ArithmeticResults
