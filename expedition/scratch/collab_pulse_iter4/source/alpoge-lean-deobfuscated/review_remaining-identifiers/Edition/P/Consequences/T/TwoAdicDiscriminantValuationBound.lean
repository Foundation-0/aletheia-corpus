/- Reading edition
Establishes 2-adic non-divisibility lemmas for units and a scaled cubic-discriminant
polynomial over ℤ_[2] with valuation at most 7, then applies them to prove a conditional
Weierstrass curve implication.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private lemma not_two_dvd_mul {a b : ℤ_[2]} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) : ¬ 2 ∣ a * b :=
  fun h ↦ ((PadicInt.prime_p (p := 2)).dvd_or_dvd (by exact_mod_cast h)).elim
    (fun h ↦ ha (by exact_mod_cast h)) (fun h ↦ hb (by exact_mod_cast h))

private lemma not_two_dvd_add_two_mul {a : ℤ_[2]} (ha : ¬ 2 ∣ a) (r : ℤ_[2]) :
    ¬ 2 ∣ a + 2 * r :=
  fun h ↦ ha ((dvd_add_left (dvd_mul_right 2 r)).1 h)

private lemma not_two_pow_dvd_of_lt {x u : ℤ_[2]} {e N : ℕ} (hx : x = 2 ^ e * u) (hu : ¬ 2 ∣ u)
    (he : e < N) : ¬ (2 : ℤ_[2]) ^ N ∣ x := by
  intro h
  have h' := (pow_dvd_pow 2 he).trans h
  rw [hx, pow_succ] at h'
  exact hu ((mul_dvd_mul_iff_left (pow_ne_zero e two_ne_zero)).1 h')

private lemma scaled_discriminant_two_val_le_seven (s t c w : ℤ_[2]) (j : ℕ) (hc : ¬ 2 ∣ c) (hw : ¬ 2 ∣ w)
    (hst : ¬ 2 ∣ s ∨ ∃ s' t', s = 2 * s' ∧ t = 2 * t' ∧ ¬ 2 ∣ s') :
    ∃ e u, e ≤ 7 ∧ ¬ 2 ∣ u ∧ -32 * s ^ 2 * w - 64 * 2 ^ (j + 2) * t ^ 3 -
      27 * (2 ^ (j + 2)) ^ 2 * c ^ 2 + 72 * 2 ^ (j + 2) * s * t * c = 2 ^ e * u := by
  have hcc := not_two_dvd_mul hc hc
  rcases hst with hs | ⟨s', t', rfl, rfl, hs⟩
  · rcases j with _ | j
    · exact ⟨4, c * c + 2 * (-14 * c ^ 2 - s ^ 2 * w - 8 * t ^ 3 + 9 * s * t * c), by norm_num,
        not_two_dvd_add_two_mul hcc _, by ring⟩
    · exact ⟨5, s * s * w + 2 * (-(s ^ 2 * w) - 8 * 2 ^ j * t ^ 3 - 27 * (2 ^ j) ^ 2 * c ^ 2 +
        9 * 2 ^ j * s * t * c), by norm_num,
        not_two_dvd_add_two_mul (not_two_dvd_mul (not_two_dvd_mul hs hs) hw) _, by ring⟩
  · rcases j with _ | _ | j
    · exact ⟨4, c * c + 2 * (-14 * c ^ 2 - 4 * s' ^ 2 * w - 64 * t' ^ 3 + 36 * s' * t' * c),
        by norm_num, not_two_dvd_add_two_mul hcc _, by ring⟩
    · exact ⟨6, c * c + 2 * (-14 * c ^ 2 - s' ^ 2 * w - 32 * t' ^ 3 + 18 * s' * t' * c),
        by norm_num, not_two_dvd_add_two_mul hcc _, by ring⟩
    · exact ⟨7, s' * s' * w + 2 * (-(s' ^ 2 * w) - 32 * 2 ^ j * t' ^ 3 -
        27 * (2 ^ j) ^ 2 * c ^ 2 + 18 * 2 ^ j * s' * t' * c), by norm_num,
        not_two_dvd_add_two_mul (not_two_dvd_mul (not_two_dvd_mul hs hs) hw) _, by ring⟩

theorem two_adic_weierstrass_disc_bound : TwoOddTypeIStarBoundsOfB8 := by
  intro _ n hn W hW
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨⟨⟨⟨α, ha₁⟩, ⟨β, ha₂⟩, ⟨γ, ha₃⟩, ⟨δ, haFour⟩, ⟨ε, haSix⟩⟩, hNotTwoDvd⟩, hStarCond⟩ := hW
  simp only [SatisfiesStarCondition2, show Odd (2 * j + 1) from ⟨j, rfl⟩, ↓reduceIte] at hStarCond
  rw [show (2 * j + 1 + 4) / 2 = j + 2 by omega] at ha₃
  rw [show (2 * j + 1 + 5) / 2 = j + 2 + 1 by omega] at haFour
  rw [show 2 * j + 1 + 3 = 2 * (j + 2) by omega] at haSix
  rw [show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by omega] at hStarCond
  simp only [Nat.cast_ofNat] at ha₁ ha₂ ha₃ haFour haSix hNotTwoDvd hStarCond ⊢
  have hβ : ¬ 2 ∣ β := fun ⟨b, hb⟩ ↦ hNotTwoDvd ⟨b, by rw [ha₂, hb]; ring⟩
  have hc : ¬ 2 ∣ γ * γ + 2 * (2 * ε) := by
    rintro ⟨c, hc⟩
    refine hStarCond ⟨c, ?_⟩
    rw [WeierstrassCurve.b₆, ha₃, haSix]
    linear_combination (2 : ℤ_[2]) ^ (2 * (j + 2)) * hc
  have hγ : ¬ 2 ∣ γ := fun h ↦ hc (dvd_add (h.mul_left γ) (dvd_mul_right 2 _))
  have hw := not_two_dvd_add_two_mul (not_two_dvd_mul (not_two_dvd_mul hβ hγ) hγ)
    (α ^ 2 * ε + 2 * β * ε - α * γ * δ - δ ^ 2)
  have hst : ¬ 2 ∣ α * α + 2 * β ∨ ∃ s' t', α * α + 2 * β = 2 * s' ∧
      2 * δ + α * γ = 2 * t' ∧ ¬ 2 ∣ s' := by
    by_cases hα : 2 ∣ α
    · obtain ⟨a, rfl⟩ := hα
      exact .inr ⟨β + 2 * a ^ 2, δ + a * γ, by ring, by ring, not_two_dvd_add_two_mul hβ _⟩
    · exact .inl (not_two_dvd_add_two_mul (not_two_dvd_mul hα hα) β)
  obtain ⟨e, u, he, hu, hG⟩ := scaled_discriminant_two_val_le_seven _ _ _ _ j hc hw hst
  refine not_two_pow_dvd_of_lt (e := 2 * (j + 2) + e) ?_ hu (by omega)
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ha₁, ha₂, ha₃, haFour, haSix]
  linear_combination (2 : ℤ_[2]) ^ (2 * (j + 2)) * hG

end ArithmeticResults
