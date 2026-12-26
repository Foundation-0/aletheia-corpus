/- Reading edition
For type I₀*, derive divisibility conditions on y and the cubic at a point with singular
reduction. Use the discriminant scaling identity and the hypothesis that p⁷ does
not divide the cubic discriminant to cover these points by at most three classes.
-/

module
public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open ConductorCount2 WeierstrassCurve Polynomial

private lemma cubic_disc_scaling_identity {R : Type*} [CommRing R] {q a₂ a₄ a₆ x A B C : R}
    (hA : a₂ + 3 * x = q * A) (hB : 3 * x ^ 2 + 2 * a₂ * x + a₄ = q ^ 3 * B)
    (hC : x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ = q ^ 4 * C) :
    a₂ ^ 2 * a₄ ^ 2 - 4 * a₄ ^ 3 - 4 * a₂ ^ 3 * a₆ + 18 * a₂ * a₄ * a₆ - 27 * a₆ ^ 2 =
      q ^ 7 * (q * A ^ 2 * B ^ 2 - 4 * q ^ 2 * B ^ 3 - 4 * A ^ 3 * C + 18 * q * A * B * C -
        27 * q * C ^ 2) := by
  obtain rfl : a₂ = q * A - 3 * x := by linear_combination hA
  obtain rfl : a₄ = q ^ 3 * B - 3 * x ^ 2 - 2 * (q * A - 3 * x) * x := by linear_combination hB
  obtain rfl : a₆ = q ^ 4 * C - x ^ 3 - (q * A - 3 * x) * x ^ 2 -
      (q ^ 3 * B - 3 * x ^ 2 - 2 * (q * A - 3 * x) * x) * x := by
    linear_combination hC
  ring

variable {p : ℕ} [Fact p.Prime]

private lemma toZMod_eq_zero_iff_dvd2 {z : ℤ_[p]} : PadicInt.toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma singular_point_divisibility (hLocalInput14 : PadicProductDivisibility) {W : WeierstrassCurve ℤ_[p]}
    (hO : HasCoefficientOrders2 W 1 1 2 2 3) {x y : ℤ_[p]} (hc : IsPointReducingToOrigin W x y) :
    (p : ℤ_[p]) ^ 2 ∣ y ∧ (p : ℤ_[p]) ^ 4 ∣ x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, ⟨a₆, h₆⟩⟩ := hO
  obtain ⟨he, ⟨x, rfl⟩, -⟩ := hc
  rw [Affine.equation_iff] at he
  rw [pow_one] at h₁ h₂
  have hyc : y * (y + (W.a₁ * (p * x) + W.a₃)) =
      (p * x) ^ 3 + W.a₂ * (p * x) ^ 2 + W.a₄ * (p * x) + W.a₆ := by
    linear_combination he
  have hy : (p : ℤ_[p]) ^ (1 + 1) ∣ y := by
    refine hLocalInput14 p y (W.a₁ * (p * x) + W.a₃) 1 ⟨a₁ * x + a₃, by rw [h₁, h₃]; ring⟩ ?_
    exact hyc ▸ ⟨x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆, by rw [h₂, h₄, h₆]; ring⟩
  obtain ⟨y, rfl⟩ := hy
  refine ⟨⟨y, by ring⟩, ⟨y * (y + a₁ * x + a₃), ?_⟩⟩
  rw [← hyc, h₁, h₃]
  ring

theorem zero_star_cover_of_divisibility : ZeroStarCoverOfDivisibility := by
  intro hLocalInput14 p _ W hT
  have hT' : HasCoefficientOrders2 W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W := hT
  obtain ⟨hO, hD⟩ := hT'
  have hCoeffOrders := hO
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, ⟨a₆, h₆⟩⟩ := hCoeffOrders
  rw [pow_one] at h₁ h₂
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  set P : (ZMod p)[X] := X ^ 3 + C (PadicInt.toZMod a₂) * X ^ 2 + C (PadicInt.toZMod a₄) * X +
    C (PadicInt.toZMod a₆) with hP
  have hMonic : P.Monic := by rw [hP]; monicity!
  have hDegLe : P.natDegree ≤ 3 := by rw [hP]; compute_degree
  let A : ZMod p → Set ℤ_[p] := fun ρ ↦ {x | ∃ x', x = p * x' ∧ PadicInt.toZMod x' = ρ}
  refine ⟨P.roots.toList.map A, [], ?_, by simp, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨ρ, -, rfl⟩ x₁ y₁ x₂ y₂ hc₁ hc₂ ⟨x₁, rfl, rfl⟩ ⟨x₂, rfl, hx⟩
    obtain ⟨hy₁, hg₁⟩ := singular_point_divisibility hLocalInput14 hO hc₁
    obtain ⟨hy₂, -⟩ := singular_point_divisibility hLocalInput14 hO hc₂
    refine ⟨2, dvd_add (dvd_add (dvd_add hy₁ hy₂) ⟨a₁ * x₁, by rw [h₁]; ring⟩) ⟨a₃, h₃⟩,
      fun hN ↦ hD ?_⟩
    obtain ⟨d, hd⟩ := toZMod_eq_zero_iff_dvd2.1 (by rw [map_sub, hx, sub_self] :
      PadicInt.toZMod (x₂ - x₁) = 0)
    obtain rfl : x₂ = x₁ + p * d := by linear_combination hd
    obtain ⟨y₂, rfl⟩ := hy₂
    obtain ⟨B, hB⟩ : (p : ℤ_[p]) ^ 3 ∣ 3 * (p * x₁) ^ 2 + 2 * W.a₂ * (p * x₁) + W.a₄ := by
      convert dvd_sub hN (dvd_mul_right _ (x₁ * d + d * (2 * x₁ + p * d) + a₂ * d - a₁ * y₂))
        using 1
      rw [h₁, h₂]
      ring
    obtain ⟨E, hE⟩ := hg₁
    exact ⟨_, cubic_disc_scaling_identity (x := p * x₁) (A := a₂ + 3 * x₁) (by rw [h₂]; ring)
      hB hE⟩
  · intro x y hc
    obtain ⟨-, hg⟩ := singular_point_divisibility hLocalInput14 hO hc
    obtain ⟨x, rfl⟩ := hc.2.1
    rw [show (p * x) ^ 3 + W.a₂ * (p * x) ^ 2 + W.a₄ * (p * x) + W.a₆ =
        (p : ℤ_[p]) ^ 3 * (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) by rw [h₂, h₄, h₆]; ring,
      show (p : ℤ_[p]) ^ 4 = p ^ 3 * p by ring, mul_dvd_mul_iff_left (pow_ne_zero 3 hp0)] at hg
    have hRootMem : PadicInt.toZMod x ∈ P.roots := by
      rw [mem_roots hMonic.ne_zero, IsRoot.def, hP]
      simpa using toZMod_eq_zero_iff_dvd2.2 hg
    exact .inl ⟨A (PadicInt.toZMod x), List.mem_map.2 ⟨_, Multiset.mem_toList.2 hRootMem, rfl⟩,
      x, rfl, rfl⟩
  · simpa using (card_roots' P).trans hDegLe

end ArithmeticResults
