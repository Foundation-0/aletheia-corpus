import Ising.Shared.Lattice.Periods.CubicPhiRat

/-!
# The lattice return product `Φ ∈ 1 + tℤ⟦t⟧` of the simple cubic lattice

With `u_m = cubicReturn m` the number of closed walks of length `m` on `ℤ³` from the origin,
the lattice return product is `Φ(t) = exp (-∑_{m ≥ 1} u_m t ^ m / m)`; equivalently
`Φ = exp (CT log (1 - t P₀))` with `P₀ = ∑_i (X_i + X_i⁻¹)`. Its coefficients are integers
(`cubicPhiRat_coeff_int`), so it is defined here as an integral power series:

* `cubicPhi : ℤ⟦t⟧`, with `cubicPhi_map` (its image in `ℚ⟦t⟧` is `cubicPhiRat`);
* `cubicPhi_constantCoeff`: `Φ(0) = 1`;
* `cubicPhi_derivative`: the defining equation `t Φ' = -(∑_{m ≥ 1} u_m t ^ m) Φ`;
* `cubicPhi_unique`, `cubicPhi_unique_rat`: `Φ` is the only series over `ℤ` (resp. over `ℚ`)
  with constant coefficient `1` solving this equation;
* `cubicPhi_coeff_odd`, `cubicPhi_even`, `cubicPhi_rescale_neg`: `Φ` is even, `Φ(t) = Φ₁(t²)`
  with `Φ₁ ∈ 1 + tℤ⟦t⟧`;
* `cubicPhi_coeff_one`, `cubicPhi_coeff_two`: `Φ = 1 - 3 t² + O(t³)`.
-/

open PowerSeries

namespace Ising3D

/-- The lattice return product `Φ(t) = exp (-∑_{m ≥ 1} u_m t ^ m / m)` of the simple cubic
lattice, an integral power series; `u_m = cubicReturn m` is the number of closed walks of
length `m` on `ℤ³` from the origin. (The coefficients of the rational series `cubicPhiRat` are
integers by `cubicPhiRat_coeff_int`; see `cubicPhi_map`.) -/
noncomputable def cubicPhi : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ⌊coeff n cubicPhiRat⌋

/-- The image of the integral lattice return product in `ℚ⟦t⟧` is the rational one. -/
theorem cubicPhi_map : map (Int.castRingHom ℚ) cubicPhi = cubicPhiRat := by
  ext n
  obtain ⟨z, hz⟩ := cubicPhiRat_coeff_int n
  rw [coeff_map, cubicPhi, coeff_mk, hz, Int.floor_intCast]
  rfl

/-- The lattice return product has constant coefficient `1`. -/
theorem cubicPhi_constantCoeff : PowerSeries.constantCoeff cubicPhi = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cubicPhi, coeff_mk, coeff_zero_eq_constantCoeff_apply,
    cubicPhiRat_constantCoeff, Int.floor_one]

/-- **The defining logarithmic-derivative equation** of the lattice return product:
`t Φ' = -(∑_{m ≥ 1} u_m t ^ m) Φ`. -/
theorem cubicPhi_derivative :
    PowerSeries.X * PowerSeries.derivative cubicPhi =
      -(PowerSeries.mk fun m ↦ if m = 0 then 0 else (cubicReturn m : ℤ)) * cubicPhi := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have h := cubicReturnSeries_map (Int.castRingHom ℚ)
  rw [cubicReturnSeries] at h
  rw [map_mul, map_mul, map_neg, cubicPhi_map_derivative, cubicPhi_map, map_X, h]
  exact cubicPhiRat_derivative

/-- **Uniqueness over `ℤ`**: an integral power series with constant coefficient `1` satisfying
`t G' = -(∑_{m ≥ 1} u_m t ^ m) G` is the lattice return product. -/
theorem cubicPhi_unique (G : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff G = 1)
    (hG : PowerSeries.X * PowerSeries.derivative G =
      -(PowerSeries.mk fun m ↦ if m = 0 then 0 else (cubicReturn m : ℤ)) * G) :
    G = cubicPhi :=
  cubicPhi_logDeriv_unique (cubicReturnSeries_constantCoeff ℤ) hG cubicPhi_derivative
    (h0.trans cubicPhi_constantCoeff.symm)

/-- **Uniqueness over `ℚ`**: a rational power series with constant coefficient `1` satisfying
`t G' = -(∑_{m ≥ 1} u_m t ^ m) G` is the image of the lattice return product; in particular it
has integer coefficients. -/
theorem cubicPhi_unique_rat (G : PowerSeries ℚ) (h0 : PowerSeries.constantCoeff G = 1)
    (hG : PowerSeries.X * PowerSeries.derivative G =
      -(PowerSeries.mk fun m ↦ if m = 0 then 0 else (cubicReturn m : ℚ)) * G) :
    G = PowerSeries.map (Int.castRingHom ℚ) cubicPhi := by
  rw [cubicPhi_map]
  exact cubicPhi_logDeriv_unique (cubicReturnSeries_constantCoeff ℚ) hG cubicPhiRat_derivative
    (h0.trans cubicPhiRat_constantCoeff.symm)

/-- The coefficient recursion of the lattice return product:
`n · [t ^ n] Φ = -∑_{i + j = n} [t ^ i] U · [t ^ j] Φ`, with `U = ∑_{m ≥ 1} u_m t ^ m`. -/
theorem cubicPhi_coeff_rec (n : ℕ) :
    (n : ℤ) * coeff n cubicPhi =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if p.1 = 0 then 0 else (cubicReturn p.1 : ℤ)) * coeff p.2 cubicPhi := by
  have h := congrArg (coeff n) cubicPhi_derivative
  rw [cubicPhi_coeff_X_mul_derivative, neg_mul, map_neg, coeff_mul] at h
  simpa only [coeff_mk] using h

/-- The odd coefficients of the lattice return product vanish. -/
theorem cubicPhi_coeff_odd {n : ℕ} (hn : Odd n) : coeff n cubicPhi = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := cubicPhi_coeff_rec n
    have hz : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if p.1 = 0 then 0 else (cubicReturn p.1 : ℤ)) * coeff p.2 cubicPhi = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases h1 : p.1 = 0
      · simp only [h1, ↓reduceIte, zero_mul]
      · rcases Nat.even_or_odd p.1 with he | ho
        · have ho2 : Odd p.2 := by
            rcases Nat.even_or_odd p.2 with he2 | ho2
            · exact absurd (hp' ▸ he.add he2) (Nat.not_even_iff_odd.2 hn)
            · exact ho2
          rw [ih p.2 (by omega) ho2, mul_zero]
        · simp only [h1, ↓reduceIte, cubicReturn_odd ho, Nat.cast_zero, zero_mul]
    rw [hz, neg_zero] at h
    have hn0 : (n : ℤ) ≠ 0 := by
      have := Nat.odd_iff.1 hn
      omega
    exact (mul_eq_zero.1 h).resolve_left hn0

/-- **The lattice return product is even**: `Φ(t) = Φ₁(t²)` for an integral power series `Φ₁`
with constant coefficient `1`, i.e. `[t ^ (2n)] Φ = [t ^ n] Φ₁` and `[t ^ (2n + 1)] Φ = 0`. -/
theorem cubicPhi_even :
    ∃ Φ₁ : PowerSeries ℤ, PowerSeries.constantCoeff Φ₁ = 1 ∧
      (∀ n, coeff (2 * n) cubicPhi = coeff n Φ₁) ∧ ∀ n, coeff (2 * n + 1) cubicPhi = 0 := by
  refine ⟨PowerSeries.mk fun n ↦ coeff (2 * n) cubicPhi, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, mul_zero,
      coeff_zero_eq_constantCoeff_apply, cubicPhi_constantCoeff]
  · rw [coeff_mk]
  · exact cubicPhi_coeff_odd ⟨n, rfl⟩

/-- The lattice return product is invariant under `t ↦ -t`. -/
theorem cubicPhi_rescale_neg : rescale (-1 : ℤ) cubicPhi = cubicPhi := by
  ext n
  rw [coeff_rescale]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul]
  · rw [cubicPhi_coeff_odd ho, mul_zero]

/-- The coefficient of `t` in the lattice return product vanishes. -/
theorem cubicPhi_coeff_one : coeff 1 cubicPhi = 0 :=
  cubicPhi_coeff_odd odd_one

/-- The coefficient of `t²` in the lattice return product is `-3`:
`Φ = 1 - 3 t² + O(t⁴)`. -/
theorem cubicPhi_coeff_two : coeff 2 cubicPhi = -3 := by
  have h := cubicPhi_coeff_rec 2
  have h0 : coeff 0 cubicPhi = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, cubicPhi_constantCoeff]
  rw [show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl] at h
  simp [cubicReturn_two, cubicPhi_coeff_one, h0] at h
  omega

end Ising3D
