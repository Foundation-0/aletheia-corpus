import Ising.Shared.Lattice.Periods.TorusDetTrace
import Ising.Shared.Lattice.Periods.TorusDetJacobi
import Ising.Shared.Lattice.Periods.CubicPhiSeries

/-!
# The lattice return product over `ℚ` and its integrality

Let `u_m = cubicReturn m` be the number of closed walks of length `m` on `ℤ³` from the origin and
`U(t) = ∑_{m ≥ 1} u_m t ^ m` the return series (`cubicReturnSeries R`, over any ring `R`).

* `cubicPhiRat : ℚ⟦t⟧` is the solution of `t F' = -U F`, `F(0) = 1`
  (`cubicPhiRat_constantCoeff`, `cubicPhiRat_derivative`), that is
  `F = exp (-∑_{m ≥ 1} u_m t ^ m / m)`; its coefficients are given by the recursion
  `(n + 1) c_{n + 1} = -∑_{i + j = n} u_{i + 1} c_j` (`cubicPhiRatCoeff`).
* `torusDet_coeff_eq_of_logDeriv`: over a domain `R` of characteristic zero, every solution `G`
  of `t G' = -U G`, `G(0) = 1`, satisfies `[t ^ k] det (1 - t A_L) = [t ^ k] G ^ (L³)` for
  `L ≥ 3` and `k < L`, where `A_L` is the adjacency matrix of the torus `(ℤ/L)³`. Indeed both
  sides solve logarithmic-derivative equations, with data `∑_{m ≥ 1} tr (A_L ^ m) t ^ m` and
  `L³ U`, and these agree below order `L` by `torusDet_trace_pow`.
* `cubicPhiRat_torusDet`: the case `R = ℚ`, `G = cubicPhiRat`, with the integral determinant.
* `cubicPhiRat_coeff_int`: **integrality**, every coefficient of `cubicPhiRat` is an integer.
  For the coefficient of `t ^ n` take the two side lengths `L₁ = n + 3` and `L₂ = n + 4`; the
  volumes `L₁³` and `L₂³` are coprime, so `a L₁³ = b L₂³ + 1` for some `a`, `b`, whence
  `F · D₂ ^ b ≡ D₁ ^ a` modulo `t ^ (n + 1)` with `D_i = det (1 - t A_{L_i}) ∈ 1 + tℤ[t]`, and
  `D₂ ^ b` is invertible in `ℤ⟦t⟧`.
-/

open PowerSeries

namespace Ising3D

/-- The return series `U(t) = ∑_{m ≥ 1} u_m t ^ m` of the simple cubic lattice over the ring
`R`, where `u_m = cubicReturn m`. -/
noncomputable def cubicReturnSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else (cubicReturn m : R)

/-- The coefficients of the return series. -/
theorem cubicReturnSeries_coeff (R : Type*) [CommRing R] (m : ℕ) :
    coeff m (cubicReturnSeries R) = if m = 0 then 0 else (cubicReturn m : R) :=
  coeff_mk _ _

/-- The return series has no constant term. -/
theorem cubicReturnSeries_constantCoeff (R : Type*) [CommRing R] :
    constantCoeff (cubicReturnSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cubicReturnSeries_coeff]
  simp

/-- The return series is compatible with a change of coefficients. -/
theorem cubicReturnSeries_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (cubicReturnSeries R) = cubicReturnSeries S := by
  ext m
  rw [coeff_map, cubicReturnSeries_coeff, cubicReturnSeries_coeff]
  split_ifs <;> simp

/-- **The determinant of the torus against a solution of the return equation**: over a domain
`R` of characteristic zero let `G` satisfy `t G' = -U G` and `G(0) = 1`. Then for `L ≥ 3` and
`k < L` the coefficients of `t ^ k` in `det (1 - t A_L)` and in `G ^ (L³)` agree, `A_L` being
the adjacency matrix of the torus `(ℤ/L)³`. -/
theorem torusDet_coeff_eq_of_logDeriv {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {G : PowerSeries R} (h0 : constantCoeff G = 1)
    (hG : X * derivative G = -cubicReturnSeries R * G) (k : ℕ) (hk : k < L) :
    (1 - (Polynomial.X : Polynomial R) • (torusDetAdj L R).map Polynomial.C).det.coeff k =
      coeff k (G ^ L ^ 3) := by
  rw [← Polynomial.coeff_coe]
  refine cubicPhi_logDeriv_congr L ?_ ?_ ?_ (torusDet_logDeriv (torusDetAdj L R))
    (cubicPhi_logDeriv_pow hG (L ^ 3)) ?_ k hk
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  · rw [map_mul, cubicReturnSeries_constantCoeff, mul_zero]
  · intro m hm
    rw [coeff_mk, ← nsmul_eq_mul, map_nsmul, cubicReturnSeries_coeff, torusDet_trace_pow hL R hm]
    split_ifs <;> simp
  · rw [Polynomial.constantCoeff_coe, torusDet_coeff_zero, map_pow, h0, one_pow]

/-- The coefficients `c_n` of the rational lattice return product: `c_0 = 1` and
`(n + 1) c_{n + 1} = -∑_{i ≤ n} u_{i + 1} c_{n - i}`. -/
def cubicPhiRatCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    -(∑ i : Fin (n + 1), (cubicReturn (i + 1) : ℚ) * cubicPhiRatCoeff (n - i)) / (n + 1)

/-- The lattice return product over `ℚ`: the power series `F` with `F(0) = 1` and
`t F' = -(∑_{m ≥ 1} u_m t ^ m) F`, i.e. `F = exp (-∑_{m ≥ 1} u_m t ^ m / m)`. -/
noncomputable def cubicPhiRat : PowerSeries ℚ := PowerSeries.mk cubicPhiRatCoeff

/-- The recursion for the coefficients of the rational lattice return product, as a sum over
the antidiagonal. -/
theorem cubicPhiRatCoeff_succ (n : ℕ) :
    ((n : ℚ) + 1) * cubicPhiRatCoeff (n + 1) =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (cubicReturn (p.1 + 1) : ℚ) * cubicPhiRatCoeff p.2 := by
  rw [cubicPhiRatCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (cubicReturn (i + 1) : ℚ) * cubicPhiRatCoeff j) n, Finset.sum_range]
  field_simp

/-- The rational lattice return product has constant coefficient `1`. -/
theorem cubicPhiRat_constantCoeff : constantCoeff cubicPhiRat = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cubicPhiRat, coeff_mk, cubicPhiRatCoeff]

/-- **The return equation over `ℚ`**: `t F' = -(∑_{m ≥ 1} u_m t ^ m) F` for the rational
lattice return product `F`. -/
theorem cubicPhiRat_derivative :
    X * derivative cubicPhiRat = -cubicReturnSeries ℚ * cubicPhiRat := by
  ext n
  rw [cubicPhi_coeff_X_mul_derivative, neg_mul, map_neg, coeff_mul]
  cases n with
  | zero => simp [cubicReturnSeries_coeff]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [cubicReturnSeries_coeff, cubicPhiRat, coeff_mk, ↓reduceIte, zero_mul, zero_add,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [← cubicPhiRatCoeff_succ]
    push_cast
    rfl

/-- The adjacency matrix of the torus is compatible with a change of coefficients. -/
theorem torusDetAdj_map (L : ℕ) [NeZero L] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (torusDetAdj L R).map f = torusDetAdj L S := by
  ext a b
  rw [Matrix.map_apply, torusDetAdj, torusDetAdj, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **The determinant of the torus against the rational lattice return product**: for `L ≥ 3`
and `k < L`, `[t ^ k] det (1 - t A_L) = [t ^ k] F ^ (L³)` in `ℚ`, where the determinant is
computed over `ℤ`. -/
theorem cubicPhiRat_torusDet {L : ℕ} [NeZero L] (hL : 3 ≤ L) (k : ℕ) (hk : k < L) :
    (((1 - (Polynomial.X : Polynomial ℤ) • (torusDetAdj L ℤ).map Polynomial.C).det.coeff k : ℤ) :
      ℚ) = coeff k (cubicPhiRat ^ L ^ 3) := by
  rw [← torusDet_coeff_eq_of_logDeriv hL cubicPhiRat_constantCoeff cubicPhiRat_derivative k hk,
    ← torusDetAdj_map L (Int.castRingHom ℚ), ← torusDet_map_det, Polynomial.coeff_map]
  rfl

/-- **Integrality of the lattice return product**: every coefficient of the rational series
`F = exp (-∑_{m ≥ 1} u_m t ^ m / m)` is an integer. -/
theorem cubicPhiRat_coeff_int (n : ℕ) : ∃ z : ℤ, coeff n cubicPhiRat = z := by
  have hdvd : ∀ L : ℕ, [NeZero L] → 3 ≤ L → n < L →
      (X : PowerSeries ℚ) ^ (n + 1) ∣ cubicPhiRat ^ L ^ 3 - map (Int.castRingHom ℚ)
        (((1 - (Polynomial.X : Polynomial ℤ) • (torusDetAdj L ℤ).map Polynomial.C).det :
          Polynomial ℤ) : PowerSeries ℤ) := by
    intro L _ hL hn
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_map, Polynomial.coeff_coe, sub_eq_zero]
    exact (cubicPhiRat_torusDet hL k (by omega)).symm
  have h1 := hdvd (n + 3) (by omega) (by omega)
  have h2 := hdvd (n + 4) (by omega) (by omega)
  set D₁ : PowerSeries ℤ := (((1 - (Polynomial.X : Polynomial ℤ) •
    (torusDetAdj (n + 3) ℤ).map Polynomial.C).det : Polynomial ℤ) : PowerSeries ℤ) with hD₁
  set D₂ : PowerSeries ℤ := (((1 - (Polynomial.X : Polynomial ℤ) •
    (torusDetAdj (n + 4) ℤ).map Polynomial.C).det : Polynomial ℤ) : PowerSeries ℤ) with hD₂
  have hcop : Nat.Coprime ((n + 3) ^ 3) ((n + 4) ^ 3) := by
    apply Nat.Coprime.pow
    rw [show n + 4 = n + 3 + 1 from rfl, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
    (Nat.one_lt_pow (by norm_num) (by omega))
  have hab : (n + 3) ^ 3 * a = (n + 4) ^ 3 * ((n + 3) ^ 3 * a / (n + 4) ^ 3) + 1 := by
    conv_lhs => rw [← Nat.div_add_mod ((n + 3) ^ 3 * a) ((n + 4) ^ 3), ha]
  set b : ℕ := (n + 3) ^ 3 * a / (n + 4) ^ 3
  have hpow : (cubicPhiRat ^ (n + 3) ^ 3) ^ a = (cubicPhiRat ^ (n + 4) ^ 3) ^ b * cubicPhiRat := by
    rw [← pow_mul, ← pow_mul, hab, pow_succ]
  have e1 := h1.trans (sub_dvd_pow_sub_pow _ _ a)
  have e2 := h2.trans (sub_dvd_pow_sub_pow _ _ b)
  have e3 : (X : PowerSeries ℚ) ^ (n + 1) ∣
      cubicPhiRat * map (Int.castRingHom ℚ) (D₂ ^ b) - map (Int.castRingHom ℚ) (D₁ ^ a) := by
    have h3 : cubicPhiRat * map (Int.castRingHom ℚ) (D₂ ^ b) - map (Int.castRingHom ℚ) (D₁ ^ a) =
        ((cubicPhiRat ^ (n + 3) ^ 3) ^ a - map (Int.castRingHom ℚ) D₁ ^ a) -
          cubicPhiRat * ((cubicPhiRat ^ (n + 4) ^ 3) ^ b - map (Int.castRingHom ℚ) D₂ ^ b) := by
      rw [map_pow, map_pow, hpow]
      ring
    rw [h3]
    exact dvd_sub e1 (Dvd.dvd.mul_left e2 _)
  have hE : constantCoeff (D₂ ^ b) = 1 := by
    rw [map_pow, hD₂, Polynomial.constantCoeff_coe, torusDet_coeff_zero, one_pow]
  exact cubicPhi_coeff_int_of_mul (n + 1) cubicPhiRat (D₂ ^ b) (D₁ ^ a) hE e3 n
    (Nat.lt_succ_self n)

end Ising3D
