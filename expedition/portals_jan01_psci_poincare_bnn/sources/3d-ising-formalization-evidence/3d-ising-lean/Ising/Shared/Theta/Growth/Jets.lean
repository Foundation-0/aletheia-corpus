import Ising.Shared.Theta.Growth.Involution
import Ising.Shared.Theta.CharacteristicTwo.Gauge

/-!
# Stage C2: jet fields and jet bases (Proposition 5.3)

Proposition 5.3 of the article on the cubic Ising model in the coordinate `z` of the library:
the normalised jets `a_j(𝔍⁷)`, `j < 2ⁿ`, are linearly independent over `F₂(z)`
(`artIndep_jet_basis`), and the first `2ⁿ` normalised jets of `𝔍` generate the theta field
`L_n` (`artIndep_jetField_eq`).

The last involution `σ` of `L_{m+1}/L_m` (`artTower_sigma`, `N = 2^{m+1}`, `M = N/2 = 2^m`):

* acts on the Lucas coefficients `C_j = Σ_r binom((r²-1)/8, j) u_{m+1,r}` (`artTower_C_sum`) by
  `σ C_j = C_j + [M ≤ j] C_{j-M}` (`artTower_sigma_C`): it exchanges `u_{m+1,r}` and
  `u_{m+1,2N-r}`, and `(2N - r)²/8 ≡ r²/8 + M (mod N)`, `binom(e + M, j) ≡ binom(e, j) +
  binom(e, j - M)` (`artTower_choose_add_two_pow`);
* fixes the first `N` coefficients of `τ = ν(s) - 1` (they lie in `L_m`), whose `M`-th power is
  `z^{-M} t^M` modulo `t^N` (`artTower_tau_pow`); by the chain rule `ν(Y) = C(τ)`,
  `σ a_j(Y) = a_j(Y) + [M ≤ j] z^{-M} a_{j-M}(Y)` (`artTower_sigma_jetY`);
* by the gauge relation `ν(𝔍)⁷ = ν(Y)^c F` (`modTwoGauge_key`, `c` odd, `F` over `L_m`),
  `σ a_j(𝔍⁷) = a_j(𝔍⁷) + [M ≤ j] z^{-M} a_{j-M}(𝔍⁷)` (`artTower_sigma_jet`).

Applying `σ - 1` to a relation `Σ_{j<N} c_j a_j(𝔍⁷) = 0` and inducting on `m` gives the
independence; since the `2ⁿ` jets lie in `F₂(z)(a_j(𝔍) : j < 2ⁿ) ⊆ L_n` and
`[L_n : F₂(z)] = 2ⁿ` (`artIndep_tower_finrank`), the jet field is `L_n`.
-/

open PowerSeries

namespace Ising3D

/-! ## Truncated series and automorphisms -/

section Trunc

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}

/-- Congruences modulo `t^N` are multiplicative. -/
theorem artTower_dvd_mul {R : Type*} [CommRing R] {N : ℕ} {F F' G G' : R⟦X⟧}
    (hF : (X : R⟦X⟧) ^ N ∣ F - F') (hG : (X : R⟦X⟧) ^ N ∣ G - G') :
    (X : R⟦X⟧) ^ N ∣ F * G - F' * G' := by
  have e : F * G - F' * G' = F * (G - G') + (F - F') * G' := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hG _) (dvd_mul_of_dvd_left hF _)

/-- Congruences modulo `t^N` are compatible with powers. -/
theorem artTower_dvd_pow {R : Type*} [CommRing R] {N : ℕ} {F F' : R⟦X⟧}
    (hF : (X : R⟦X⟧) ^ N ∣ F - F') (c : ℕ) : (X : R⟦X⟧) ^ N ∣ F ^ c - F' ^ c :=
  dvd_trans hF (sub_dvd_pow_sub_pow F F' c)

/-- An automorphism of `L` applied coefficientwise to a series over `F₂((z))`. -/
noncomputable def artTower_sigS (σ : L ≃ₐ[RatFunc (ZMod 2)] L)
    (A : PowerSeries (LaurentSeries (ZMod 2))) : PowerSeries (LaurentSeries (ZMod 2)) :=
  PowerSeries.mk fun i ↦ artTower_ext σ (coeff i A)

/-- The coefficients of `artTower_sigS σ A`. -/
theorem artTower_sigS_coeff (σ : L ≃ₐ[RatFunc (ZMod 2)] L)
    (A : PowerSeries (LaurentSeries (ZMod 2))) (i : ℕ) :
    coeff i (artTower_sigS σ A) = artTower_ext σ (coeff i A) := by
  rw [artTower_sigS, coeff_mk]

/-- `σ` applied coefficientwise is multiplicative modulo `t^N` on series whose first `N`
coefficients lie in `L`. -/
theorem artTower_sigS_mul (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {N : ℕ}
    {A B : PowerSeries (LaurentSeries (ZMod 2))} (hA : modTwoCoeffsIn L N A)
    (hB : modTwoCoeffsIn L N B) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣
      artTower_sigS σ (A * B) - artTower_sigS σ A * artTower_sigS σ B := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, artTower_sigS_coeff, coeff_mul, coeff_mul, sub_eq_zero]
  have hmem : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 A ∈ L ∧ coeff p.2 B ∈ L := by
    intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact ⟨hA _ (by omega), hB _ (by omega)⟩
  rw [artTower_ext_sum σ _ _ fun p hp ↦ mul_mem (hmem p hp).1 (hmem p hp).2]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [artTower_ext_mul σ (hmem p hp).1 (hmem p hp).2, artTower_sigS_coeff, artTower_sigS_coeff]

/-- `σ` applied coefficientwise to the series `1`. -/
theorem artTower_sigS_one (σ : L ≃ₐ[RatFunc (ZMod 2)] L) : artTower_sigS σ 1 = 1 := by
  refine PowerSeries.ext fun i ↦ ?_
  rw [artTower_sigS_coeff, coeff_one]
  split_ifs
  · have h := artTower_ext_algebraMap σ 1
    rwa [map_one] at h
  · exact artTower_ext_zero σ

/-- `σ` applied coefficientwise commutes with powers modulo `t^N`. -/
theorem artTower_sigS_pow (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {N : ℕ}
    {A : PowerSeries (LaurentSeries (ZMod 2))} (hA : modTwoCoeffsIn L N A) (c : ℕ) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣
      artTower_sigS σ (A ^ c) - artTower_sigS σ A ^ c := by
  induction c with
  | zero => rw [pow_zero, pow_zero, artTower_sigS_one, sub_self]; exact dvd_zero _
  | succ c ih =>
    have h1 := artTower_sigS_mul σ (modTwoCoeffsIn_pow hA c) hA
    have h2 : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣
        artTower_sigS σ (A ^ c) * artTower_sigS σ A - artTower_sigS σ A ^ c * artTower_sigS σ A :=
      artTower_dvd_mul ih (by rw [sub_self]; exact dvd_zero _)
    rw [pow_succ, pow_succ]
    have e : artTower_sigS σ (A ^ c * A) - artTower_sigS σ A ^ c * artTower_sigS σ A =
        (artTower_sigS σ (A ^ c * A) - artTower_sigS σ (A ^ c) * artTower_sigS σ A) +
          (artTower_sigS σ (A ^ c) * artTower_sigS σ A -
            artTower_sigS σ A ^ c * artTower_sigS σ A) := by ring
    rw [e]
    exact dvd_add h1 h2

/-- If the first `N` coefficients of `A` are fixed by `σ`, so is `A` modulo `t^N`. -/
theorem artTower_sigS_fix (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {N : ℕ}
    {A : PowerSeries (LaurentSeries (ZMod 2))}
    (hA : ∀ i < N, artTower_ext σ (coeff i A) = coeff i A) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ artTower_sigS σ A - A := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, artTower_sigS_coeff, hA i hi, sub_self]

/-- Congruent series modulo `t^N` have congruent images modulo `t^N`. -/
theorem artTower_sigS_congr (σ : L ≃ₐ[RatFunc (ZMod 2)] L) {N : ℕ}
    {A B : PowerSeries (LaurentSeries (ZMod 2))}
    (h : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ A - B) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ artTower_sigS σ A - artTower_sigS σ B := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  have h' := h i hi
  rw [map_sub, sub_eq_zero] at h'
  rw [map_sub, artTower_sigS_coeff, artTower_sigS_coeff, h', sub_self]

/-- `artTower_ext σ` commutes with multiplication by natural numbers on `L`. -/
theorem artTower_ext_nsmul (σ : L ≃ₐ[RatFunc (ZMod 2)] L) (k : ℕ) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ L) : artTower_ext σ (k • x) = k • artTower_ext σ x := by
  rw [nsmul_eq_mul, nsmul_eq_mul, show (k : LaurentSeries (ZMod 2)) =
    algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) k from (map_natCast _ k).symm,
    artTower_ext_mul σ (IntermediateField.algebraMap_mem L _) hx, artTower_ext_algebraMap]

end Trunc

/-! ## The action of the last involution on the Lucas coefficients -/

/-- Over `F₂`, `binom(e + 2^m, j) = binom(e, j) + [2^m ≤ j] binom(e, j - 2^m)`
(`(1 + t)^{2^m} = 1 + t^{2^m}`). -/
theorem artTower_choose_add_two_pow (e m j : ℕ) :
    ((e + 2 ^ m).choose j : ZMod 2) =
      (e.choose j : ZMod 2) + if 2 ^ m ≤ j then (e.choose (j - 2 ^ m) : ZMod 2) else 0 := by
  rw [← Polynomial.coeff_one_add_X_pow, ← Polynomial.coeff_one_add_X_pow, pow_add,
    add_pow_char_pow (1 : Polynomial (ZMod 2)) Polynomial.X 2 m, one_pow, mul_add, mul_one,
    Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
  split_ifs <;> simp [Polynomial.coeff_one_add_X_pow]

/-- The Lucas coefficients `C_j = ((q^j ∂^{[j]} Θ) ∘ s)/(Θ ∘ s)` as sums of theta ratios:
`C_j = Σ_r binom((r²-1)/8, j) u_{n,r}` for `j < 2ⁿ` (`thetaTower_lucas`). -/
theorem artTower_C_sum (n j : ℕ) (hj : j < 2 ^ n) :
    modTwoJetsC thetaTowerJacobi modTwoS j =
      ∑ r ∈ thetaTowerOdd n, ((r ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS n (r : ℤ) := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom modTwoS modTwo_S_spec.2.1
  rw [modTwoJetsC, thetaTower_lucas n j hj, ← hφ, ← hφ, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, thetaTowerU, ← hφ, ← hφ, smul_div_assoc]

/-- The Lucas coefficients `C_j`, `j < 2ⁿ`, lie in `L_n`. -/
theorem artTower_C_mem (n j : ℕ) (hj : j < 2 ^ n) :
    modTwoJetsC thetaTowerJacobi modTwoS j ∈ thetaTowerField modTwoS n := by
  rw [artTower_C_sum n j hj]
  exact sum_mem fun r hr ↦ nsmul_mem
    (IntermediateField.subset_adjoin _ (thetaTowerGens modTwoS n) ⟨n, le_rfl, r, hr, rfl⟩) _

/-- The exponents of siblings: for odd `0 < r < 2^{m+2}`,
`((2^{m+2} - r)² - 1)/8 ≡ (r² - 1)/8 + 2^m (mod 2^{m+1})`. -/
theorem artTower_exp_twist (m r : ℕ) (hr : r ∈ thetaTowerOdd (m + 1)) :
    ((2 ^ (m + 2) - r) ^ 2 - 1) / 8 % 2 ^ (m + 1) = ((r ^ 2 - 1) / 8 + 2 ^ m) % 2 ^ (m + 1) := by
  obtain ⟨hlt, hodd⟩ := (thetaTowerField_mem_odd _ _).mp hr
  have hlt' : r < 2 ^ (m + 2) := by rwa [show m + 1 + 1 = m + 2 from rfl] at hlt
  obtain ⟨E, hE⟩ := thetaTowerLattice_odd_sq hodd
  have hodd' : Odd (2 ^ (m + 2) - r) :=
    Nat.Even.sub_odd hlt'.le (Nat.even_pow.mpr ⟨even_two, by omega⟩) hodd
  obtain ⟨E', hE'⟩ := thetaTowerLattice_odd_sq hodd'
  rw [show (r ^ 2 - 1) / 8 = E by omega, show ((2 ^ (m + 2) - r) ^ 2 - 1) / 8 = E' by omega]
  have h1 : ((2 ^ (m + 2) - r : ℕ) : ℤ) = 2 ^ (m + 2) - r := by
    rw [Nat.cast_sub hlt'.le]
    push_cast
    ring
  have h2 : ((2 ^ (m + 2) - r : ℕ) : ℤ) ^ 2 = 8 * E' + 1 := by exact_mod_cast hE'
  have h3 : (r : ℤ) ^ 2 = 8 * E + 1 := by exact_mod_cast hE
  rw [h1] at h2
  obtain ⟨t, rfl⟩ := hodd
  have hz : (E' : ℤ) = ((E + 2 ^ m : ℕ) : ℤ) + 2 ^ (m + 1) * (2 ^ m - t - 1) := by
    have e8 : (8 : ℤ) * E' = 8 * (((E + 2 ^ m : ℕ) : ℤ) + 2 ^ (m + 1) * (2 ^ m - t - 1)) := by
      have e1 : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by ring
      have e2 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [e1] at h2
      rw [e2]
      push_cast at h2 h3 ⊢
      linear_combination h3 - h2
    linarith
  have hmod : (E' : ℤ) % ((2 ^ (m + 1) : ℕ) : ℤ) =
      ((E + 2 ^ m : ℕ) : ℤ) % ((2 ^ (m + 1) : ℕ) : ℤ) := by
    rw [hz, show ((2 : ℤ) ^ (m + 1)) = ((2 ^ (m + 1) : ℕ) : ℤ) by push_cast; ring,
      Int.add_mul_emod_self_left]
  exact_mod_cast hmod

/-- In `F₂((z))`, multiplication by naturals only depends on their parity. -/
theorem artTower_nsmul_eq_of_cast {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2))
    (x : LaurentSeries (ZMod 2)) : a • x = b • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ← Nat.cast_smul_eq_nsmul (ZMod 2), h]

/-- **The last involution on the Lucas coefficients** (`N = 2^{m+1}`, `M = 2^m`, `j < N`):
`σ C_j = C_j + [M ≤ j] C_{j-M}`. -/
theorem artTower_sigma_C (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    artTower_ext (artTower_sigma m) (modTwoJetsC thetaTowerJacobi modTwoS j) =
      modTwoJetsC thetaTowerJacobi modTwoS j +
        if 2 ^ m ≤ j then modTwoJetsC thetaTowerJacobi modTwoS (j - 2 ^ m) else 0 := by
  have hu : ∀ r ∈ thetaTowerOdd (m + 1),
      thetaTowerU modTwoS (m + 1) (r : ℤ) ∈ thetaTowerField modTwoS (m + 1) :=
    fun r hr ↦ IntermediateField.subset_adjoin _ _ ⟨m + 1, le_rfl, r, hr, rfl⟩
  have hlt : ∀ r ∈ thetaTowerOdd (m + 1), r < 2 ^ (m + 2) := fun r hr ↦ by
    have := ((thetaTowerField_mem_odd _ _).mp hr).1
    rwa [show m + 1 + 1 = m + 2 from rfl] at this
  have hterm : ∀ r ∈ thetaTowerOdd (m + 1), artTower_ext (artTower_sigma m)
      (((r ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS (m + 1) (r : ℤ)) =
        ((r ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS (m + 1) ((2 ^ (m + 2) - r : ℕ) : ℤ) := by
    intro r hr
    rw [artTower_ext_nsmul _ _ (hu r hr),
      artTower_sigma_U m ((Int.odd_natCast r).mpr ((thetaTowerField_mem_odd _ _).mp hr).2)]
    congr 1
    refine artTower_U_congr _ _ (Or.inr ⟨1, ?_⟩)
    rw [Nat.cast_sub (hlt r hr).le]
    push_cast
    ring
  have hinv : ∀ r ∈ thetaTowerOdd (m + 1), 2 ^ (m + 2) - r ∈ thetaTowerOdd (m + 1) := by
    intro r hr
    obtain ⟨h1, h2⟩ := (thetaTowerField_mem_odd _ _).mp hr
    refine (thetaTowerField_mem_odd _ _).mpr ⟨?_, Nat.Even.sub_odd (hlt r hr).le
      (Nat.even_pow.mpr ⟨even_two, by omega⟩) h2⟩
    have := h2.pos
    have := Nat.one_le_two_pow (n := m + 2)
    rw [show m + 1 + 1 = m + 2 from rfl]
    omega
  have hreindex : ∑ r ∈ thetaTowerOdd (m + 1),
      ((r ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS (m + 1) ((2 ^ (m + 2) - r : ℕ) : ℤ) =
      ∑ r ∈ thetaTowerOdd (m + 1),
        (((2 ^ (m + 2) - r) ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS (m + 1) (r : ℤ) := by
    refine Finset.sum_nbij' (fun r ↦ 2 ^ (m + 2) - r) (fun r ↦ 2 ^ (m + 2) - r) hinv hinv
      (fun r hr ↦ by have := hlt r hr; omega)
      (fun r hr ↦ by have := hlt r hr; omega) (fun r hr ↦ ?_)
    have := hlt r hr
    simp only [show 2 ^ (m + 2) - (2 ^ (m + 2) - r) = r by omega]
  have hcoef : ∀ r ∈ thetaTowerOdd (m + 1),
      (((2 ^ (m + 2) - r) ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS (m + 1) (r : ℤ) =
        ((r ^ 2 - 1) / 8).choose j • thetaTowerU modTwoS (m + 1) (r : ℤ) +
          if 2 ^ m ≤ j then ((r ^ 2 - 1) / 8).choose (j - 2 ^ m) •
            thetaTowerU modTwoS (m + 1) (r : ℤ) else 0 := by
    intro r hr
    have hc : (((((2 ^ (m + 2) - r) ^ 2 - 1) / 8).choose j : ℕ) : ZMod 2) =
        ((((r ^ 2 - 1) / 8 + 2 ^ m).choose j : ℕ) : ZMod 2) := by
      rw [thetaTowerLucas_choose_mod (m + 1) _ j hj, artTower_exp_twist m r hr,
        ← thetaTowerLucas_choose_mod (m + 1) _ j hj]
    rw [artTower_nsmul_eq_of_cast hc, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      artTower_choose_add_two_pow, add_smul, Nat.cast_smul_eq_nsmul]
    split_ifs
    · rw [Nat.cast_smul_eq_nsmul]
    · rw [zero_smul]
  rw [artTower_C_sum (m + 1) j hj,
    artTower_ext_sum _ _ _ (fun r hr ↦ nsmul_mem (hu r hr) _), Finset.sum_congr rfl hterm,
    hreindex, Finset.sum_congr rfl hcoef, Finset.sum_add_distrib]
  congr 1
  split_ifs with hMj
  · rw [artTower_C_sum (m + 1) (j - 2 ^ m) (by omega)]
  · rw [Finset.sum_const_zero]

/-! ## The increment `τ = ν(s) - 1` and the jets of `Y` -/

/-- Frobenius on power series in characteristic two:
`[t^j] F^{2^k} = [2^k ∣ j] ([t^{j/2^k}] F)^{2^k}`. -/
theorem artTower_coeff_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (F : R⟦X⟧) (k j : ℕ) :
    coeff j (F ^ 2 ^ k) = if 2 ^ k ∣ j then coeff (j / 2 ^ k) F ^ 2 ^ k else 0 := by
  have h := map_iterateFrobenius_expand (R := R) 2 two_ne_zero F k
  rw [← h, coeff_map, coeff_expand]
  split_ifs with hd
  · rw [iterateFrobenius_def]
  · rw [map_zero]

/-- The increment `τ = ν(s) - 1 = s(z + t)/s(z) - 1` of the coordinate `s(z)`. -/
noncomputable def artTower_tau : PowerSeries (LaurentSeries (ZMod 2)) :=
  modTwoNormTaylor modTwoS - 1

/-- `τ` has no constant term. -/
theorem artTower_tau_constantCoeff : constantCoeff artTower_tau = 0 := by
  rw [artTower_tau, map_sub, modTwoJets_normTaylor_constantCoeff thetaTowerField_S_ne_zero,
    map_one, sub_self]

/-- The gauge relation `s Y⁸ (1 + z)⁴ = z` for normalised Taylor series. -/
theorem artTower_tau_rel :
    modTwoNormTaylor modTwoS * (modTwoNormTaylor thetaTowerY ^ 8 *
        (1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) ^ 4) =
      (1 + C (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X) ^ 1 :=
  modTwoJets_norm_rel modTwoS thetaTowerY 1 (by rw [pow_one]; exact thetaTower_Y_rel.2.1)

/-- The linear coefficient of `τ` is `1/z`. -/
theorem artTower_tau_coeff_one :
    coeff 1 artTower_tau = (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ := by
  have hY : constantCoeff (modTwoNormTaylor thetaTowerY) = 1 :=
    modTwoGauge_normTaylor_constantCoeff _ (by rw [modTwoGauge_Y_constantCoeff]; exact one_ne_zero)
  rw [artTower_tau, modTwoJets_coeff_one_sigma hY
    (modTwoJets_normTaylor_constantCoeff thetaTowerField_S_ne_zero)
    (modTwoJets_linear_constantCoeff _) artTower_tau_rel, pow_one, map_add, coeff_one,
    coeff_C_mul, coeff_X]
  simp

/-- The first `2^{m+1}` coefficients of `τ` lie in `L_m` (they are rational in the first
`2^{m-2}` jets of `Y`, through `ν(Y)⁸`). -/
theorem artTower_tau_coeffsIn (m : ℕ) :
    modTwoCoeffsIn (thetaTowerField modTwoS m) (2 ^ (m + 1)) artTower_tau := by
  have hY : constantCoeff (modTwoNormTaylor thetaTowerY) = 1 :=
    modTwoGauge_normTaylor_constantCoeff _ (by rw [modTwoGauge_Y_constantCoeff]; exact one_ne_zero)
  have hYm : modTwoCoeffsIn (thetaTowerField modTwoS m) ((2 ^ (m + 1) + 1) / 2)
      (modTwoNormTaylor thetaTowerY) := by
    rw [show (2 ^ (m + 1) + 1) / 2 = 2 ^ m by rw [pow_succ]; omega, ← thetaTower_jets_b m]
    exact modTwoJets_coeffsIn_jetField _ _
  have h8 : modTwoCoeffsIn (thetaTowerField modTwoS m) (2 ^ (m + 1))
      (modTwoNormTaylor thetaTowerY ^ 8) := by
    rw [show modTwoNormTaylor thetaTowerY ^ 8 = (modTwoNormTaylor thetaTowerY ^ 2) ^ 4 by ring]
    exact modTwoCoeffsIn_pow (modTwoJets_coeffsIn_sq hYm) 4
  exact modTwoJets_sigma_coeffsIn hY (modTwoJets_linear_constantCoeff _) artTower_tau_rel
    (modTwoJets_one_add_coeffsIn _ _)
    (modTwoCoeffsIn_pow (modTwoJets_coeffsIn_linear (inv_mem (modTwoJets_single_mem _))) 1) h8

/-- `τ^{2^m} ≡ z^{-2^m} t^{2^m}` modulo `t^{2^{m+1}}` (Frobenius). -/
theorem artTower_tau_pow (m : ℕ) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ (2 ^ (m + 1)) ∣ artTower_tau ^ 2 ^ m -
      C ((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ ^ 2 ^ m) * X ^ 2 ^ m := by
  have hchar := modTwo_laurent_charP
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, artTower_coeff_pow_two_pow, coeff_C_mul_X_pow]
  have hpos : 0 < 2 ^ m := by positivity
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  split_ifs with hd he he
  · subst he
    rw [Nat.div_self hpos, artTower_tau_coeff_one, sub_self]
  · obtain ⟨k, rfl⟩ := hd
    have hk : k = 0 := by
      by_contra hk0
      have : k = 1 ∨ 2 ≤ k := by omega
      rcases this with rfl | hk2
      · exact he (mul_one _)
      · have : 2 ^ m * 2 ≤ 2 ^ m * k := Nat.mul_le_mul_left _ hk2
        omega
    subst hk
    rw [mul_zero, Nat.zero_div, coeff_zero_eq_constantCoeff_apply, artTower_tau_constantCoeff,
      zero_pow (by positivity), sub_zero]
  · exact absurd (he ▸ dvd_refl _) hd
  · rw [sub_zero]

/-- The jets of `Y` through the chain rule: `a_j(Y) = Σ_{d ≤ j} C_d [t^j] τ^d`
(`modTwoJets_chain`). -/
theorem artTower_jetY_eq (j : ℕ) :
    modTwoJet thetaTowerY j = ∑ d ∈ Finset.range (j + 1),
      modTwoJetsC thetaTowerJacobi modTwoS d * coeff j (artTower_tau ^ d) := by
  have h := congrArg (coeff j) (modTwoJets_chain thetaTowerJacobi modTwoS modTwo_S_spec.2.1
    thetaTowerField_S_ne_zero)
  rw [show modTwoComp thetaTowerJacobi modTwoS = thetaTowerY from rfl, modTwoNormTaylor, coeff_mk,
    show modTwoNormTaylor modTwoS - 1 = artTower_tau from rfl,
    modTwo_coeff_subst _ _ artTower_tau_constantCoeff] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [coeff_mk, artTower_tau]

/-- **The last involution on the jets of `Y`** (`N = 2^{m+1}`, `M = 2^m`, `j < N`):
`σ a_j(Y) = a_j(Y) + [M ≤ j] z^{-M} a_{j-M}(Y)`. -/
theorem artTower_sigma_jetY (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    artTower_ext (artTower_sigma m) (modTwoJet thetaTowerY j) = modTwoJet thetaTowerY j +
      if 2 ^ m ≤ j then (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ ^ 2 ^ m *
        modTwoJet thetaTowerY (j - 2 ^ m) else 0 := by
  have hτ := artTower_tau_coeffsIn m
  have hτd : ∀ d, coeff j (artTower_tau ^ d) ∈ thetaTowerField modTwoS m :=
    fun d ↦ modTwoCoeffsIn_pow hτ d j hj
  have hmono := thetaTower_mono modTwoS (Nat.le_succ m)
  have hC : ∀ d ∈ Finset.range (j + 1),
      modTwoJetsC thetaTowerJacobi modTwoS d ∈ thetaTowerField modTwoS (m + 1) :=
    fun d hd ↦ artTower_C_mem (m + 1) d (by have := Finset.mem_range.mp hd; omega)
  have hs : HasSubst artTower_tau := HasSubst.of_constantCoeff_zero' artTower_tau_constantCoeff
  rw [artTower_jetY_eq, artTower_ext_sum _ _ _ fun d hd ↦ mul_mem (hC d hd) (hmono (hτd d))]
  have hterm : ∀ d ∈ Finset.range (j + 1), artTower_ext (artTower_sigma m)
      (modTwoJetsC thetaTowerJacobi modTwoS d * coeff j (artTower_tau ^ d)) =
        modTwoJetsC thetaTowerJacobi modTwoS d * coeff j (artTower_tau ^ d) +
          coeff d (X ^ 2 ^ m * PowerSeries.mk (modTwoJetsC thetaTowerJacobi modTwoS)) *
            coeff j (artTower_tau ^ d) := by
    intro d hd
    rw [artTower_ext_mul _ (hC d hd) (hmono (hτd d)), artTower_sigma_ext_fix m (hτd d),
      artTower_sigma_C m d (by have := Finset.mem_range.mp hd; omega), coeff_X_pow_mul', add_mul]
    split_ifs <;> simp [coeff_mk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← artTower_jetY_eq,
    ← modTwo_coeff_subst _ _ artTower_tau_constantCoeff, subst_mul hs, subst_pow hs, subst_X hs]
  congr 1
  have hchain : (PowerSeries.mk (modTwoJetsC thetaTowerJacobi modTwoS)).subst artTower_tau =
      modTwoNormTaylor thetaTowerY :=
    (modTwoJets_chain thetaTowerJacobi modTwoS modTwo_S_spec.2.1 thetaTowerField_S_ne_zero).symm
  rw [hchain]
  have hdvd := artTower_dvd_mul (artTower_tau_pow m)
    (show (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ (m + 1) ∣
      modTwoNormTaylor thetaTowerY - modTwoNormTaylor thetaTowerY by
        rw [sub_self]; exact dvd_zero _)
  rw [X_pow_dvd_iff] at hdvd
  have h := hdvd j hj
  rw [map_sub, sub_eq_zero] at h
  rw [h, mul_assoc, coeff_C_mul, coeff_X_pow_mul', modTwoNormTaylor, coeff_mk]
  split_ifs <;> simp

/-! ## The jets of the actual series -/

/-- Chaining congruences modulo `t^N`. -/
theorem artTower_dvd_trans {N : ℕ} {A B D : PowerSeries (LaurentSeries (ZMod 2))}
    (h1 : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ A - B)
    (h2 : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ B - D) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ A - D := by
  have h := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at h

/-- In characteristic two, `(1 + a t^M)^c ≡ 1 + a t^M` modulo `t^{2M}` for odd `c`. -/
theorem artTower_one_add_pow_odd (a : LaurentSeries (ZMod 2)) (m : ℕ) {c : ℕ} (hc : Odd c) :
    (X : PowerSeries (LaurentSeries (ZMod 2))) ^ (2 ^ (m + 1)) ∣
      (1 + C a * X ^ 2 ^ m) ^ c - (1 + C a * X ^ 2 ^ m) := by
  have hchar : CharP (PowerSeries (LaurentSeries (ZMod 2))) 2 :=
    @bulkModTwo_charP _ _ modTwo_laurent_charP
  have h2 : (2 : PowerSeries (LaurentSeries (ZMod 2))) = 0 := CharTwo.two_eq_zero
  obtain ⟨k, rfl⟩ := hc
  have hsq : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ (2 ^ (m + 1)) ∣
      (1 + C a * X ^ 2 ^ m) ^ 2 - 1 :=
    ⟨C a ^ 2, by
      have e : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ (2 ^ (m + 1)) = (X ^ 2 ^ m) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [e]
      linear_combination (C a * X ^ 2 ^ m) * h2⟩
  have hk := artTower_dvd_pow hsq k
  rw [one_pow, ← pow_mul] at hk
  have e : (1 + C a * X ^ 2 ^ m) ^ (2 * k + 1) - (1 + C a * X ^ 2 ^ m) =
      ((1 + C a * X ^ 2 ^ m) ^ (2 * k) - 1) * (1 + C a * X ^ 2 ^ m) := by ring
  rw [e]
  exact dvd_mul_of_dvd_left hk _

/-- **The last involution on the jets of `𝔍⁷`** (`N = 2^{m+1}`, `M = 2^m`, `j < N`):
`σ a_j(𝔍⁷) = a_j(𝔍⁷) + [M ≤ j] z^{-M} a_{j-M}(𝔍⁷)`. -/
theorem artTower_sigma_jet (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    artTower_ext (artTower_sigma m) (modTwoJet (modTwoJz ^ 7) j) =
      modTwoJet (modTwoJz ^ 7) j +
        if 2 ^ m ≤ j then (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ ^ 2 ^ m *
          modTwoJet (modTwoJz ^ 7) (j - 2 ^ m) else 0 := by
  obtain ⟨F, -, hF, hkey⟩ := modTwoGauge_key (m - 2)
  obtain ⟨a, ha⟩ : ∃ a, a = (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ ^ 2 ^ m := ⟨_, rfl⟩
  rw [← ha]
  have hν7 : modTwoNormTaylor (modTwoJz ^ 7) = modTwoNormTaylor modTwoJz ^ 7 :=
    modTwoGauge_normTaylor_pow _ (by rw [modTwoGauge_Jz_constantCoeff]; exact one_ne_zero) 7
  have hmono := thetaTower_mono modTwoS (Nat.le_succ m)
  have hFm : modTwoCoeffsIn (thetaTowerField modTwoS m) (2 ^ (m + 1)) F :=
    modTwoCoeffsIn_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
      (hF _ (thetaTower_mono modTwoS (by omega)))
  have hFL : modTwoCoeffsIn (thetaTowerField modTwoS (m + 1)) (2 ^ (m + 1)) F :=
    fun i hi ↦ hmono (hFm i hi)
  have hYL : modTwoCoeffsIn (thetaTowerField modTwoS (m + 1)) (2 ^ (m + 1))
      (modTwoNormTaylor thetaTowerY) := by
    rw [← thetaTower_jets_b (m + 1)]
    exact modTwoJets_coeffsIn_jetField _ _
  have hfixF := artTower_sigS_fix (artTower_sigma m) (N := 2 ^ (m + 1)) (A := F)
    fun i hi ↦ artTower_sigma_ext_fix m (hFm i hi)
  have hσY : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ (2 ^ (m + 1)) ∣
      artTower_sigS (artTower_sigma m) (modTwoNormTaylor thetaTowerY) -
        (1 + C a * X ^ 2 ^ m) * modTwoNormTaylor thetaTowerY := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, artTower_sigS_coeff, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', modTwoNormTaylor, coeff_mk, artTower_sigma_jetY m i hi, ← ha]
    split_ifs <;> simp
  have hc : Odd (7 + 10 * thetaTowerMu (m - 2)) := ⟨3 + 5 * thetaTowerMu (m - 2), by ring⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = 7 + 10 * thetaTowerMu (m - 2) := ⟨_, rfl⟩
  rw [← hcdef] at hkey hc
  have h1 := artTower_sigS_mul (artTower_sigma m) (modTwoCoeffsIn_pow hYL c) hFL
  have h2 := artTower_dvd_mul (artTower_sigS_pow (artTower_sigma m) hYL c) hfixF
  have h3 := artTower_dvd_mul (artTower_dvd_pow hσY c)
    (show (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ (m + 1) ∣ F - F by
      rw [sub_self]; exact dvd_zero _)
  have h4 := artTower_dvd_mul (artTower_one_add_pow_odd a m hc)
    (show (X : PowerSeries (LaurentSeries (ZMod 2))) ^ 2 ^ (m + 1) ∣
      modTwoNormTaylor thetaTowerY ^ c * F - modTwoNormTaylor thetaTowerY ^ c * F by
      rw [sub_self]; exact dvd_zero _)
  have hall := artTower_dvd_trans (artTower_dvd_trans h1 h2)
    (artTower_dvd_trans h3 (by rw [mul_pow, mul_assoc]; exact h4))
  rw [← hkey, ← hν7] at hall
  rw [X_pow_dvd_iff] at hall
  have h := hall j hj
  rw [map_sub, sub_eq_zero, artTower_sigS_coeff, add_mul, one_mul, map_add, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul'] at h
  rw [show modTwoJet (modTwoJz ^ 7) j = coeff j (modTwoNormTaylor (modTwoJz ^ 7)) by
    rw [modTwoNormTaylor, coeff_mk], h, modTwoNormTaylor, coeff_mk, coeff_mk]
  split_ifs <;> simp

/-! ## Jet bases and jet fields -/

/-- The first `2ⁿ` normalised jets of `𝔍` lie in `L_n` (gauge relation `modTwoGauge_key`, the
jets of `Y`, odd roots). -/
theorem artTower_jetField_le (n : ℕ) :
    modTwoJetField modTwoJz (2 ^ n) ≤ thetaTowerField modTwoS n := by
  obtain ⟨F, -, hF, hkey⟩ := modTwoGauge_key (n - 3)
  have hY : modTwoCoeffsIn (thetaTowerField modTwoS n) (2 ^ n) (modTwoNormTaylor thetaTowerY) := by
    rw [← thetaTower_jets_b n]
    exact modTwoJets_coeffsIn_jetField _ _
  have hF' : modTwoCoeffsIn (thetaTowerField modTwoS n) (2 ^ n) F :=
    modTwoCoeffsIn_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
      (hF _ (thetaTower_mono modTwoS (by omega)))
  have hJ7 : modTwoCoeffsIn (thetaTowerField modTwoS n) (2 ^ n) (modTwoNormTaylor modTwoJz ^ 7) :=
    hkey ▸ modTwoCoeffsIn_mul (modTwoCoeffsIn_pow hY _) hF'
  refine modTwoJets_jetField_le (modTwoCoeffsIn_of_pow_odd ?_ ⟨3, rfl⟩ hJ7)
  exact modTwoGauge_normTaylor_constantCoeff _ (by
    rw [modTwoGauge_Jz_constantCoeff]
    exact one_ne_zero)

/-- The jets `a_j(𝔍⁷)`, `j < N`, lie in the field of the first `N` jets of `𝔍`. -/
theorem artTower_jet7_mem (N j : ℕ) (hj : j < N) :
    modTwoJet (modTwoJz ^ 7) j ∈ modTwoJetField modTwoJz N := by
  have hν7 : modTwoNormTaylor (modTwoJz ^ 7) = modTwoNormTaylor modTwoJz ^ 7 :=
    modTwoGauge_normTaylor_pow _ (by rw [modTwoGauge_Jz_constantCoeff]; exact one_ne_zero) 7
  have h := modTwoCoeffsIn_pow (modTwoJets_coeffsIn_jetField modTwoJz N) 7 j hj
  rwa [← hν7, modTwoNormTaylor, coeff_mk] at h

/-- `a_0(𝔍⁷) = 1`. -/
theorem artTower_jet7_zero : modTwoJet (modTwoJz ^ 7) 0 = 1 := by
  rw [modTwoJet, hasseObsDeriv_zero]
  exact div_self (modTwoGauge_coe_ne_zero (by
    rw [map_pow, modTwoGauge_Jz_constantCoeff, one_pow]
    exact one_ne_zero))

/-- `z^{-M} = algebraMap (X⁻¹)^M` is a rational function. -/
theorem artTower_inv_single_pow (M : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ ^ M =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (RatFunc.X⁻¹ ^ M) := by
  rw [map_pow, map_inv₀, modTwo_algebraMap_X]

/-- **Independence of the jets** `a_j(𝔍⁷)`, `j < 2ⁿ`, over `F₂(z)`, in the form of relations
indexed by `ℕ`. Induction on `n` with the last involution (`artTower_sigma_jet`). -/
theorem artTower_jet_indep (n : ℕ) : ∀ c : ℕ → RatFunc (ZMod 2),
    ∑ j ∈ Finset.range (2 ^ n), c j • modTwoJet (modTwoJz ^ 7) j = 0 → ∀ j < 2 ^ n, c j = 0 := by
  induction n with
  | zero =>
    intro c hc j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rw [pow_zero, Finset.sum_range_one, artTower_jet7_zero, Algebra.smul_def, mul_one] at hc
    exact (map_eq_zero_iff _
      (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).injective).mp hc
  | succ m ih =>
    intro c hc
    have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hmem : ∀ j < 2 ^ (m + 1), modTwoJet (modTwoJz ^ 7) j ∈ thetaTowerField modTwoS (m + 1) :=
      fun j hj ↦ artTower_jetField_le (m + 1) (artTower_jet7_mem _ j hj)
    -- apply the last involution
    have hσ := congrArg (artTower_ext (artTower_sigma m)) hc
    rw [artTower_ext_sum _ _ _ fun j hj ↦ IntermediateField.smul_mem _
      (hmem j (Finset.mem_range.mp hj)), artTower_ext_zero] at hσ
    have hterm : ∀ j ∈ Finset.range (2 ^ (m + 1)), artTower_ext (artTower_sigma m)
        (c j • modTwoJet (modTwoJz ^ 7) j) = c j • modTwoJet (modTwoJz ^ 7) j +
          if 2 ^ m ≤ j then (c j * RatFunc.X⁻¹ ^ 2 ^ m) • modTwoJet (modTwoJz ^ 7) (j - 2 ^ m)
            else 0 := by
      intro j hj
      rw [artTower_ext_smul _ _ (hmem j (Finset.mem_range.mp hj)),
        artTower_sigma_jet m j (Finset.mem_range.mp hj), smul_add]
      split_ifs
      · rw [artTower_inv_single_pow, ← Algebra.smul_def, smul_smul]
      · rw [smul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hc, zero_add, hM,
      Finset.sum_range_add] at hσ
    have hlow : ∑ x ∈ Finset.range (2 ^ m), (if 2 ^ m ≤ x then (c x * RatFunc.X⁻¹ ^ 2 ^ m) •
        modTwoJet (modTwoJz ^ 7) (x - 2 ^ m) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have := Finset.mem_range.mp hx
        simp only [show ¬ 2 ^ m ≤ x by omega, ↓reduceIte]
    rw [hlow, zero_add] at hσ
    simp only [show ∀ x, 2 ^ m ≤ 2 ^ m + x from fun x ↦ Nat.le_add_right _ _, ↓reduceIte,
      Nat.add_sub_cancel_left] at hσ
    have hhigh := ih (fun x ↦ c (2 ^ m + x) * RatFunc.X⁻¹ ^ 2 ^ m) hσ
    have hX : (RatFunc.X⁻¹ : RatFunc (ZMod 2)) ^ 2 ^ m ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
    have hhigh' : ∀ x < 2 ^ m, c (2 ^ m + x) = 0 := fun x hx ↦
      (mul_eq_zero.mp (hhigh x hx)).resolve_right hX
    rw [hM, Finset.sum_range_add] at hc
    have hzero : ∑ x ∈ Finset.range (2 ^ m), c (2 ^ m + x) • modTwoJet (modTwoJz ^ 7) (2 ^ m + x) =
        0 := Finset.sum_eq_zero fun x hx ↦ by rw [hhigh' x (Finset.mem_range.mp hx), zero_smul]
    rw [hzero, add_zero] at hc
    have hlow' := ih c hc
    intro j hj
    rcases Nat.lt_or_ge j (2 ^ m) with h | h
    · exact hlow' j h
    · have := hhigh' (j - 2 ^ m) (by omega)
      rwa [Nat.add_sub_cancel' h] at this

/-- **Jet bases (Proposition 5.3).** The jets `a_j(𝔍⁷)`, `j < 2ⁿ`, are linearly independent
over `F₂(z)` (hence a basis of the level-`n` field). -/
theorem artIndep_jet_basis (n : ℕ) :
    LinearIndependent (RatFunc (ZMod 2)) (fun j : Fin (2 ^ n) ↦ modTwoJet (modTwoJz ^ 7) j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let c : ℕ → RatFunc (ZMod 2) := fun j ↦ if h : j < 2 ^ n then g ⟨j, h⟩ else 0
  have hc : ∑ j ∈ Finset.range (2 ^ n), c j • modTwoJet (modTwoJz ^ 7) j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ c j • modTwoJet (modTwoJz ^ 7) j), ← hg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c, j.2, ↓reduceDIte]
  have h := artTower_jet_indep n c hc i i.2
  simpa only [c, i.2, ↓reduceDIte] using h

/-- **Jet fields (Proposition 5.3).** The first `2ⁿ` normalised jets of `𝔍` generate the
level-`n` theta field. -/
theorem artIndep_jetField_eq (n : ℕ) :
    modTwoJetField modTwoJz (2 ^ n) = thetaTowerField modTwoS n := by
  have hle := artTower_jetField_le n
  have := thetaTower_finiteDimensional n
  have hfd : FiniteDimensional (RatFunc (ZMod 2)) (modTwoJetField modTwoJz (2 ^ n)) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  refine IntermediateField.eq_of_le_of_finrank_le hle ?_
  rw [artIndep_tower_finrank]
  let v : Fin (2 ^ n) → modTwoJetField modTwoJz (2 ^ n) :=
    fun j ↦ ⟨modTwoJet (modTwoJz ^ 7) j, artTower_jet7_mem _ _ j.2⟩
  have hv : LinearIndependent (RatFunc (ZMod 2)) v :=
    LinearIndependent.of_comp (modTwoJetField modTwoJz (2 ^ n)).val.toLinearMap
      (artIndep_jet_basis n)
  have h := hv.fintype_card_le_finrank
  rwa [Fintype.card_fin] at h

end Ising3D
