import Ising.Shared.Lattice.Coefficients.CoeffModel
import Ising.Shared.Lattice.Series.HtFreeEnergySymm
import Ising.Shared.Consequences.Arithmetic.EulerLog

/-!
# The exposed Euler exponents: statement C6 of `Challenge_full.lean`
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Swapping the first two exponents does not change the coefficient of the free energy. -/
theorem coeff_expo_swap_zero_one_htFreeEnergy (a j k : ℕ) :
    MvPowerSeries.coeff (expo j a k) htFreeEnergy =
      MvPowerSeries.coeff (expo a j k) htFreeEnergy := by
  have h : Finsupp.mapDomain (Equiv.swap 0 1) (expo a j k) = expo j a k := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    fin_cases i <;> rfl
  rw [← h, coeff_mapDomain_htFreeEnergy]

/-- Swapping the last two exponents does not change the coefficient of the free energy. -/
theorem coeff_expo_swap_one_two_htFreeEnergy (a j k : ℕ) :
    MvPowerSeries.coeff (expo a k j) htFreeEnergy =
      MvPowerSeries.coeff (expo a j k) htFreeEnergy := by
  have h : Finsupp.mapDomain (Equiv.swap 1 2) (expo a j k) = expo a k j := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    fin_cases i <;> rfl
  rw [← h, coeff_mapDomain_htFreeEnergy]

/-- The coefficient of `q^a u^j v^k` in the free energy, through the model `cNum` evaluated at
the exponents sorted in decreasing order. -/
theorem coeff_expo_htFreeEnergy_eq_cNum_sorted (a j k : ℕ) :
    MvPowerSeries.coeff (expo a j k) htFreeEnergy =
      (cNum (max a (max j k)) (a + j + k - max a (max j k) - min a (min j k))
        (min a (min j k)) : ℚ) / ((a + j + k).factorial : ℚ) := by
  have key : ∀ M d m : ℕ, (M = a ∧ d = j ∧ m = k) ∨ (M = j ∧ d = a ∧ m = k) ∨
      (M = a ∧ d = k ∧ m = j) ∨ (M = k ∧ d = j ∧ m = a) ∨ (M = j ∧ d = k ∧ m = a) ∨
      (M = k ∧ d = a ∧ m = j) →
      MvPowerSeries.coeff (expo M d m) htFreeEnergy =
        MvPowerSeries.coeff (expo a j k) htFreeEnergy := by
    intro M d m h
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ |
      ⟨h₁, h₂, h₃⟩ <;> rw [h₁, h₂, h₃]
    · exact coeff_expo_swap_zero_one_htFreeEnergy a j k
    · exact coeff_expo_swap_one_two_htFreeEnergy a j k
    · exact (coeff_expo_swap_zero_one_htFreeEnergy j k a).trans
        ((coeff_expo_swap_one_two_htFreeEnergy j a k).trans
          (coeff_expo_swap_zero_one_htFreeEnergy a j k))
    · exact (coeff_expo_swap_one_two_htFreeEnergy j a k).trans
        (coeff_expo_swap_zero_one_htFreeEnergy a j k)
    · exact (coeff_expo_swap_zero_one_htFreeEnergy a k j).trans
        (coeff_expo_swap_one_two_htFreeEnergy a j k)
  have hcases : ∀ M d m : ℕ, M = max a (max j k) → d = a + j + k - M - m →
      m = min a (min j k) →
      (M = a ∧ d = j ∧ m = k) ∨ (M = j ∧ d = a ∧ m = k) ∨
      (M = a ∧ d = k ∧ m = j) ∨ (M = k ∧ d = j ∧ m = a) ∨ (M = j ∧ d = k ∧ m = a) ∨
      (M = k ∧ d = a ∧ m = j) := by
    intro M d m hM hd hm
    rcases le_total j a with h₁ | h₁ <;> rcases le_total k j with h₂ | h₂ <;>
      rcases le_total k a with h₃ | h₃ <;>
      first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr <| Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by omega, by omega, by omega⟩
  rw [← key _ _ _ (hcases _ _ _ rfl rfl rfl), coeff_htFreeEnergy_eq_cNum]
  congr 3
  omega

/-- The coefficient of `tⁿ` in `p`, summed over the compositions `n = a + j + k`. -/
theorem coeff_isotropicSeries_eq_sum_range (n : ℕ) :
    PowerSeries.coeff n isotropicSeries = ∑ a ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n + 1 - a), MvPowerSeries.coeff (expo a j (n - a - j)) htFreeEnergy := by
  rw [coeff_isotropicSeries n (((Finset.range (n + 1)).sigma
    fun a ↦ Finset.range (n + 1 - a)).image fun p ↦ expo p.1 p.2 (n - p.1 - p.2))]
  · rw [Finset.sum_image, Finset.sum_sigma]
    intro p _ q _ h
    have h0 : p.1 = q.1 := congr($h 0)
    have h1 : p.2 = q.2 := congr($h 1)
    exact Sigma.ext h0 (heq_of_eq h1)
  · intro m
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
      change p.1 + p.2 + (n - p.1 - p.2) = n
      omega
    · intro h
      have hm : m 0 + m 1 + m 2 = n := by
        rw [← h, Finsupp.degree_eq_sum, Fin.sum_univ_three]
      refine ⟨⟨m 0, m 1⟩, ⟨?_, ?_⟩, ?_⟩
      · change m 0 < n + 1
        omega
      · change m 1 < n + 1 - m 0
        omega
      · ext i
        fin_cases i
        · rfl
        · rfl
        · change n - m 0 - m 1 = m 2
          omega

/-- The model value `cNum 3 0 0 = 0`. -/
theorem cNum_three_zero_zero : cNum 3 0 0 = 0 := by
  decide +kernel

/-- The model value `cNum 2 1 0 = 6`. -/
theorem cNum_two_one_zero : cNum 2 1 0 = 6 := by
  decide +kernel

/-- The model value `cNum 1 1 1 = 96`. -/
theorem cNum_one_one_one : cNum 1 1 1 = 96 := by
  decide +kernel

/-- The model value `cNum 4 0 0 = 0`. -/
theorem cNum_four_zero_zero : cNum 4 0 0 = 0 := by
  decide +kernel

/-- The model value `cNum 3 1 0 = 24`. -/
theorem cNum_three_one_zero : cNum 3 1 0 = 24 := by
  decide +kernel

/-- The model value `cNum 2 2 0 = 60`. -/
theorem cNum_two_two_zero : cNum 2 2 0 = 60 := by
  decide +kernel

/-- The model value `cNum 2 1 1 = 1392`. -/
theorem cNum_two_one_one : cNum 2 1 1 = 1392 := by
  decide +kernel

/-- The model value `cNum 5 0 0 = 0`. -/
theorem cNum_five_zero_zero : cNum 5 0 0 = 0 := by
  decide +kernel

/-- The model value `cNum 4 1 0 = 120`. -/
theorem cNum_four_one_zero : cNum 4 1 0 = 120 := by
  decide +kernel

/-- The model value `cNum 3 2 0 = 600`. -/
theorem cNum_three_two_zero : cNum 3 2 0 = 600 := by
  decide +kernel

/-- The model value `cNum 3 1 1 = 15360`. -/
theorem cNum_three_one_one : cNum 3 1 1 = 15360 := by
  decide +kernel

/-- The model value `cNum 2 2 1 = 62400`. -/
theorem cNum_two_two_one : cNum 2 2 1 = 62400 := by
  decide +kernel

/-- The model value `cNum 6 0 0 = 0`. -/
theorem cNum_six_zero_zero : cNum 6 0 0 = 0 := by
  decide +kernel

/-- The model value `cNum 5 1 0 = 720`. -/
theorem cNum_five_one_zero : cNum 5 1 0 = 720 := by
  decide +kernel

/-- The model value `cNum 4 2 0 = 6120`. -/
theorem cNum_four_two_zero : cNum 4 2 0 = 6120 := by
  decide +kernel

/-- The model value `cNum 3 3 0 = 13200`. -/
theorem cNum_three_three_zero : cNum 3 3 0 = 13200 := by
  decide +kernel

/-- The model value `cNum 4 1 1 = 162720`. -/
theorem cNum_four_one_one : cNum 4 1 1 = 162720 := by
  decide +kernel

/-- The model value `cNum 3 2 1 = 1628640`. -/
theorem cNum_three_two_one : cNum 3 2 1 = 1628640 := by
  decide +kernel

/-- The model value `cNum 2 2 2 = 6971040`. -/
theorem cNum_two_two_two : cNum 2 2 2 = 6971040 := by
  decide +kernel

/-- The coefficient of `t³` in `p` is `22`. -/
theorem coeff_three_isotropicSeries : PowerSeries.coeff 3 isotropicSeries = 22 := by
  rw [coeff_isotropicSeries_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_expo_htFreeEnergy_eq_cNum_sorted, Nat.reduceSub, Nat.reduceAdd, max_def, min_def,
    Nat.reduceLeDiff, ↓reduceIte, cNum_three_zero_zero, cNum_two_one_zero, cNum_one_one_one]
  norm_num [Nat.factorial]

/-- The coefficient of `t⁴` in `p` is `375 / 2`. -/
theorem coeff_four_isotropicSeries : PowerSeries.coeff 4 isotropicSeries = 375 / 2 := by
  rw [coeff_isotropicSeries_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_expo_htFreeEnergy_eq_cNum_sorted, Nat.reduceSub, Nat.reduceAdd, max_def, min_def,
    Nat.reduceLeDiff, ↓reduceIte, cNum_four_zero_zero, cNum_three_one_zero, cNum_two_two_zero,
    cNum_two_one_one]
  norm_num [Nat.factorial]

/-- The coefficient of `t⁵` in `p` is `1980`. -/
theorem coeff_five_isotropicSeries : PowerSeries.coeff 5 isotropicSeries = 1980 := by
  rw [coeff_isotropicSeries_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_expo_htFreeEnergy_eq_cNum_sorted, Nat.reduceSub, Nat.reduceAdd, max_def, min_def,
    Nat.reduceLeDiff, ↓reduceIte, cNum_five_zero_zero, cNum_four_one_zero, cNum_three_two_zero,
    cNum_three_one_one, cNum_two_two_one]
  norm_num [Nat.factorial]

/-- The coefficient of `t⁶` in `p` is `24044`. -/
theorem coeff_six_isotropicSeries : PowerSeries.coeff 6 isotropicSeries = 24044 := by
  rw [coeff_isotropicSeries_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_expo_htFreeEnergy_eq_cNum_sorted, Nat.reduceSub, Nat.reduceAdd, max_def, min_def,
    Nat.reduceLeDiff, ↓reduceIte, cNum_six_zero_zero, cNum_five_one_zero, cNum_four_two_zero,
    cNum_three_three_zero, cNum_four_one_one, cNum_three_two_one, cNum_two_two_two]
  norm_num [Nat.factorial]

/-- **C6** (§0, exposed Euler exponents): `exp p = ∏_N (1 - t^N)^{-e_N}` with
`(e₁, …, e₆) = (0, 3, 22, 186, 1980, 24032)`. -/
theorem eulerExponent_isotropicSeries_exposed :
    eulerExponent isotropicSeries 1 = 0 ∧ eulerExponent isotropicSeries 2 = 3 ∧
    eulerExponent isotropicSeries 3 = 22 ∧ eulerExponent isotropicSeries 4 = 186 ∧
    eulerExponent isotropicSeries 5 = 1980 ∧ eulerExponent isotropicSeries 6 = 24032 := by
  have hd1 : Nat.divisors 1 = {1} := by decide
  have hd2 : Nat.divisors 2 = {1, 2} := by decide
  have hd3 : Nat.divisors 3 = {1, 3} := by decide
  have hd4 : Nat.divisors 4 = {1, 2, 4} := by decide
  have hd5 : Nat.divisors 5 = {1, 5} := by decide
  have hd6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have hμ2 : ArithmeticFunction.moebius 2 = -1 := by decide +kernel
  have hμ3 : ArithmeticFunction.moebius 3 = -1 := by decide +kernel
  have hμ4 : ArithmeticFunction.moebius 4 = 0 := by decide +kernel
  have hμ5 : ArithmeticFunction.moebius 5 = -1 := by decide +kernel
  have hμ6 : ArithmeticFunction.moebius 6 = 1 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [eulerExponent, hd1, hd2, hd3, hd4, hd5, hd6, hμ2, hμ3, hμ4, hμ5, hμ6,
      coeff_one_isotropicSeries, coeff_two_isotropicSeries, coeff_three_isotropicSeries,
      coeff_four_isotropicSeries, coeff_five_isotropicSeries, coeff_six_isotropicSeries] <;>
    norm_num

end Ising3D
