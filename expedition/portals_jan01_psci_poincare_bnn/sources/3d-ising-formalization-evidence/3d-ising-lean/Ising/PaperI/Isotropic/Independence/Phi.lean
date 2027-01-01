import Ising.Shared.Theta.Growth.TransportCoefficients

/-!
# The binomial coefficients of the chain rule for `φ(y) = y/(1+y)`

Last paragraph of the proof of the weighted-growth theorem of the combined manuscript
(`ising_obstructions_combined.tex`, the three displayed identities after "From
`f(y) = 𝔍(φ(y))`, one computes"), in `Ω = F₂⸨y⸩` with `y = HahnSeries.single 1 1`:

* `combQI_phi_increment` is the Taylor increment `φ(y+v) - φ(y) ∈ Ω⟦v⟧`;
  `combQI_phi_increment_closed` is `φ(y+v) - φ(y) = v/((1+y)(1+y+v))` (denominator cleared);
* `combQI_phi_increment_pow_coeff`: `[v^j](φ(y+v) - φ(y))^i = binom(j-1, i-1) (1+y)^{-i-j}` for
  `j ≥ i ≥ 1` (`combQI_phi_increment_coeff` is the same identity for the coefficients
  `Φ(y)^k [t^j] τ_φ^k` of the library's chain rule `artTower_jet_comp`);
* `combQI_jet_comp_phi_binomial`: `a_j(f ∘ φ) = Σ_{i=1}^j binom(j-1,i-1) (1+y)^{-i-j} Φ(a_i(f))`,
  and its image under the substitution automorphism `Φ` (`combQI_PhiL_jet_comp_phi_binomial`,
  `combQI_jet_J_phi_binomial`): `a_j(f)(φ(z)) = Σ_{i=1}^j binom(j-1,i-1) (1+z)^{i+j} a_i(𝔍)(z)`
  for `f = 𝔍 ∘ φ`.

In characteristic zero the second identity carries the sign `(-1)^{j-i}`
(`φ(y+v) - φ(y) = v/((1+y)(1+y+v))` holds with the same right-hand side, and
`(1 + v/(1+y))^{-i}` has alternating binomial coefficients); over `F₂` the sign disappears, which
is how the manuscript writes it. The library previously only knew that the coefficient is the
image of *some* natural number (`artTowerC5_PhiL_coeff`).
-/

open PowerSeries

set_option autoImplicit false

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝐲" => HahnSeries.single (1 : ℤ) (1 : ZMod 2)

/-- The coefficients of the powers of the geometric series `W = Σ_m (1+y)^{-m} t^m`:
`[t^m] W^{d+1} = binom(d+m, d) (1+y)^{-m}`. -/
theorem combQI_coeff_W_pow (d m : ℕ) :
    coeff m (PowerSeries.mk (fun i ↦ ((1 + 𝐲 : Ω)⁻¹) ^ i) ^ (d + 1)) =
      (Nat.choose (d + m) d : Ω) * ((1 + 𝐲 : Ω)⁻¹) ^ m := by
  have h : PowerSeries.mk (fun i ↦ ((1 + 𝐲 : Ω)⁻¹) ^ i) =
      rescale ((1 + 𝐲 : Ω)⁻¹) (PowerSeries.mk 1) := by
    refine PowerSeries.ext fun i ↦ ?_
    rw [coeff_rescale, coeff_mk, coeff_mk, Pi.one_apply, mul_one]
  rw [h, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk, mul_comm]

/-- **The coefficients of the chain rule for `φ`, with their binomial value.** For
`1 ≤ k ≤ j`, `Φ(y)^k [t^j] τ_φ^k = binom(j-1, k-1) (1+y)^{-j-k}`, where `τ_φ = ν(φ) - 1` is the
increment of the normalised Taylor series of `φ(y) = y/(1+y)` and `Φ(y) = φ`; that is,
`[v^j](φ(y+v) - φ(y))^k = binom(j-1, k-1) (1+y)^{-k-j}`. Over `F₂` the sign `(-1)^{j-k}` of
characteristic zero disappears. -/
theorem combQI_phi_increment_coeff (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) :
    artTower_PhiL 𝐲 ^ k * coeff j ((modTwoNormTaylor artTower_Phi - 1) ^ k) =
      (Nat.choose (j - 1) (k - 1) : Ω) * ((1 + 𝐲 : Ω)⁻¹) ^ (j + k) := by
  have hτk : (modTwoNormTaylor artTower_Phi - 1) ^ k =
      C (((𝐲 : Ω)⁻¹ - (1 + 𝐲 : Ω)⁻¹) ^ k) * (X ^ k *
          PowerSeries.mk (fun m ↦ ((1 + 𝐲 : Ω)⁻¹) ^ m) ^ k) := by
    rw [artTowerC5_tau, mul_pow, mul_pow, map_pow, mul_assoc]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  rw [hτk, coeff_C_mul, coeff_X_pow_mul']
  simp only [hkj, ↓reduceIte]
  have e : (𝐲 * (1 + 𝐲 : Ω)⁻¹) ^ (d + 1) * ((𝐲 : Ω)⁻¹ - (1 + 𝐲 : Ω)⁻¹) ^ (d + 1) =
      ((1 + 𝐲 : Ω)⁻¹) ^ (2 * (d + 1)) := by
    rw [← mul_pow, artTowerC5_key, ← pow_mul]
  rw [combQI_coeff_W_pow, artTowerC5_PhiL_single, ← mul_assoc, e,
    show d + (j - (d + 1)) = j - 1 by omega, Nat.add_sub_cancel, mul_left_comm, ← pow_add,
    show 2 * (d + 1) + (j - (d + 1)) = j + (d + 1) by omega]

/-- The remaining coefficients of the chain rule for `φ`: for `k = 0` the coefficient
`Φ(y)^0 [t^j] τ_φ^0` is `1` if `j = 0` and `0` otherwise. -/
theorem combQI_phi_increment_coeff_zero (j : ℕ) :
    artTower_PhiL 𝐲 ^ 0 * coeff j ((modTwoNormTaylor artTower_Phi - 1) ^ 0) =
      if j = 0 then 1 else 0 := by
  rw [pow_zero, pow_zero, one_mul, coeff_one]

/-- The remaining coefficients of the chain rule for `φ`: `Φ(y)^k [t^j] τ_φ^k = 0` for `j < k`
(the increment `τ_φ` has no constant term). -/
theorem combQI_phi_increment_coeff_of_lt (j k : ℕ) (hjk : j < k) :
    artTower_PhiL 𝐲 ^ k * coeff j ((modTwoNormTaylor artTower_Phi - 1) ^ k) = 0 := by
  have hτk : (modTwoNormTaylor artTower_Phi - 1) ^ k =
      C (((𝐲 : Ω)⁻¹ - (1 + 𝐲 : Ω)⁻¹) ^ k) * (X ^ k *
          PowerSeries.mk (fun m ↦ ((1 + 𝐲 : Ω)⁻¹) ^ m) ^ k) := by
    rw [artTowerC5_tau, mul_pow, mul_pow, map_pow, mul_assoc]
  have hkj : ¬ k ≤ j := by omega
  rw [hτk, coeff_C_mul, coeff_X_pow_mul']
  simp only [hkj, ↓reduceIte, mul_zero]

/-! ## The Taylor increment of `φ` itself -/

/-- The Taylor increment `φ(y+v) - φ(y) ∈ F₂⸨y⸩⟦v⟧` of `φ(y) = y/(1+y)` (the Hasse–Taylor shift
`hasseObsTaylor φ = Σ_j D^{[j]}φ · v^j` minus its constant term, with coefficients read in
`F₂⸨y⸩`). -/
noncomputable def combQI_phi_increment : PowerSeries Ω :=
  PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod 2))
    (hasseObsTaylor artTower_Phi - C artTower_Phi)

/-- `φ(y+v) - φ(y) = Φ(y) τ_φ`, with `τ_φ = ν(φ) - 1` the increment of the normalised Taylor
series and `Φ(y) = φ(y) = y/(1+y)`. -/
theorem combQI_phi_increment_eq :
    combQI_phi_increment = C (artTower_PhiL 𝐲) * (modTwoNormTaylor artTower_Phi - 1) := by
  rw [combQI_phi_increment, modTwoJets_taylor_sub artTower_Phi artTower_Phi_ne_zero,
    artTowerC5_PhiL_single, artTowerC5_coe_Phi]

/-- **`φ(y+v) - φ(y) = v/((1+y)(1+y+v))`**, with the denominator cleared:
`(φ(y+v) - φ(y)) · (1+y)(1+y+v) = v` in `F₂⸨y⸩⟦v⟧`. -/
theorem combQI_phi_increment_closed :
    combQI_phi_increment * (C (1 + 𝐲 : Ω) * (C (1 + 𝐲 : Ω) + X)) = X := by
  have h1 : C (1 + 𝐲 : Ω) * C ((1 + 𝐲 : Ω)⁻¹) = (1 : PowerSeries Ω) := by
    rw [← map_mul, mul_inv_cancel₀ modTwoJets_one_add_ne_zero, map_one]
  have hkey : C (artTower_PhiL 𝐲) * C ((𝐲 : Ω)⁻¹ - (1 + 𝐲 : Ω)⁻¹) =
      (C ((1 + 𝐲 : Ω)⁻¹) ^ 2 : PowerSeries Ω) := by
    rw [← map_mul, artTowerC5_PhiL_single, artTowerC5_key, map_pow]
  have hW := artTowerC5_W_mul
  rw [combQI_phi_increment_eq, artTowerC5_tau]
  linear_combination
    (X * PowerSeries.mk (fun m ↦ ((1 + 𝐲 : Ω)⁻¹) ^ m) * C (1 + 𝐲 : Ω) *
      (C (1 + 𝐲 : Ω) + X)) * hkey +
    (X * PowerSeries.mk (fun m ↦ ((1 + 𝐲 : Ω)⁻¹) ^ m) *
      (1 + C (1 + 𝐲 : Ω) * C ((1 + 𝐲 : Ω)⁻¹) + C ((1 + 𝐲 : Ω)⁻¹) * X)) * h1 +
    X * hW

/-- **`[v^j](φ(y+v) - φ(y))^i = binom(j-1, i-1) (1+y)^{-i-j}` for `j ≥ i ≥ 1`** (the second
displayed identity of the transport step of the manuscript). Over `F₂` the sign `(-1)^{j-i}`
of characteristic zero disappears. -/
theorem combQI_phi_increment_pow_coeff (j i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    coeff j (combQI_phi_increment ^ i) =
      (Nat.choose (j - 1) (i - 1) : Ω) * ((1 + 𝐲 : Ω)⁻¹) ^ (i + j) := by
  rw [combQI_phi_increment_eq, mul_pow, ← map_pow, coeff_C_mul,
    combQI_phi_increment_coeff j i hi hij, add_comm i j]

/-! ## The chain rule for `f ∘ φ` with binomial coefficients -/

/-- **Chain rule for `f ∘ φ` with its binomial coefficients**: for every `f ∈ F₂⟦y⟧` and
`j ≥ 1`, `a_j(f ∘ φ) = Σ_{i=1}^j binom(j-1, i-1) (1+y)^{-i-j} Φ(a_i(f))`, where
`φ(y) = y/(1+y)`, `a_j = D^{[j]}(·)/(·)` and `Φ(g) = g ∘ φ` (`artTower_jet_comp` with the
coefficients of `combQI_phi_increment_coeff`). No hypothesis on `f` is needed (for `f = 0` both
sides vanish); for `j = 0` the left-hand side is `1` (if `f ≠ 0`) and the sum is empty. -/
theorem combQI_jet_comp_phi_binomial (f : (ZMod 2)⟦X⟧) (j : ℕ) (hj : 1 ≤ j) :
    modTwoJet (modTwoComp f artTower_Phi) j = ∑ i ∈ Finset.Icc 1 j,
      (Nat.choose (j - 1) (i - 1) : Ω) * ((1 + 𝐲 : Ω)⁻¹) ^ (i + j) *
        artTower_PhiL (modTwoJet f i) := by
  have hj0 : ¬ j = 0 := by omega
  rw [artTower_jet_comp, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    combQI_phi_increment_coeff_zero]
  simp only [hj0, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr (by ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [combQI_phi_increment_coeff j i hi.1 hi.2, add_comm i j]

/-- **The chain rule for `f ∘ φ` evaluated at `φ`**: for `j ≥ 1`,
`Φ(a_j(f ∘ φ)) = Σ_{i=1}^j binom(j-1, i-1) (1+y)^{i+j} a_i(f)`
(`Φ((1+y)⁻¹) = 1 + y` and `Φ` is an involution). -/
theorem combQI_PhiL_jet_comp_phi_binomial (f : (ZMod 2)⟦X⟧) (j : ℕ) (hj : 1 ≤ j) :
    artTower_PhiL (modTwoJet (modTwoComp f artTower_Phi) j) = ∑ i ∈ Finset.Icc 1 j,
      (Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) * modTwoJet f i := by
  rw [combQI_jet_comp_phi_binomial f j hj, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_natCast, map_pow, artTowerC5_PhiL_inv_one_add, artTower_PhiL_invol]

/-- **`a_j(f)(φ(z)) = Σ_{i=1}^j binom(j-1, i-1) (1+z)^{i+j} a_i(𝔍)(z)`** for
`f(y) = 𝔍(φ(y))`, `φ(z) = z/(1+z)` and `j ≥ 1` (the third displayed identity of the transport
step of the manuscript; the Laurent variable plays the role of `z`). -/
theorem combQI_jet_J_phi_binomial (j : ℕ) (hj : 1 ≤ j) :
    artTower_PhiL (modTwoJet (modTwoComp modTwoJz artTower_Phi) j) = ∑ i ∈ Finset.Icc 1 j,
      (Nat.choose (j - 1) (i - 1) : Ω) * (1 + 𝐲 : Ω) ^ (i + j) * modTwoJet modTwoJz i :=
  combQI_PhiL_jet_comp_phi_binomial modTwoJz j hj

end Ising3D
