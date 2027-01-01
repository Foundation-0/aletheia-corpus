import Ising.Shared.Theta.Series.ThetaResidue

/-!
# Stages A4-A5: the theta product formula and the sibling identities

Stages A4 and A5 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`), over `F₂`,
with `d = 2ⁿ` and `θ_{n,r} = Σ_{m > 0, m ≡ ± r (mod 4d)} q^{(m²-1)/8}`.

* `thetaTower_product` (A4): `θ_{n,2d-r} = q^{((2d-r)²-1)/8} E^{4d²} K_r^d` for odd `0 < r < 2d`.
  With `a = 2d - r`, the `m ≡ ± a (mod 4d)` are the `|a + 4dk|`, `k ∈ ℤ`, and
  `(m² - 1)/8 = (a² - 1)/8 + 2d²k² + dak`: this is `thetaTower_jtp` with `(b, c) = (2d², da)`
  (`thetaTowerSibling_theta_jtp`); the residues `b ± c` modulo `2b` are `± rd` modulo `4d²`
  (`thetaTowerSibling_residue`), and Frobenius turns the two products into `E^{4d²}` and `K_r^d`.
* `thetaTower_sum`: the thetas of one level partition `Θ`; `thetaTower_order`: their orders of
  vanishing (from the product formula).
* `thetaTower_sibling_add`: `θ_{n+1,r} + θ_{n+1,2d'-r} = θ_{n,r}` (`d' = 2d`), the splitting of
  the class `± r` modulo `2d'` into the classes `± r` and `± (2d' - r)` modulo `4d'`
  (`thetaTowerSibling_split`).
* `thetaTower_sibling_mul`: `θ_{n+1,r} θ_{n+1,2d'-r} = q^{d'²/4} Θ^{2d'²} θ_{n,d'-r}²` for odd
  `r`, from the product formula at the levels `n + 1` and `n`
  (`thetaTowerSibling_product_int`), `K_{n+1,ρ} K_{n+1,2d'-ρ} = K_{n,ρ}`
  (`thetaTowerSibling_K_mul`), `Θ = E³` (`modTwo_jacobi`) and the reduction of `r` to an odd
  representative `0 < ρ < 2d'` (`thetaTowerSibling_rep`).
-/

open PowerSeries

namespace Ising3D

/-- **Theta series as a triple product**: for `d > 0` and odd `0 < a < 2d`,
`θ_{4d, a} = q^{(a²-1)/8} Σ_k q^{2d²k² + dak}` is `q^{(a²-1)/8}` times the triple product with
`(b, c) = (2d², da)` (`m = |a + 4dk|` runs over the `m > 0` with `m ≡ ± a (mod 4d)`). -/
theorem thetaTowerSibling_theta_jtp (d a : ℕ) (hd : 0 < d) (ha : Odd a) (had : a < 2 * d) :
    thetaTowerTheta (4 * d) a = X ^ ((a ^ 2 - 1) / 8) *
      (thetaTowerProd (fun m ↦ if m % (2 * (d * (2 * d))) = 0 then 1 else 0) *
        thetaTowerProd (fun m ↦
          (if m % (2 * (d * (2 * d))) = d * (2 * d) + d * a then 1 else 0) +
          (if m % (2 * (d * (2 * d))) = d * (2 * d) - d * a then 1 else 0))) := by
  rw [← thetaTowerLattice_jtp d (2 * d) a hd ha.pos had]
  ext e
  obtain ⟨j, hj⟩ := thetaTowerLattice_odd_sq ha
  have hja : (a ^ 2 - 1) / 8 = j := by omega
  have hcast : ((4 * d : ℕ) : ℤ) = 2 * ((2 * d : ℕ) : ℤ) := by
    push_cast
    ring
  rw [thetaTowerLattice_theta_coeff, coeff_X_pow_mul', coeff_mk, hja, hcast]
  by_cases hje : j ≤ e
  · simp only [hje, ↓reduceIte]
    refine thetaTowerLattice_ite_congr _ _ ?_
    constructor
    · rintro ⟨m, hm, hdiv⟩
      refine ⟨m, ?_, hdiv⟩
      have h1 : m ^ 2 = 8 * (e - j) + a ^ 2 := by omega
      rw [h1]
      ring
    · rintro ⟨m, hm, hdiv⟩
      refine ⟨m, ?_, hdiv⟩
      have h1 : d * m ^ 2 = d * (8 * (e - j) + a ^ 2) := by
        rw [hm]
        ring
      have h2 := Nat.eq_of_mul_eq_mul_left hd h1
      omega
  · have hno : ¬ ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
        (2 * ((2 * d : ℕ) : ℤ) ∣ (m : ℤ) - (a : ℤ) ∨
          2 * ((2 * d : ℕ) : ℤ) ∣ (m : ℤ) + (a : ℤ)) := by
      rintro ⟨m, hm, hdiv⟩
      have hma : m < a := by
        by_contra hma
        have := Nat.pow_le_pow_left (Nat.le_of_not_lt hma) 2
        omega
      rcases hdiv with h | h
      · have h1 : 2 * ((2 * d : ℕ) : ℤ) ∣ (a : ℤ) - (m : ℤ) := (dvd_sub_comm).mp h
        have h2 := Int.le_of_dvd (by omega) h1
        push_cast at h2
        omega
      · have h2 := Int.le_of_dvd (by omega) h
        push_cast at h2
        omega
    simp only [hje, hno, ↓reduceIte]

/-- The residue classes of the triple product with `(b, c) = (2d², d(2d - r))`: an `m` is
`≡ ± d(2d - r) + 2d² (mod 4d²)` iff `d ∣ m` and `m/d ≡ ± r (mod 4d)`. -/
theorem thetaTowerSibling_residue (d r m : ℕ) (hd : 0 < d) (hr : 0 < r) (hrd : r < 2 * d) :
    ((if m % (2 * (d * (2 * d))) = d * (2 * d) + d * (2 * d - r) then 1 else 0) +
      (if m % (2 * (d * (2 * d))) = d * (2 * d) - d * (2 * d - r) then 1 else 0) : ℕ) =
    if m % d = 0 then
      (if (m / d) % (4 * d) = r ∨ (m / d) % (4 * d) = 4 * d - r then 1 else 0) else 0 := by
  have hB : 2 * (d * (2 * d)) = d * (4 * d) := by ring
  have h1 : d * (2 * d) + d * (2 * d - r) = d * (4 * d - r) := by
    rw [← mul_add]
    congr 1
    omega
  have h2 : d * (2 * d) - d * (2 * d - r) = d * r := by
    rw [← Nat.mul_sub]
    congr 1
    omega
  rw [hB, h1, h2]
  by_cases hdm : m % d = 0
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hdm
    have e1 : d * (j % (4 * d)) = d * (4 * d - r) ↔ j % (4 * d) = 4 * d - r :=
      Nat.mul_right_inj hd.ne'
    have e2 : d * (j % (4 * d)) = d * r ↔ j % (4 * d) = r := Nat.mul_right_inj hd.ne'
    rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left j hd]
    simp only [Nat.mul_mod_right, ↓reduceIte, e1, e2]
    split_ifs <;> omega
  · have e1 : m % (d * (4 * d)) ≠ d * (4 * d - r) := by
      intro h
      apply hdm
      rw [← Nat.mod_mul_right_mod m d (4 * d), h, Nat.mul_mod_right]
    have e2 : m % (d * (4 * d)) ≠ d * r := by
      intro h
      apply hdm
      rw [← Nat.mod_mul_right_mod m d (4 * d), h, Nat.mul_mod_right]
    simp only [hdm, e1, e2, ↓reduceIte]

/-- For a representative `0 < r < M`, the residue conditions of `K_r` in `ZMod M` are
`m % M = r` or `m % M = M - r`. -/
theorem thetaTowerSibling_zmod_nat_iff (M m r : ℕ) (hr : 0 < r) (hrM : r < M) :
    ((m : ZMod M) = ((r : ℕ) : ℤ) ∨ (m : ZMod M) = -((r : ℕ) : ℤ)) ↔
      (m % M = r ∨ m % M = M - r) := by
  rw [thetaTowerLattice_zmod_iff, thetaTowerLattice_dvd_sub_iff _ _ _ hrM,
    thetaTowerLattice_dvd_add_iff _ _ _ hr hrM]

/-- (Q3) **Theta product formula** (from `thetaTower_jtp`):
`θ_{n, 2d-r} = q^{((2d-r)²-1)/8} E^{4d²} K_r^d`, `d = 2ⁿ`, `r` odd, `0 < r < 2d`. -/
theorem thetaTower_product (n r : ℕ) (hr : Odd r) (hr' : r < 2 ^ (n + 1)) :
    thetaTowerLevelTheta n (2 ^ (n + 1) - r : ℕ) =
      X ^ (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) * modTwoEta ^ (4 * 4 ^ n) *
        thetaTowerK n r ^ (2 ^ n) := by
  have hd : 0 < 2 ^ n := by positivity
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hr2 : r < 2 * 2 ^ n := by omega
  have hr0 : 0 < r := hr.pos
  have ha : Odd (2 * 2 ^ n - r) := by
    obtain ⟨s, rfl⟩ := hr
    exact ⟨2 ^ n - s - 1, by omega⟩
  rw [thetaTowerLevelTheta, thetaTowerK, h1, h2,
    thetaTowerSibling_theta_jtp (2 ^ n) (2 * 2 ^ n - r) hd ha (by omega), mul_assoc]
  congr 1
  congr 1
  · have e0 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
      rw [pow_mul]
      norm_num
    have e1 : 4 * 4 ^ n = 2 ^ (2 * n + 2) := by
      rw [e0]
      ring
    have e2 : 2 * (2 ^ n * (2 * 2 ^ n)) = 2 ^ (2 * n + 2) := by ring
    rw [e1, modTwoJacobi_eta_pow, e2]
  · rw [thetaTowerLattice_frobenius_pow]
    congr 1
    funext m
    rw [thetaTowerSibling_residue (2 ^ n) r m hd hr.pos hr2]
    by_cases hm : m % 2 ^ n = 0
    · simp only [hm, ↓reduceIte]
      exact thetaTowerLattice_ite_congr _ _
        (thetaTowerSibling_zmod_nat_iff _ _ _ hr.pos (by omega)).symm
    · simp only [hm, ↓reduceIte]

/-- The thetas of one level partition `Θ`: `Σ_r θ_{n,r} = Θ`. -/
theorem thetaTower_sum (n : ℕ) :
    ∑ r ∈ thetaTowerOdd n, thetaTowerLevelTheta n r = thetaTowerJacobi := by
  classical
  ext e
  rw [map_sum, modTwoJacobi_theta_coeff]
  have hH : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hH2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hterm : ∀ r ∈ thetaTowerOdd n, coeff e (thetaTowerLevelTheta n (r : ℤ)) =
      if ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
        (m % 2 ^ (n + 2) = r ∨ m % 2 ^ (n + 2) = 2 ^ (n + 2) - r) then 1 else 0 := by
    intro r hr
    rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range] at hr
    have hr0 : 0 < r := hr.2.pos
    have hrM : r < 2 ^ (n + 2) := by omega
    rw [thetaTowerLevelTheta, thetaTowerLattice_theta_coeff]
    refine thetaTowerLattice_ite_congr _ _ ?_
    simp only [thetaTowerLattice_dvd_sub_iff _ _ _ hrM,
      thetaTowerLattice_dvd_add_iff _ _ _ hr0 hrM]
  rw [Finset.sum_congr rfl hterm]
  by_cases hP : ∃ m : ℕ, m ^ 2 = 8 * e + 1
  · obtain ⟨m, hm⟩ := hP
    have hP' : ∃ m : ℕ, m ^ 2 = 8 * e + 1 := ⟨m, hm⟩
    have hmo := Nat.odd_iff.mp (thetaTowerLattice_odd_of_sq hm)
    have huniq : ∀ m' : ℕ, m' ^ 2 = 8 * e + 1 → m' = m := fun m' hm' ↦
      Nat.pow_left_injective two_ne_zero (hm'.trans hm.symm)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = m % 2 ^ (n + 2) := ⟨_, rfl⟩
    have hρlt : ρ < 2 ^ (n + 2) := hρ ▸ Nat.mod_lt _ (by positivity)
    have hρodd : ρ % 2 = 1 := by
      rw [hρ, Nat.mod_mod_of_dvd _ (⟨2 ^ (n + 1), hH⟩ : 2 ∣ 2 ^ (n + 2))]
      exact hmo
    have hterm2 : ∀ r ∈ thetaTowerOdd n,
        (if ∃ m' : ℕ, m' ^ 2 = 8 * e + 1 ∧
          (m' % 2 ^ (n + 2) = r ∨ m' % 2 ^ (n + 2) = 2 ^ (n + 2) - r) then (1 : ZMod 2) else 0) =
        if r = (if ρ < 2 ^ (n + 1) then ρ else 2 ^ (n + 2) - ρ) then 1 else 0 := by
      intro r hr
      rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at hr
      refine thetaTowerLattice_ite_congr _ _ ?_
      constructor
      · rintro ⟨m', hm', h⟩
        rw [huniq m' hm', ← hρ] at h
        split_ifs <;> omega
      · intro h
        refine ⟨m, hm, ?_⟩
        rw [← hρ]
        split_ifs at h <;> omega
    have hmem : (if ρ < 2 ^ (n + 1) then ρ else 2 ^ (n + 2) - ρ) ∈ thetaTowerOdd n := by
      rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
    simp only [hmem, hP', ↓reduceIte]
  · have h0 : ∀ r ∈ thetaTowerOdd n,
        (if ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
          (m % 2 ^ (n + 2) = r ∨ m % 2 ^ (n + 2) = 2 ^ (n + 2) - r) then (1 : ZMod 2) else 0) =
        0 := by
      intro r _
      have hno : ¬ ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
          (m % 2 ^ (n + 2) = r ∨ m % 2 ^ (n + 2) = 2 ^ (n + 2) - r) :=
        fun ⟨m, hm, _⟩ ↦ hP ⟨m, hm⟩
      simp only [hno, ↓reduceIte]
    rw [Finset.sum_eq_zero h0]
    simp only [hP, ↓reduceIte]

/-- Order of vanishing: `θ_{n,r} = q^{(r²-1)/8} · (unit)` for odd `0 < r < 2d`. -/
theorem thetaTower_order (n r : ℕ) (hr : Odd r) (hr' : r < 2 ^ (n + 1)) :
    ∃ w : (ZMod 2)⟦X⟧, constantCoeff w = 1 ∧
      thetaTowerLevelTheta n r = X ^ ((r ^ 2 - 1) / 8) * w := by
  have hr0 : 0 < r := hr.pos
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hr2 : Odd (2 ^ (n + 1) - r) := by
    obtain ⟨s, rfl⟩ := hr
    exact ⟨2 ^ n - s - 1, by omega⟩
  have h := thetaTower_product n (2 ^ (n + 1) - r) hr2 (by omega)
  rw [Nat.sub_sub_self hr'.le] at h
  refine ⟨modTwoEta ^ (4 * 4 ^ n) * thetaTowerK n (2 ^ (n + 1) - r : ℕ) ^ 2 ^ n, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, modTwoEta, thetaTowerK, thetaTowerProd_constantCoeff,
      thetaTowerProd_constantCoeff, one_pow, one_pow, one_mul]
  · rw [h, mul_assoc]

/-- **Sibling sum**: `θ_{n+1, r} + θ_{n+1, 2d'-r} = θ_{n, r}` (`d' = 2^{n+1}`). -/
theorem thetaTower_sibling_add (n : ℕ) (r : ℤ) :
    thetaTowerLevelTheta (n + 1) r + thetaTowerLevelTheta (n + 1) (2 ^ (n + 2) - r) =
      thetaTowerLevelTheta n r := by
  ext e
  have h4 : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ n := by ring
  have h8 : (2 : ℤ) ^ (n + 1 + 2) = 2 * (4 * 2 ^ n) := by ring
  have hN : (2 : ℤ) ^ n ≠ 0 := by positivity
  rw [map_add, thetaTowerSibling_theta_coeff, thetaTowerSibling_theta_coeff,
    thetaTowerSibling_theta_coeff, h8, h4]
  refine thetaTowerSibling_ite_add ?_ ?_
  · constructor
    · rintro ⟨m, hm, h⟩
      have hmo : Odd (m : ℤ) := (Int.odd_natCast m).mpr (thetaTowerLattice_odd_of_sq hm)
      rcases (thetaTowerSibling_split (2 ^ n) m r hN (Or.inl hmo)).1.mp h with h' | h'
      · exact Or.inl ⟨m, hm, h'⟩
      · exact Or.inr ⟨m, hm, h'⟩
    · rintro (⟨m, hm, h⟩ | ⟨m, hm, h⟩)
      · have hmo : Odd (m : ℤ) := (Int.odd_natCast m).mpr (thetaTowerLattice_odd_of_sq hm)
        exact ⟨m, hm, (thetaTowerSibling_split (2 ^ n) m r hN (Or.inl hmo)).1.mpr (Or.inl h)⟩
      · have hmo : Odd (m : ℤ) := (Int.odd_natCast m).mpr (thetaTowerLattice_odd_of_sq hm)
        exact ⟨m, hm, (thetaTowerSibling_split (2 ^ n) m r hN (Or.inl hmo)).1.mpr (Or.inr h)⟩
  · rintro ⟨⟨m, hm, h⟩, ⟨m', hm', h'⟩⟩
    have hmm : m' = m := Nat.pow_left_injective two_ne_zero (hm'.trans hm.symm)
    rw [hmm] at h'
    have hmo : Odd (m : ℤ) := (Int.odd_natCast m).mpr (thetaTowerLattice_odd_of_sq hm)
    exact (thetaTowerSibling_split (2 ^ n) m r hN (Or.inl hmo)).2 ⟨h, h'⟩

/-- Sibling products: `K_{n+1,ρ} K_{n+1,2d'-ρ} = K_{n,ρ}` for odd `ρ` (`d' = 2^{n+1}`): the
classes `± ρ` and `± (2d' - ρ)` modulo `4d'` are disjoint with union `± ρ` modulo `2d'`. -/
theorem thetaTowerSibling_K_mul (n : ℕ) (ρ : ℤ) (hρ : Odd ρ) :
    thetaTowerK (n + 1) ρ * thetaTowerK (n + 1) (2 ^ (n + 2) - ρ) = thetaTowerK n ρ := by
  have h4 : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ n := by ring
  have h8 : (2 : ℤ) ^ (n + 1 + 2) = 2 * (4 * 2 ^ n) := by ring
  have hN : (2 : ℤ) ^ n ≠ 0 := by positivity
  rw [thetaTowerSibling_K_eq, thetaTowerSibling_K_eq, thetaTowerSibling_K_eq,
    thetaTowerProd_mul, h8, h4]
  congr 1
  funext m
  have h := thetaTowerSibling_split (2 ^ n) m ρ hN (Or.inr hρ)
  exact thetaTowerSibling_ite_add h.1 h.2

/-- The square of an odd integer is `8j + 1` for a natural number `j`. -/
theorem thetaTowerSibling_odd_sq (a : ℤ) (ha : Odd a) : ∃ j : ℕ, a ^ 2 = 8 * j + 1 := by
  obtain ⟨j, hj⟩ := thetaTowerLattice_odd_sq (Int.natAbs_odd.mpr ha)
  refine ⟨j, ?_⟩
  rw [← Int.natAbs_sq]
  exact_mod_cast hj

/-- The theta product formula for a representative `0 < t < 2d` given as `t² = 8j + 1`:
`θ_{n,t} = q^j E^{4d²} K_{2d-t}^d`. -/
theorem thetaTowerSibling_product_nat (n t j : ℕ) (hj : t ^ 2 = 8 * j + 1)
    (ht : t < 2 ^ (n + 1)) :
    thetaTowerLevelTheta n (t : ℤ) =
      X ^ j * modTwoEta ^ (4 * 4 ^ n) * thetaTowerK n (2 ^ (n + 1) - t : ℤ) ^ 2 ^ n := by
  have hto : Odd t := thetaTowerLattice_odd_of_sq hj
  have ht0 : 0 < t := hto.pos
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hr : Odd (2 ^ (n + 1) - t) := by
    obtain ⟨s, rfl⟩ := hto
    exact ⟨2 ^ n - s - 1, by omega⟩
  have h := thetaTower_product n (2 ^ (n + 1) - t) hr (by omega)
  have hjt : (t ^ 2 - 1) / 8 = j := by omega
  have hc : ((2 ^ (n + 1) - t : ℕ) : ℤ) = (2 : ℤ) ^ (n + 1) - t := by
    rw [Nat.cast_sub ht.le]
    push_cast
    rfl
  rw [Nat.sub_sub_self ht.le, hjt, hc] at h
  exact h

/-- The theta product formula for an integer `a` with `|a| < 2d` and `a² = 8j + 1`:
`θ_{n,a} = q^j E^{4d²} K_{2d-a}^d`. -/
theorem thetaTowerSibling_product_int (n : ℕ) (a : ℤ) (j : ℕ) (hj : a ^ 2 = 8 * j + 1)
    (ha : |a| < 2 ^ (n + 1)) :
    thetaTowerLevelTheta n a =
      X ^ j * modTwoEta ^ (4 * 4 ^ n) * thetaTowerK n (2 ^ (n + 1) - a) ^ 2 ^ n := by
  rcases le_total 0 a with h0 | h0
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [abs_of_nonneg h0] at ha
    exact thetaTowerSibling_product_nat n t j (by exact_mod_cast hj) (by exact_mod_cast ha)
  · obtain ⟨t, rfl⟩ := Int.exists_eq_neg_ofNat h0
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg t)] at ha
    rw [neg_sq] at hj
    have h := thetaTowerSibling_product_nat n t j (by exact_mod_cast hj) (by exact_mod_cast ha)
    have e1 : thetaTowerLevelTheta n (-(t : ℤ)) = thetaTowerLevelTheta n (t : ℤ) :=
      thetaTowerSibling_theta_congr n _ _ (Or.inr ⟨0, by ring⟩)
    have e2 : thetaTowerK n (2 ^ (n + 1) - -(t : ℤ)) = thetaTowerK n (2 ^ (n + 1) - (t : ℤ)) :=
      thetaTowerSibling_K_congr n _ _ (Or.inr ⟨1, by ring⟩)
    rw [e1, e2, h]

/-- Every odd integer is `≡ ± ρ (mod 2M)` for an odd natural number `ρ < M` (`M > 0` even). -/
theorem thetaTowerSibling_rep (M r : ℤ) (hM : 0 < M) (hMe : Even M) (hr : Odd r) :
    ∃ ρ : ℕ, Odd ρ ∧ (ρ : ℤ) < M ∧ (2 * M ∣ r - ρ ∨ 2 * M ∣ r + ρ) := by
  have h2M : (0 : ℤ) < 2 * M := by positivity
  have hx0 : 0 ≤ r % (2 * M) := Int.emod_nonneg _ h2M.ne'
  have hx1 : r % (2 * M) < 2 * M := Int.emod_lt_of_pos _ h2M
  have hdiv : 2 * M ∣ r - r % (2 * M) := ⟨r / (2 * M), by
    have := Int.emod_add_mul_ediv r (2 * M)
    linarith⟩
  have hxo : Odd (r % (2 * M)) := by
    have : r % (2 * M) = r - 2 * (M * (r / (2 * M))) := by
      have := Int.emod_add_mul_ediv r (2 * M)
      linarith
    rw [this]
    exact hr.sub_even (even_two_mul _)
  rcases lt_or_ge (r % (2 * M)) M with hlt | hge
  · refine ⟨(r % (2 * M)).toNat, ?_, ?_, Or.inl ?_⟩
    · rw [← Int.odd_natCast, Int.toNat_of_nonneg hx0]
      exact hxo
    · rw [Int.toNat_of_nonneg hx0]
      exact hlt
    · rw [Int.toNat_of_nonneg hx0]
      exact hdiv
  · have hne : r % (2 * M) ≠ M := by
      intro h
      rw [h] at hxo
      exact (Int.not_odd_iff_even.mpr hMe) hxo
    have hgt : M < r % (2 * M) := lt_of_le_of_ne hge (Ne.symm hne)
    have h0 : 0 ≤ 2 * M - r % (2 * M) := by linarith
    refine ⟨(2 * M - r % (2 * M)).toNat, ?_, ?_, Or.inr ?_⟩
    · rw [← Int.odd_natCast, Int.toNat_of_nonneg h0]
      exact (even_two_mul M).sub_odd hxo
    · rw [Int.toNat_of_nonneg h0]
      linarith
    · rw [Int.toNat_of_nonneg h0]
      have : r + (2 * M - r % (2 * M)) = r - r % (2 * M) + 2 * M := by ring
      rw [this]
      exact dvd_add hdiv (dvd_refl _)

/-- The sibling product for an odd representative `0 < ρ < 2d'`, from the theta product
formula at the levels `n + 1` and `n`. -/
theorem thetaTowerSibling_mul_nat (n ρ : ℕ) (hρ : Odd ρ) (hρ' : ρ < 2 ^ (n + 2)) :
    thetaTowerLevelTheta (n + 1) (ρ : ℤ) * thetaTowerLevelTheta (n + 1) (2 ^ (n + 2) - ρ) =
      X ^ (4 ^ n) * thetaTowerJacobi ^ (2 * 4 ^ (n + 1)) *
        thetaTowerLevelTheta n (2 ^ (n + 1) - ρ) ^ 2 := by
  have hρ0 : (0 : ℤ) < ρ := by exact_mod_cast hρ.pos
  have hρ2 : (ρ : ℤ) < 2 ^ (n + 2) := by exact_mod_cast hρ'
  have hρi : Odd (ρ : ℤ) := (Int.odd_natCast ρ).mpr hρ
  have hp1 : (2 : ℤ) ^ (n + 1 + 1) = 2 ^ (n + 2) := rfl
  have hp2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hp0 : (0 : ℤ) < 2 ^ (n + 1) := by positivity
  obtain ⟨j₁, h1⟩ := thetaTowerSibling_odd_sq (ρ : ℤ) hρi
  obtain ⟨j₂, h2⟩ := thetaTowerSibling_odd_sq ((2 : ℤ) ^ (n + 2) - ρ)
    (by rw [hp2]; exact (even_two_mul _).sub_odd hρi)
  obtain ⟨j₃, h3⟩ := thetaTowerSibling_odd_sq ((2 : ℤ) ^ (n + 1) - ρ)
    (by
      have : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [this]
      exact (even_two_mul _).sub_odd hρi)
  have hθ1 := thetaTowerSibling_product_int (n + 1) (ρ : ℤ) j₁ h1
    (by rw [hp1, abs_of_pos hρ0]; exact hρ2)
  have hθ2 := thetaTowerSibling_product_int (n + 1) ((2 : ℤ) ^ (n + 2) - ρ) j₂ h2
    (by rw [hp1, abs_lt]; constructor <;> linarith)
  have hθ3 := thetaTowerSibling_product_int n ((2 : ℤ) ^ (n + 1) - ρ) j₃ h3
    (by rw [abs_lt]; constructor <;> linarith)
  have e2 : (2 : ℤ) ^ (n + 1 + 1) - (2 ^ (n + 2) - ρ) = ρ := by ring
  have e3 : (2 : ℤ) ^ (n + 1) - (2 ^ (n + 1) - ρ) = ρ := by ring
  rw [hp1] at hθ1
  rw [e2] at hθ2
  rw [e3] at hθ3
  have hK := thetaTowerSibling_K_mul n (ρ : ℤ) hρi
  have h44 : ((2 : ℤ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hjZ : (8 : ℤ) * ((j₁ + j₂ : ℕ) : ℤ) = 8 * ((4 ^ n + 2 * j₃ : ℕ) : ℤ) := by
    push_cast
    linear_combination -h1 - h2 + 2 * h3 + 8 * h44
  have hj : j₁ + j₂ = 4 ^ n + 2 * j₃ := by
    exact_mod_cast mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) hjZ
  have hX : (X : (ZMod 2)⟦X⟧) ^ j₁ * X ^ j₂ = X ^ 4 ^ n * (X ^ j₃) ^ 2 := by
    rw [← pow_add, hj]
    ring
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
  have h2' : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [hθ1, hθ2, hθ3, ← modTwo_jacobi, ← hK, h4, h2']
  generalize thetaTowerK (n + 1) (ρ : ℤ) = A
  generalize thetaTowerK (n + 1) ((2 : ℤ) ^ (n + 2) - ρ) = B
  generalize modTwoEta = E
  generalize 4 ^ n = u at hX ⊢
  generalize 2 ^ n = v
  linear_combination (E ^ (32 * u) * A ^ (2 * v) * B ^ (2 * v)) * hX

/-- **Sibling product**: `θ_{n+1,r} θ_{n+1,2d'-r} = q^{d'²/4} Θ^{2d'²} θ_{n, d'-r}²`
(`d' = 2^{n+1}`; from `thetaTower_product` at two levels, or by the half-sum/half-difference
lattice bijection). -/
theorem thetaTower_sibling_mul (n : ℕ) (r : ℤ) (hr : Odd r) :
    thetaTowerLevelTheta (n + 1) r * thetaTowerLevelTheta (n + 1) (2 ^ (n + 2) - r) =
      X ^ (4 ^ n) * thetaTowerJacobi ^ (2 * 4 ^ (n + 1)) *
        thetaTowerLevelTheta n (2 ^ (n + 1) - r) ^ 2 := by
  have hp3 : (2 : ℤ) ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by ring
  obtain ⟨ρ, hρ, hρlt, hdvd⟩ := thetaTowerSibling_rep ((2 : ℤ) ^ (n + 2)) r (by positivity)
    ⟨2 ^ (n + 1), by ring⟩ hr
  rw [← hp3] at hdvd
  have hdvd' : (2 : ℤ) ^ (n + 2) ∣ r - ρ ∨ (2 : ℤ) ^ (n + 2) ∣ r + ρ :=
    hdvd.imp (dvd_trans ⟨2, by ring⟩) (dvd_trans ⟨2, by ring⟩)
  have e1 : thetaTowerLevelTheta (n + 1) r = thetaTowerLevelTheta (n + 1) (ρ : ℤ) :=
    thetaTowerSibling_theta_congr (n + 1) _ _ hdvd
  have e2 : thetaTowerLevelTheta (n + 1) (2 ^ (n + 2) - r) =
      thetaTowerLevelTheta (n + 1) (2 ^ (n + 2) - (ρ : ℤ)) := by
    refine thetaTowerSibling_theta_congr (n + 1) _ _ ?_
    rcases hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨-c, by linear_combination -hc⟩
    · exact Or.inr ⟨1 - c, by linear_combination -hc⟩
  have e3 : thetaTowerLevelTheta n (2 ^ (n + 1) - r) =
      thetaTowerLevelTheta n (2 ^ (n + 1) - (ρ : ℤ)) := by
    refine thetaTowerSibling_theta_congr n _ _ ?_
    rcases hdvd' with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨-c, by linear_combination -hc⟩
    · exact Or.inr ⟨1 - c, by linear_combination -hc⟩
  rw [e1, e2, e3]
  exact thetaTowerSibling_mul_nat n ρ hρ (by exact_mod_cast hρlt)

end Ising3D
