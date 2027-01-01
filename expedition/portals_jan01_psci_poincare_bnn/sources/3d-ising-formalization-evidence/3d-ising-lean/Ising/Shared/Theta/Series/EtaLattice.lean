import Ising.Shared.Theta.Series.Prod
import Ising.Shared.Theta.Series.Jtp

/-!
# Stages A2-A5, common part: lattice points of the Jacobi triple product

Auxiliary statements for the stages A2-A5 of the characteristic-two field theorem (see
`ThetaTowerDefs.lean`), used in `ThetaTowerEta` and `ThetaTowerTheta`.

* `thetaTowerLattice_ite_congr`: indicators depend only on their condition.
* Arithmetic: squares of odd numbers (`thetaTowerLattice_odd_sq`,
  `thetaTowerLattice_odd_of_sq`), and the residue conditions `m ≡ ± r (mod M)` of the theta
  series as divisibility conditions in `ℤ` (`thetaTowerLattice_zmod_iff`,
  `thetaTowerLattice_dvd_sub_iff`, `thetaTowerLattice_dvd_add_iff`,
  `thetaTowerLattice_theta_coeff`).
* The sum side of `thetaTower_jtp` in theta form: for `0 < γ < β` the map `k ↦ |2βk + γ|` is a
  bijection from the integers `k` with `gβ k² + gγ k = e` onto the `m ≥ 0` with
  `g m² = 4βe + gγ²` and `m ≡ ± γ (mod 2β)`, and there is at most one such `k`
  (`thetaTowerLattice_subsingleton`, `thetaTowerLattice_card`, `thetaTowerLattice_jtp`).
* Iterated Frobenius on the Euler-type products (`thetaTowerLattice_frobenius_pow`).
-/

open PowerSeries

namespace Ising3D

/-- An indicator `if b then x else y` depends only on the truth value of its condition,
whatever decidability instances are used. -/
theorem thetaTowerLattice_ite_congr {α : Type*} {b c : Prop} {db : Decidable b}
    {dc : Decidable c} (x y : α) (h : b ↔ c) : @ite α b db x y = @ite α c dc x y := by
  by_cases hb : b
  · have hc : c := h.mp hb
    simp only [hb, hc, ↓reduceIte]
  · have hc : ¬ c := fun hc ↦ hb (h.mpr hc)
    simp only [hb, hc, ↓reduceIte]

/-- The square of an odd natural number is `≡ 1` modulo `8`. -/
theorem thetaTowerLattice_odd_sq {n : ℕ} (hn : Odd n) : ∃ j, n ^ 2 = 8 * j + 1 := by
  obtain ⟨s, rfl⟩ := hn
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self s
  exact ⟨t, by linear_combination 4 * ht⟩

/-- A natural number whose square is `8e + 1` is odd. -/
theorem thetaTowerLattice_odd_of_sq {n e : ℕ} (h : n ^ 2 = 8 * e + 1) : Odd n := by
  by_contra hn
  rw [Nat.not_odd_iff_even] at hn
  obtain ⟨k, rfl⟩ := hn
  have h1 : (k + k) ^ 2 = 4 * (k * k) := by ring
  omega

/-- The residue conditions `m ≡ ± r (mod M)` in `ZMod M` are divisibility conditions in `ℤ`. -/
theorem thetaTowerLattice_zmod_iff (M m : ℕ) (r : ℤ) :
    ((m : ZMod M) = r ∨ (m : ZMod M) = -r) ↔ ((M : ℤ) ∣ m - r ∨ (M : ℤ) ∣ m + r) := by
  have h1 : (m : ZMod M) = r ↔ (M : ℤ) ∣ m - r := by
    rw [← Int.cast_natCast (R := ZMod M) m, ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg,
      neg_sub]
  have h2 : (m : ZMod M) = -r ↔ (M : ℤ) ∣ m + r := by
    rw [← Int.cast_natCast (R := ZMod M) m, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub,
      ← dvd_neg]
    have : -(-r - (m : ℤ)) = m + r := by ring
    rw [this]
  rw [h1, h2]

/-- For a representative `a < M`: `m ≡ a (mod M)` iff `m % M = a`. -/
theorem thetaTowerLattice_dvd_sub_iff (M m a : ℕ) (ha : a < M) :
    (M : ℤ) ∣ (m : ℤ) - a ↔ m % M = a := by
  rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt ha, eq_comm]

/-- For a representative `0 < a < M`: `m ≡ -a (mod M)` iff `m % M = M - a`. -/
theorem thetaTowerLattice_dvd_add_iff (M m a : ℕ) (ha : 0 < a) (haM : a < M) :
    (M : ℤ) ∣ (m : ℤ) + a ↔ m % M = M - a := by
  have h1 : (M : ℤ) ∣ (m : ℤ) + a ↔ M ∣ m + a := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_add]
  have h2 : m + a = M * (m / M) + (m % M + a) := by
    have := Nat.div_add_mod m M
    omega
  have h3 : m % M < M := Nat.mod_lt _ (by omega)
  rw [h1, h2, Nat.dvd_add_right (dvd_mul_right _ _)]
  constructor
  · rintro ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 1 with h | h
      · have : c = 0 := by omega
        subst this
        omega
      · rcases Nat.lt_or_ge 1 c with h' | h'
        · have : M * 2 ≤ M * c := Nat.mul_le_mul_left M h'
          omega
        · omega
    subst hc1
    omega
  · intro h
    exact ⟨1, by omega⟩

open Classical in
/-- The coefficients of `θ_{M,r}`, with the residue conditions as divisibility in `ℤ`. -/
theorem thetaTowerLattice_theta_coeff (M : ℕ) (r : ℤ) (e : ℕ) :
    coeff e (thetaTowerTheta M r) =
      if ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧ ((M : ℤ) ∣ m - r ∨ (M : ℤ) ∣ m + r) then 1 else 0 := by
  rw [thetaTowerTheta, coeff_mk]
  refine thetaTowerLattice_ite_congr _ _ ?_
  simp only [thetaTowerLattice_zmod_iff]

/-- For `0 < γ < β` at most one integer `k` satisfies `gβ k² + gγ k = e`. -/
theorem thetaTowerLattice_subsingleton (g β γ : ℕ) (hg : 0 < g) (hγ : 0 < γ) (hγβ : γ < β)
    (e : ℕ) :
    Subsingleton {k : ℤ // ((g * β : ℕ) : ℤ) * k ^ 2 + ((g * γ : ℕ) : ℤ) * k = (e : ℤ)} := by
  refine ⟨fun ⟨k, hk⟩ ⟨l, hl⟩ ↦ Subtype.ext ?_⟩
  show k = l
  push_cast at hk hl
  have h0 : (g : ℤ) * ((k - l) * (β * (k + l) + γ)) = 0 := by linear_combination hk - hl
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hg') with h1 | h1
  · linarith
  · exfalso
    have hdvd : (β : ℤ) ∣ γ := ⟨-(k + l), by linarith⟩
    have := Int.le_of_dvd (by exact_mod_cast hγ) hdvd
    omega

open Classical in
/-- Counting modulo two the lattice points of the Jacobi triple product: for `0 < γ < β` the
number of `k ∈ ℤ` with `gβ k² + gγ k = e` is `1` if there is `m ≥ 0` with
`g m² = 4βe + gγ²` and `m ≡ ± γ (mod 2β)` (namely `m = |2βk + γ|`), and `0` otherwise. -/
theorem thetaTowerLattice_card (g β γ : ℕ) (hg : 0 < g) (hγ : 0 < γ) (hγβ : γ < β) (e : ℕ) :
    (Nat.card {k : ℤ // ((g * β : ℕ) : ℤ) * k ^ 2 + ((g * γ : ℕ) : ℤ) * k = (e : ℤ)} : ZMod 2) =
      if ∃ m : ℕ, g * m ^ 2 = 4 * β * e + g * γ ^ 2 ∧
        ((2 * β : ℤ) ∣ m - γ ∨ (2 * β : ℤ) ∣ m + γ) then 1 else 0 := by
  have hsub := thetaTowerLattice_subsingleton g β γ hg hγ hγβ e
  have hβ : (4 * β : ℤ) ≠ 0 := by
    have : (0 : ℤ) < β := by exact_mod_cast (by omega : 0 < β)
    positivity
  split_ifs with h
  · obtain ⟨m, hm, hmod⟩ := h
    have hm' : (g : ℤ) * m ^ 2 = 4 * β * e + g * γ ^ 2 := by exact_mod_cast hm
    have hex : ∃ k : ℤ, ((g * β : ℕ) : ℤ) * k ^ 2 + ((g * γ : ℕ) : ℤ) * k = (e : ℤ) := by
      rcases hmod with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k, ?_⟩
        push_cast
        have hm2 : (m : ℤ) = γ + 2 * β * k := by linarith
        rw [hm2] at hm'
        have h0 : (4 * β : ℤ) * (g * β * k ^ 2 + g * γ * k - e) = 0 := by
          linear_combination hm'
        have := (mul_eq_zero.mp h0).resolve_left hβ
        linarith
      · refine ⟨-k, ?_⟩
        push_cast
        have hm2 : (m : ℤ) = -γ + 2 * β * k := by linarith
        rw [hm2] at hm'
        have h0 : (4 * β : ℤ) * (g * β * (-k) ^ 2 + g * γ * (-k) - e) = 0 := by
          linear_combination hm'
        have := (mul_eq_zero.mp h0).resolve_left hβ
        linarith
    obtain ⟨k, hk⟩ := hex
    have : Unique {k : ℤ // ((g * β : ℕ) : ℤ) * k ^ 2 + ((g * γ : ℕ) : ℤ) * k = (e : ℤ)} :=
      ⟨⟨⟨k, hk⟩⟩, fun x ↦ Subsingleton.elim _ _⟩
    rw [Nat.card_unique, Nat.cast_one]
  · have : IsEmpty {k : ℤ // ((g * β : ℕ) : ℤ) * k ^ 2 + ((g * γ : ℕ) : ℤ) * k = (e : ℤ)} := by
      refine ⟨fun ⟨k, hk⟩ ↦ h ?_⟩
      push_cast at hk
      refine ⟨(2 * β * k + γ : ℤ).natAbs, ?_, ?_⟩
      · have h1 : (((2 * β * k + γ : ℤ).natAbs : ℕ) : ℤ) ^ 2 = (2 * β * k + γ) ^ 2 :=
          Int.natAbs_sq _
        have h2 : (g : ℤ) * (((2 * β * k + γ : ℤ).natAbs : ℕ) : ℤ) ^ 2 =
            4 * β * e + g * γ ^ 2 := by
          rw [h1]
          linear_combination 4 * (β : ℤ) * hk
        exact_mod_cast h2
      · rcases Int.natAbs_eq (2 * β * k + γ : ℤ) with h1 | h1
        · exact Or.inl ⟨k, by linarith⟩
        · exact Or.inr ⟨-k, by linarith⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

open Classical in
/-- **Jacobi triple product modulo two, theta form**: for `0 < γ < β` and `g > 0`,
`Σ_{m ≥ 0, m ≡ ± γ (2β), g m² = 4βe + gγ²} q^e` is the triple product with `(b, c) = (gβ, gγ)`
(`thetaTower_jtp` with `m = |2βk + γ|`). -/
theorem thetaTowerLattice_jtp (g β γ : ℕ) (hg : 0 < g) (hγ : 0 < γ) (hγβ : γ < β) :
    (PowerSeries.mk fun e ↦
        if ∃ m : ℕ, g * m ^ 2 = 4 * β * e + g * γ ^ 2 ∧
          ((2 * β : ℤ) ∣ m - γ ∨ (2 * β : ℤ) ∣ m + γ) then (1 : ZMod 2) else 0) =
      thetaTowerProd (fun m ↦ if m % (2 * (g * β)) = 0 then 1 else 0) *
        thetaTowerProd (fun m ↦ (if m % (2 * (g * β)) = g * β + g * γ then 1 else 0) +
          (if m % (2 * (g * β)) = g * β - g * γ then 1 else 0)) := by
  rw [← thetaTower_jtp (g * β) (g * γ) (Nat.mul_lt_mul_of_pos_left hγβ hg)]
  ext e
  rw [coeff_mk, coeff_mk, thetaTowerLattice_card g β γ hg hγ hγβ e]

/-- Iterated Frobenius on products in characteristic two:
`(∏ (1 - qⁿ)^{a n})^{2^j} = ∏ (1 - q^{2^j n})^{a n}`. -/
theorem thetaTowerLattice_frobenius_pow (a : ℕ → ℕ) (j : ℕ) :
    (thetaTowerProd a : (ZMod 2)⟦X⟧) ^ 2 ^ j =
      thetaTowerProd (fun m ↦ if m % 2 ^ j = 0 then a (m / 2 ^ j) else 0) := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, ← thetaTowerProd_frobenius]
    congr 1
    funext m
    rw [Nat.div_div_eq_div_mul, mul_comm (2 ^ j) 2]
    by_cases h2 : m % 2 = 0
    · obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
      have h3 : 2 * c % (2 * 2 ^ j) = 2 * (c % 2 ^ j) := Nat.mul_mod_mul_left 2 c (2 ^ j)
      have h4 : 2 * c / 2 = c := by omega
      simp only [h2, ↓reduceIte, h3, h4]
      by_cases h5 : c % 2 ^ j = 0
      · simp only [h5, mul_zero, ↓reduceIte]
      · have h6 : 2 * (c % 2 ^ j) ≠ 0 := by omega
        simp only [h5, h6, ↓reduceIte]
    · have h3 : m % (2 * 2 ^ j) ≠ 0 := by
        intro h
        exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 2 _) (Nat.dvd_of_mod_eq_zero h)))
      simp only [h2, h3, ↓reduceIte]

end Ising3D
