import Ising.Shared.Foundations.Prelude

/-!
# Elementary identities of the anisotropic part (audit entries INTp4, AAp4, TAp6)

Three displayed steps of `manuscript/ising_obstructions_combined.tex` that are elementary
identities, stated as written.

* `combQA_nabla_prod` (INTp4, l.341-344): `∇₁∇₂∇₃ ∏_i (n_i - r_i) = 1` for the forward
  differences `∇_i f(n) = f(n + e_i) - f(n)`.
* `combQA_neg_log_one_sub_le`, `combQA_log_estimate` (AAp4, l.2844-2850): the elementary
  estimate `-log(1 - x) ≤ x + x²/(2(1 - x))` on `[0, 1)` and its value
  `5319939119/65907702000 < 81/1000` at `d = 14641/189000`.
* `combQA_six_orders` (TAp6, l.2753-2781, eq. `aniso:six-orders`): the sum over the six local
  orders at a trivalent vertex, with the numerators of the summands
  (`combQA_sixTerm_eq`) and the three pairings (`combQA_six_pairings`).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### INTp4: the mixed difference of a product of three affine factors -/

/-- The forward difference `∇_i f(n) = f(n + e_i) - f(n)` of a function of `n ∈ ℤ³`. -/
def combQA_nabla {R : Type*} [Sub R] (i : Fin 3) (f : (Fin 3 → ℤ) → R) : (Fin 3 → ℤ) → R :=
  fun n ↦ f (n + Pi.single i 1) - f n

/-- **INTp4** (l.341-344): `∇₁∇₂∇₃ ∏_{i=1}^3 (n_i - r_i) = 1`, for arbitrary `r_i` in a
commutative ring. -/
theorem combQA_nabla_prod {R : Type*} [CommRing R] (r : Fin 3 → R) :
    combQA_nabla 0 (combQA_nabla 1 (combQA_nabla 2 fun n ↦ ∏ i, (((n i : ℤ) : R) - r i))) =
      fun _ ↦ 1 := by
  funext n
  have h01 : ((0 : Fin 3) = 1) = False := by decide
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  simp only [combQA_nabla, Fin.prod_univ_three, Pi.add_apply, Pi.single_apply, h01, h02, h10,
    h12, h20, h21, ↓reduceIte, Int.cast_add, Int.cast_one]
  ring

/-! ### AAp4: the logarithmic estimate of the common high-temperature domain -/

/-- The elementary estimate `-log(1 - x) ≤ x + x²/(2(1 - x))` for `0 ≤ x < 1` (l.2846-2848):
termwise comparison of `Σ_{n ≥ 1} xⁿ/n` with `x + Σ_{n ≥ 2} xⁿ/2`. -/
theorem combQA_neg_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - x)) := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hgeo : HasSum (fun n : ℕ ↦ x / 2 * x ^ n + if n = 0 then x / 2 else 0)
      (x / 2 * (1 - x)⁻¹ + x / 2) :=
    ((hasSum_geometric_of_lt_one h0 h1).mul_left (x / 2)).add (hasSum_ite_eq 0 (x / 2))
  have hle : -Real.log (1 - x) ≤ x / 2 * (1 - x)⁻¹ + x / 2 := by
    refine hasSum_le (fun n ↦ ?_) hlog hgeo
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, add_zero]
      have hpow : 0 ≤ x ^ (n + 1) := pow_nonneg h0 _
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [show x / 2 * x ^ n = x ^ (n + 1) / 2 by ring]
      exact div_le_div_of_nonneg_left hpow (by norm_num) hn2
  have h1x : (1 - x) ≠ 0 := by linarith
  have heq : x / 2 * (1 - x)⁻¹ + x / 2 = x + x ^ 2 / (2 * (1 - x)) := by
    field_simp
    ring
  rw [heq] at hle
  exact hle

/-- **AAp4** (l.2844-2850): for `d = 14641/189000`,
`-log(1 - d) ≤ d + d²/(2(1 - d)) = 5319939119/65907702000 < 81/1000`. -/
theorem combQA_log_estimate :
    -Real.log (1 - 14641 / 189000) ≤
        (14641 / 189000 : ℝ) + (14641 / 189000) ^ 2 / (2 * (1 - 14641 / 189000)) ∧
      (14641 / 189000 : ℝ) + (14641 / 189000) ^ 2 / (2 * (1 - 14641 / 189000)) =
        5319939119 / 65907702000 ∧
      (5319939119 / 65907702000 : ℝ) < 81 / 1000 := by
  refine ⟨combQA_neg_log_one_sub_le (by norm_num) (by norm_num), by norm_num, by norm_num⟩

/-! ### TAp6: the six local orders at a trivalent vertex -/

section SixOrders

variable {K : Type*} [Field K]

/-- The summand of `aniso:six-orders` for the local order `(i, j, k)`:
`u_i^{1_{i>j}}/(1 - u_i) · u_k^{-1_{j>k}}/(1 - u_k⁻¹)`. -/
def combQA_sixTerm (u : Fin 3 → K) (i j k : Fin 3) : K :=
  u i ^ (if j < i then 1 else 0) / (1 - u i) *
    ((u k)⁻¹ ^ (if k < j then 1 else 0) / (1 - (u k)⁻¹))

/-- The second factor of a summand without inverses:
`v^{-e}/(1 - v⁻¹) = -v^{1-e}/(1 - v)` for `e ∈ {0, 1}` and `v ∉ {0, 1}`. -/
theorem combQA_inv_factor {v : K} (hv0 : v ≠ 0) (hv1 : v ≠ 1) {e : ℕ} (he : e ≤ 1) :
    v⁻¹ ^ e / (1 - v⁻¹) = -(v ^ (1 - e)) / (1 - v) := by
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hv1' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have h : 1 - v⁻¹ = (v - 1) / v := by
    field_simp
  rw [h]
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · rw [pow_zero, Nat.sub_zero, pow_one]
    field_simp
    ring
  · rw [pow_one, Nat.sub_self, pow_zero]
    field_simp
    ring

/-- A summand of `aniso:six-orders` without inverses:
`-u_i^{1_{i>j}} u_k^{1 - 1_{j>k}} / ((1 - u_i)(1 - u_k))`. -/
theorem combQA_sixTerm_eq_aux (u : Fin 3 → K) (h0 : ∀ i, u i ≠ 0) (h1 : ∀ i, u i ≠ 1)
    (i j k : Fin 3) :
    combQA_sixTerm u i j k =
      -(u i ^ (if j < i then 1 else 0) * u k ^ (1 - if k < j then 1 else 0)) /
        ((1 - u i) * (1 - u k)) := by
  have he : (if k < j then 1 else 0) ≤ 1 := by split_ifs <;> omega
  rw [combQA_sixTerm, combQA_inv_factor (h0 k) (h1 k) he, div_mul_div_comm]
  congr 1
  ring

/-- The numerator of the summand `(i, j, k)` over the common denominator
`(1 - u₁)(1 - u₂)(1 - u₃)` (l.2767-2771): `-u_i^{1_{i>j}} u_k^{1 - 1_{j>k}} (1 - u_j)`. -/
theorem combQA_sixTerm_eq (u : Fin 3 → K) (h0 : ∀ i, u i ≠ 0) (h1 : ∀ i, u i ≠ 1)
    (σ : Equiv.Perm (Fin 3)) :
    combQA_sixTerm u (σ 0) (σ 1) (σ 2) =
      -(u (σ 0) ^ (if σ 1 < σ 0 then 1 else 0) * u (σ 2) ^ (1 - if σ 2 < σ 1 then 1 else 0) *
          (1 - u (σ 1))) / ((1 - u 0) * (1 - u 1) * (1 - u 2)) := by
  have hprod : (1 - u 0) * (1 - u 1) * (1 - u 2) =
      (1 - u (σ 0)) * (1 - u (σ 1)) * (1 - u (σ 2)) := by
    have h := Equiv.prod_comp σ fun i ↦ 1 - u i
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
    exact h.symm
  have ha := sub_ne_zero.mpr (h1 (σ 0)).symm
  have hb := sub_ne_zero.mpr (h1 (σ 1)).symm
  have hc := sub_ne_zero.mpr (h1 (σ 2)).symm
  rw [combQA_sixTerm_eq_aux u h0 h1, hprod]
  field_simp

/-- The six permutations of `Fin 3`. -/
theorem combQA_perm_three_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

/-- **TAp6** (l.2772-2777): the three pairings of the six local orders: `123` with `321`,
`132` with `231`, `213` with `312` give the numerators `-2u₃(1 - u₂)`, `-2(1 - u₃)` and
`-2u₂u₃(1 - u₁)` (indices `0, 1, 2` here). -/
theorem combQA_six_pairings (u : Fin 3 → K) (h0 : ∀ i, u i ≠ 0) (h1 : ∀ i, u i ≠ 1) :
    combQA_sixTerm u 0 1 2 + combQA_sixTerm u 2 1 0 =
        -2 * u 2 * (1 - u 1) / ((1 - u 0) * (1 - u 1) * (1 - u 2)) ∧
      combQA_sixTerm u 0 2 1 + combQA_sixTerm u 1 2 0 =
        -2 * (1 - u 2) / ((1 - u 0) * (1 - u 1) * (1 - u 2)) ∧
      combQA_sixTerm u 1 0 2 + combQA_sixTerm u 2 0 1 =
        -2 * u 1 * u 2 * (1 - u 0) / ((1 - u 0) * (1 - u 1) * (1 - u 2)) := by
  have ha := sub_ne_zero.mpr (h1 0).symm
  have hb := sub_ne_zero.mpr (h1 1).symm
  have hc := sub_ne_zero.mpr (h1 2).symm
  have d01 : (0 : Fin 3) < 1 := by decide
  have d02 : (0 : Fin 3) < 2 := by decide
  have d12 : (1 : Fin 3) < 2 := by decide
  have n10 : ¬ (1 : Fin 3) < 0 := by decide
  have n20 : ¬ (2 : Fin 3) < 0 := by decide
  have n21 : ¬ (2 : Fin 3) < 1 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [combQA_sixTerm_eq_aux u h0 h1, d01, d02, d12, n10, n20, n21, ↓reduceIte,
      pow_one, pow_zero, Nat.sub_self, Nat.sub_zero] <;>
    field_simp <;> ring

/-- **TAp6** (l.2759-2766, eq. `aniso:six-orders`): for `u₁, u₂, u₃ ∉ {0, 1}`,
`Σ_{(i,j,k) ∈ S₃} u_i^{1_{i>j}}/(1 - u_i) · u_k^{-1_{j>k}}/(1 - u_k⁻¹)
  = -2(1 - u₁u₂u₃)/((1 - u₁)(1 - u₂)(1 - u₃))`. -/
theorem combQA_six_orders (u : Fin 3 → K) (h0 : ∀ i, u i ≠ 0) (h1 : ∀ i, u i ≠ 1) :
    ∑ σ : Equiv.Perm (Fin 3), combQA_sixTerm u (σ 0) (σ 1) (σ 2) =
      -2 * (1 - u 0 * u 1 * u 2) / ((1 - u 0) * (1 - u 1) * (1 - u 2)) := by
  obtain ⟨p1, p2, p3⟩ := combQA_six_pairings u h0 h1
  have ha := sub_ne_zero.mpr (h1 0).symm
  have hb := sub_ne_zero.mpr (h1 1).symm
  have hc := sub_ne_zero.mpr (h1 2).symm
  rw [combQA_perm_three_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : ((1 : Equiv.Perm (Fin 3)) 0, (1 : Equiv.Perm (Fin 3)) 1,
      (1 : Equiv.Perm (Fin 3)) 2) = (0, 1, 2) := by decide
  have e2 : ((Equiv.swap (0 : Fin 3) 2) 0, (Equiv.swap (0 : Fin 3) 2) 1,
      (Equiv.swap (0 : Fin 3) 2) 2) = (2, 1, 0) := by decide
  have e3 : ((Equiv.swap (1 : Fin 3) 2) 0, (Equiv.swap (1 : Fin 3) 2) 1,
      (Equiv.swap (1 : Fin 3) 2) 2) = (0, 2, 1) := by decide
  have e4 : ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0,
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1,
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = (1, 2, 0) := by decide
  have e5 : ((Equiv.swap (0 : Fin 3) 1) 0, (Equiv.swap (0 : Fin 3) 1) 1,
      (Equiv.swap (0 : Fin 3) 1) 2) = (1, 0, 2) := by decide
  have e6 : ((Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0,
      (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1,
      (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2) = (2, 0, 1) := by decide
  simp only [Prod.mk.injEq] at e1 e2 e3 e4 e5 e6
  rw [e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2, e4.1, e4.2.1, e4.2.2,
    e5.1, e5.2.1, e5.2.2, e6.1, e6.2.1, e6.2.2]
  have hsum : combQA_sixTerm u 0 1 2 + (combQA_sixTerm u 2 1 0 + (combQA_sixTerm u 0 2 1 +
      (combQA_sixTerm u 1 2 0 + (combQA_sixTerm u 1 0 2 + combQA_sixTerm u 2 0 1)))) =
      (combQA_sixTerm u 0 1 2 + combQA_sixTerm u 2 1 0) +
        (combQA_sixTerm u 0 2 1 + combQA_sixTerm u 1 2 0) +
        (combQA_sixTerm u 1 0 2 + combQA_sixTerm u 2 0 1) := by ring
  rw [hsum, p1, p2, p3]
  field_simp
  ring

end SixOrders

end Ising3D
