import Ising.PaperII.Cubic.Coefficients.Finite

/-!
# Stage AG of `manuscript/cubic_ising_ams.tex`: entry points

Section 7, "Finite coefficient formulas" (tex 1332-1704): explicit integer box coefficients,
minimal rectangular supports, the finite shell formula, the logarithmic determinant identity,
the finite determinant formula for the energy and the partition polynomial. One theorem per
inventory entry (`IsingNonDFinite_data/evidence/cubic_ams_2026_12_01/inventory.txt`):

| entry | paper | Lean |
|---|---|---|
| I37 | tex 1339-1369, `P_m`, `v_m`, `M_m`, `ρ`, `b_r(s)`, `E_m`, `q_m(s)` | `cubAG_I37_box_data` |
| I38 | Lemma 7.1 `bulk:box-coefficients`, tex 1371-1419 | `cubAG_I38_box_coefficients` |
| I39 | tex 1421-1432, `log P_m` extended by `0`, `Δ_i`, `W_ℓ` | `cubAG_I39_W_definition` |
| I40 | Lemma 7.2 `bulk:minimal-box`, tex 1434-1498 | `cubAG_I40_minimal_box` |
| I41 | Theorem 7.3 `bulk:shell`, tex 1500-1562 | `cubAG_I41_shell` |
| I42 | eq. `bulk:newton-matrix`, tex 1564-1583 | `cubAG_I42_newton_matrix` |
| I43 | Lemma 7.4 `bulk:newton`, tex 1585-1628 | `cubAG_I43_newton` |
| I44 | Theorem 7.5 `bulk:finite-coefficient`, tex 1630-1665 | `cubAG_I44_finite_coefficient` |
| I45 | tex 1667-1704, `𝒬_n`, eq. `bulk:finite-scalar` | `cubAG_I45_partition` |

Conventions: a box side vector is `m : Fin 3 → ℕ` (Lean direction `i` is the paper's `i + 1`);
difference indices are `ℓ, m : Fin 3 → ℤ`; tuple and matrix indices `j : Fin n` are the paper's
`j + 1`; `F₃ = cubAB_F3`, `h_n = cubAB_h n` (stage AB).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- **I37** (tex 1339-1369): the box data. `P_m(z) = P_{C_m}(z, z, z)`; the box `C_m` has
`v_m = m₁ m₂ m₃` vertices and `M_m` edges; the labelling `ρ(i, j, k) = i + m₁ j + m₁ m₂ k` maps
`C_m` bijectively onto `{0, …, v_m - 1}`; `b_r(s)` is the `r`-th binary digit of `s`; the summand
of `q_m(s)` is the integer `b_u + b_v - 2 b_u b_v`, equal to `1` iff the digits differ; and
`0 ≤ q_m(s) ≤ M_m`. -/
theorem cubAG_I37_box_data (m : Fin 3 → ℕ) :
    cubAG_Pm m =
        MvPolynomial.aeval (fun _ : Fin 3 ↦ (Polynomial.X : Polynomial ℤ)) (cubAB_boxPoly 3 m) ∧
      (cubAB_box 3 m).card = cubAG_v m ∧ (cubAB_boxEdges 3 m).card = cubAG_M m ∧
      Set.BijOn (cubAG_label m) (cubAB_box 3 m : Set (Fin 3 → ℤ))
        (Finset.range (cubAG_v m) : Set ℕ) ∧
      (∀ r s : ℕ, cubAG_digit r s = s / 2 ^ r % 2) ∧
      (∀ s u v : ℕ, (cubAG_cutTerm s s(u, v) : ℤ) =
          (cubAG_digit u s : ℤ) + cubAG_digit v s - 2 * (cubAG_digit u s * cubAG_digit v s) ∧
        cubAG_cutTerm s s(u, v) = if cubAG_digit u s = cubAG_digit v s then 0 else 1) ∧
      ∀ s : ℕ, cubAG_q m s ≤ cubAG_M m :=
  ⟨rfl, cubAG_card_box m, cubAG_card_boxEdges m, cubAG_label_bijOn m, cubAG_digit_eq,
    cubAG_cutTerm_mk, cubAG_q_le m⟩

/-- **I38, Lemma 7.1** (`bulk:box-coefficients`, tex 1371-1419): `A₀(m) = 1`, every `A_j(m)` is a
nonnegative integer, and `P_m(z) = Σ_{j=0}^{⌊M_m/2⌋} A_j(m) z^{2j}`. Also recorded: the spin
formula `P_m(z) = 2^{-v_m} Σ_s (1 - z)^{q_m(s)} (1 + z)^{M_m - q_m(s)}` of the proof and the
bipartite parity `P_m(z) = A_m(z²)`, `A_m` = the library's `isoPoly (bonds (box m))`.
Formulation: all `m ∈ ℕ³` (the paper's `m ∈ ℤ_{>0}³`; a zero side gives `P_m = 1`). -/
theorem cubAG_I38_box_coefficients (m : Fin 3 → ℕ) :
    cubAG_A m 0 = 1 ∧ (∀ j, ∃ N : ℕ, cubAG_A m j = N) ∧
      (cubAG_Pm m).map (Int.castRingHom ℚ) =
        ∑ j ∈ range (cubAG_M m / 2 + 1), Polynomial.C (cubAG_A m j) * Polynomial.X ^ (2 * j) ∧
      (cubAG_Pm m).map (Int.castRingHom ℚ) =
        Polynomial.C ((2 : ℚ) ^ cubAG_v m)⁻¹ *
          ∑ s ∈ range (2 ^ cubAG_v m), (1 - Polynomial.X) ^ cubAG_q m s *
            (1 + Polynomial.X) ^ (cubAG_M m - cubAG_q m s) ∧
      cubAG_Pm m = Polynomial.expand ℤ 2 (isoPoly (bonds (box m))) :=
  ⟨cubAG_A_zero m, cubAG_A_nat m, cubAG_Pm_eq_sum m, cubAG_Pm_spin m,
    cubAG_Pm_eq_expand_isoPoly m⟩

/-- **I39** (tex 1421-1432): `log P_m` is extended by zero to `m ∈ ℤ³` with a nonpositive
coordinate, `Δ_i U_m = U_m - U_{m - e_i}`, and `W_ℓ = Δ₁² Δ₂² Δ₃² log P_ℓ`; moreover `log P_m(z)` is
the isotropic specialisation of the box logarithm `log P_{C_m}(t)` of stage AB. -/
theorem cubAG_I39_W_definition :
    (∀ m : Fin 3 → ℤ, cubAG_logPext m =
        if ∀ i, 0 < m i then cubAG_logP (fun i ↦ (m i).toNat) else 0) ∧
      (∀ (i : Fin 3) (U : (Fin 3 → ℤ) → PowerSeries ℚ) (m : Fin 3 → ℤ),
        cubAG_Delta i U m = U m - U (m - cubAB_unit 3 i)) ∧
      (∀ ℓ : Fin 3 → ℤ, cubAG_W ℓ = cubAG_Delta 0 (cubAG_Delta 0 (cubAG_Delta 1
        (cubAG_Delta 1 (cubAG_Delta 2 (cubAG_Delta 2 cubAG_logPext))))) ℓ) ∧
      ∀ m : Fin 3 → ℕ,
        cubAG_logP m = MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (cubAB_logBox 3 m) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl, cubAG_logP_eq_rename⟩

/-- **I40, Lemma 7.2** (`bulk:minimal-box`, tex 1434-1498): `F₃ = Σ_{ℓ ∈ ℤ_{>0}³} W_ℓ`
coefficientwise, each coefficient being a finite sum (eq. `bulk:minimal-box-eq`);
`ord_z W_ℓ ≥ 2(ℓ₁ + ℓ₂ + ℓ₃ - 3)` (eq. `bulk:box-order`; stated for every `ℓ ∈ ℤ³`, the bound
being `max(·, 0)`); and `W_ℓ = U_ℓ`, the minimal-box contribution. -/
theorem cubAG_I40_minimal_box :
    (∀ k : ℕ,
      {ℓ : Fin 3 → ℤ | (∀ i, 0 < ℓ i) ∧ PowerSeries.coeff k (cubAG_W ℓ) ≠ 0}.Finite ∧
        PowerSeries.coeff k cubAB_F3 =
          ∑ᶠ ℓ ∈ {ℓ : Fin 3 → ℤ | ∀ i, 0 < ℓ i}, PowerSeries.coeff k (cubAG_W ℓ)) ∧
      (∀ ℓ : Fin 3 → ℤ,
        (((2 * (ℓ 0 + ℓ 1 + ℓ 2 - 3)).toNat : ℕ) : ℕ∞) ≤ cubAB_ordZ (cubAG_W ℓ)) ∧
      ∀ ℓ : Fin 3 → ℤ, cubAG_W ℓ = cubAG_U ℓ :=
  ⟨cubAG_F3_eq_finsum_W, cubAG_ordZ_W, cubAG_W_eq_U⟩

/-- **I41, Theorem 7.3** (`bulk:shell`, tex 1500-1562): with `t_m = n + 3 - |m|`,
`𝒮_n = {m ∈ ℤ_{>0}³ : 0 ≤ t_m ≤ 5}` and `β_n(m) = (-1)^{t_m} C(5, t_m)`,
`F₃(z) ≡ Σ_{m ∈ 𝒮_n} β_n(m) log P_m(z) (mod z^{2n+2})`. The paper assumes `n ≥ 1`; the
statement holds for every `n ∈ ℕ`. -/
theorem cubAG_I41_shell (n : ℕ) :
    (∀ m : Fin 3 → ℕ, m ∈ cubAG_shell n ↔
        (∀ i, 0 < m i) ∧ 0 ≤ cubAG_t n m ∧ cubAG_t n m ≤ 5) ∧
      PowerSeries.X ^ (2 * n + 2) ∣
        cubAB_F3 - ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) • cubAG_logP m :=
  ⟨fun _ ↦ cubAG_mem_shell, cubAG_shell_formula n⟩

/-- The entries of the Newton matrix in the displayed form (tex 1567-1576): first column `i a_i`,
superdiagonal `1`, zero above the superdiagonal, and `a_{i-j+1}` on and below the diagonal
(Lean indices `i, j : Fin n` are the paper's `i + 1, j + 1`). -/
theorem cubAG_newtonMat_apply {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (i j : Fin n) :
    cubAG_newtonMat n a i j =
      if (j : ℕ) = 0 then ((i : ℕ) + 1 : R) * a ((i : ℕ) + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else if (i : ℕ) + 1 < (j : ℕ) then 0 else a ((i : ℕ) + 1 - j) := by
  simp only [cubAG_newtonMat, Matrix.of_apply, cubAG_seqExt]
  by_cases h0 : (j : ℕ) = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (j : ℕ) = (i : ℕ) + 1
    · have h3 : (i : ℤ) - (j : ℤ) + 1 = 0 := by omega
      simp only [h3, lt_irrefl, ↓reduceIte]
      simp only [h1, ↓reduceIte]
    · by_cases h4 : (i : ℕ) + 1 < (j : ℕ)
      · have h2 : (i : ℤ) - (j : ℤ) + 1 < 0 := by omega
        simp only [h1, h4, h2, ↓reduceIte]
      · have h2 : ¬ ((i : ℤ) - (j : ℤ) + 1 < 0) := by omega
        have h3 : ¬ ((i : ℤ) - (j : ℤ) + 1 = 0) := by omega
        have h5 : ((i : ℤ) - (j : ℤ) + 1).toNat = (i : ℕ) + 1 - j := by omega
        simp only [h1, h4, h2, h3, h5, ↓reduceIte]

/-- **I42** (eq. `bulk:newton-matrix`, tex 1564-1583): the entries of `𝒩_n(a₁, …, a_n)` are
`(𝒩_n)_{i1} = i a_i` and `(𝒩_n)_{ij} = a_{i-j+1}` (`j ≥ 2`) with `a₀ = 1`, `a_j = 0` for `j < 0`;
explicitly, superdiagonal `1` and zeros above it; for `n = 1` it is the matrix `(a₁)`. -/
theorem cubAG_I42_newton_matrix {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) :
    (∀ i j : Fin n, cubAG_newtonMat n a i j =
      if (j : ℕ) = 0 then ((i : ℕ) + 1 : R) * a ((i : ℕ) + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else if (i : ℕ) + 1 < (j : ℕ) then 0 else a ((i : ℕ) + 1 - j)) ∧
      cubAG_newtonMat 1 a = Matrix.of fun _ _ ↦ a 1 := by
  refine ⟨cubAG_newtonMat_apply n a, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [cubAG_newtonMat]

/-- **I43, Lemma 7.4** (`bulk:newton`, tex 1585-1628): over a field `K` of characteristic zero,
for `A(u) = 1 + Σ_{j ≥ 1} a_j u^j` and `n ≥ 1`, `n [uⁿ] log A(u) = (-1)^{n-1} det 𝒩_n(a₁, …, a_n)`.
(`cubAG_newton` proves it over every commutative `ℚ`-algebra.) -/
theorem cubAG_I43_newton {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) (a : ℕ → K) :
    (n : K) * PowerSeries.coeff n ((PowerSeries.log K).subst (cubAG_Aser a - 1)) =
      (-1) ^ (n - 1) * (cubAG_newtonMat n a).det :=
  cubAG_newton n hn a

/-- **I44, Theorem 7.5** (`bulk:finite-coefficient`, tex 1630-1665): for every `n ≥ 1`,
`h_{2n-1} = 2 (-1)^{n-1} Σ_{m ∈ 𝒮_n} β_n(m) det 𝒩_n(A₁(m), …, A_n(m))`, and `h_{2n-1}` is an
even integer. -/
theorem cubAG_I44_finite_coefficient (n : ℕ) (hn : 1 ≤ n) :
    cubAB_h (2 * n - 1) = 2 * (-1) ^ (n - 1) *
        ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) * (cubAG_newtonMat n (cubAG_A m)).det ∧
      ∃ k : ℤ, cubAB_h (2 * n - 1) = 2 * k :=
  ⟨cubAG_h_det n hn, cubAG_h_even_int n hn⟩

/-- **I45** (tex 1667-1704): the index set `𝒦_n` is finite with `k_j ≤ ⌊n/j⌋`; the coefficients
`n (K-1)! / Π_j k_j!` of `𝒬_n` satisfy the multinomial identity, each quotient being a natural
number, so the coefficients of `𝒬_n` are integers; `𝒬_n(a₁, …, a_n) = n [uⁿ] log A(u)` (over any
commutative `ℚ`-algebra); and `h_{2n-1} = 2 Σ_{m ∈ 𝒮_n} β_n(m) 𝒬_n(A₁(m), …, A_n(m))`
(eq. `bulk:finite-scalar`). -/
theorem cubAG_I45_partition {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : 1 ≤ n)
    (a : ℕ → R) :
    (∀ k ∈ cubAG_Kset n, (∀ j : Fin n, k j ≤ n / ((j : ℕ) + 1)) ∧
      (n : ℚ) * ((cubAG_Ktot k - 1).factorial : ℚ) / ∏ i, ((k i).factorial : ℚ) =
        ∑ j ∈ univ.filter (fun j ↦ 0 < k j), ((j : ℕ) + 1 : ℚ) *
          (((cubAG_Ktot k - 1).factorial : ℚ) /
            (((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ))) ∧
      (∀ j : Fin n, 0 < k j → ∃ N : ℕ, ((cubAG_Ktot k - 1).factorial : ℚ) /
        (((k j - 1).factorial : ℚ) * ∏ i ∈ univ.erase j, ((k i).factorial : ℚ)) = N) ∧
      ∃ c : ℤ, cubAG_Qcoeff n k = c) ∧
    cubAG_Q n a = (n : R) * PowerSeries.coeff n ((PowerSeries.log R).subst (cubAG_Aser a - 1)) ∧
    cubAB_h (2 * n - 1) =
      2 * ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) * cubAG_Q n (cubAG_A m) := by
  refine ⟨fun k hk ↦ ⟨fun j ↦ ?_, cubAG_Qcoeff_multinomial n k hk,
    fun j hj ↦ cubAG_multinomial_nat n k j hj, cubAG_Qcoeff_int n k hk⟩,
    cubAG_Q_eq_coeff_log n hn a, cubAG_h_partition n hn⟩
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
  rw [cubAG_mem_Kset] at hk
  have h := Finset.single_le_sum (f := fun j : Fin n ↦ ((j : ℕ) + 1) * k j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [hk] at h
  simpa using h

end

end Ising3D
