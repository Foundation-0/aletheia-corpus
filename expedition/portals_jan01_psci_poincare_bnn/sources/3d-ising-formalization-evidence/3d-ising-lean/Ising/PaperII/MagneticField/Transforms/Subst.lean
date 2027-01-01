import Ising.PaperII.MagneticField.Transforms.BridgeDefs
import Ising.PaperII.MagneticField.Transforms.PhiStab

/-!
# Stage ExAI (second part): the logarithm of `P_L(v, 1 - 4ξ)` and the slicing of two-variable
# series

`cubic_ising_onsager.tex`, tex l.819-822 (the step "comparing stable coefficients in
`field:finite-bridge`"). The torus polynomial `P_L(v, q)` has `q`-degree at most its thermal
degree, so `q = 1 - 4ξ` can be substituted in `log P_L(v, q)` term by term:

* `exAI_sb_coeff_log_Pxi`:
  `[v^m ξ^n] log P_L(v, 1 - 4ξ) = (-4)^n Σ_{k ≤ m} binom(k, n) [v^m q^k] log P_L(v, q)`;
* `exAI_slice R`: the regrouping `R⟦v, ξ⟧ → R⟦v⟧⟦ξ⟧` of a series in two variables as a series
  in the outer variable `ξ` (variable `1`) with coefficients in the series in `v` (variable `0`),
  with its coefficient formula `exAI_sl_coeff`, its compatibility with `∂_ξ`
  (`exAI_sl_pderiv`) and its value on `P_L(v, 1 - 4ξ)` (`exAI_sl_Pxi`);
* `exAI_sb_logderiv`: `P · ∂_ξ log P = ∂_ξ P` for `P = P_L(v, 1 - 4ξ)` in `ℚ⟦v⟧⟦ξ⟧`.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Slicing -/

/-- The embedding `Option Unit ↪ Fin 2` sending `none` to the variable `1` (the outer
variable) and `some ()` to the variable `0` (the inner variable). -/
def exAI_sl_emb : Option Unit ↪ Fin 2 :=
  ⟨fun o ↦ o.elim 1 fun _ ↦ 0, by
    intro x y h
    cases x <;> cases y <;> simp_all⟩

/-- The regrouping `R⟦x₀, x₁⟧ → R⟦x₀⟧⟦x₁⟧` of a power series in two variables as a power series
in the variable `1` (outer) whose coefficients are power series in the variable `0` (inner):
`[x₀^m] [x₁^n] (exAI_slice R F) = [x₀^m x₁^n] F` (`exAI_sl_coeff`). -/
def exAI_slice (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries (PowerSeries R) :=
  (MvPowerSeries.optionEquivLeft Unit R).toAlgHom.comp (MvPowerSeries.killCompl exAI_sl_emb)

/-- The exponent `(m, n)` is the image of `optionElim n (single () m)` under `exAI_sl_emb`. -/
theorem exAI_sl_embDomain (m n : ℕ) :
    Finsupp.embDomain exAI_sl_emb (Finsupp.optionElim n (Finsupp.single () m)) =
      Finsupp.single 0 m + Finsupp.single 1 n := by
  ext k
  fin_cases k
  · change Finsupp.embDomain exAI_sl_emb _ (exAI_sl_emb (some ())) = _
    rw [Finsupp.embDomain_apply]
    simp [exAI_sl_emb]
  · change Finsupp.embDomain exAI_sl_emb _ (exAI_sl_emb none) = _
    rw [Finsupp.embDomain_apply]
    simp [exAI_sl_emb]

/-- The coefficients of the regrouped series. -/
theorem exAI_sl_coeff (R : Type*) [CommRing R] (F : MvPowerSeries (Fin 2) R) (m n : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff n (exAI_slice R F)) =
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) F := by
  change MvPowerSeries.coeff (Finsupp.single () m) (PowerSeries.coeff n
    (MvPowerSeries.optionEquivLeft Unit R (MvPowerSeries.killCompl exAI_sl_emb F))) = _
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft, MvPowerSeries.coeff_killCompl,
    exAI_sl_embDomain]

/-- Regrouping commutes with the derivative in the outer variable. -/
theorem exAI_sl_pderiv (R : Type*) [CommRing R] (F : MvPowerSeries (Fin 2) R) :
    exAI_slice R (MvPowerSeries.pderiv 1 F) = d⁄dX (exAI_slice R F) := by
  ext n m
  rw [exAI_sl_coeff, MvPowerSeries.coeff_pderiv, PowerSeries.coeff_derivative]
  have h : ((n : PowerSeries R) + 1) = PowerSeries.C ((n : R) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [h, PowerSeries.coeff_mul_C, exAI_sl_coeff, add_assoc, ← Finsupp.single_add]
  simp

/-- Regrouping sends the variable `0` to the inner variable `C X`. -/
theorem exAI_sl_X_zero (R : Type*) [CommRing R] :
    exAI_slice R (MvPowerSeries.X 0) = PowerSeries.C PowerSeries.X := by
  change (MvPowerSeries.optionEquivLeft Unit R)
    (MvPowerSeries.killCompl exAI_sl_emb (MvPowerSeries.X (exAI_sl_emb (some ())))) = _
  rw [MvPowerSeries.killCompl_X, MvPowerSeries.optionEquivLeft_X_some]
  rfl

/-- Regrouping sends the variable `1` to the outer variable `X`. -/
theorem exAI_sl_X_one (R : Type*) [CommRing R] :
    exAI_slice R (MvPowerSeries.X 1) = PowerSeries.X := by
  change (MvPowerSeries.optionEquivLeft Unit R)
    (MvPowerSeries.killCompl exAI_sl_emb (MvPowerSeries.X (exAI_sl_emb none))) = _
  rw [MvPowerSeries.killCompl_X, MvPowerSeries.optionEquivLeft_X_none]

/-- The regrouping of `p(v, 1 - 4ξ)` over `ℚ`, for every integer polynomial `p(v, q)`, is the
polynomial `p(v, 1 - 4ξ)` in `ξ` with coefficients in `ℚ⟦v⟧`. -/
theorem exAI_sl_aeval (p : MvPolynomial (Fin 2) ℤ) :
    exAI_slice ℚ ((MvPolynomial.map (Int.castRingHom ℚ)
        (MvPolynomial.aeval ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] p) :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) =
      ((MvPolynomial.aeval ![C (PowerSeries.X : ℚ⟦X⟧), 1 - C 4 * X] p :
        Polynomial ℚ⟦X⟧) : PowerSeries ℚ⟦X⟧) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, eq_intCast, eq_intCast, map_intCast,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_intCast, map_intCast,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_intCast]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coe_add, Polynomial.coe_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.coe_mul, Polynomial.coe_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i
    · simp [exAI_sl_X_zero]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_mul, map_one, map_ofNat]
      simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, MvPolynomial.map_X, MvPolynomial.coe_X,
        exAI_sl_X_one, Polynomial.coe_X]

/-- The regrouping of `P_L(v, 1 - 4ξ)` over `ℚ` is the polynomial
`Σ_A v^{|A|} (1 - 4ξ)^{|∂A|/2}` in `ξ` with coefficients in `ℚ⟦v⟧`. -/
theorem exAI_sl_Pxi (L : ℕ) [NeZero L] :
    exAI_slice ℚ ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) =
      ((MvPolynomial.aeval ![C (PowerSeries.X : ℚ⟦X⟧), 1 - C 4 * X] (exAI_P L) :
        Polynomial ℚ⟦X⟧) : PowerSeries ℚ⟦X⟧) := by
  exact exAI_sl_aeval (exAI_P L)

/-! ### The logarithm of `P_L(v, 1 - 4ξ)` -/

/-- `P_L(v, 1 - 4ξ)` has constant term `1`. -/
theorem exAI_sb_constantCoeff_Pxi (L : ℕ) [NeZero L] :
    MvPolynomial.constantCoeff (exAI_Pxi L) = 1 := by
  classical
  rw [exAI_Pxi, exAI_P, map_sum, map_sum, Finset.sum_eq_single ∅]
  · simp
  · intro A _ hA
    have : A.card ≠ 0 := by rwa [ne_eq, Finset.card_eq_zero]
    simp [this]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- Two exponents `v^a q^j` and `v^m q^n` are equal exactly when `a = m` and `j = n`. -/
theorem exAI_sb_exp_inj {a j m n : ℕ} :
    (Finsupp.single 0 a + Finsupp.single 1 j : Fin 2 →₀ ℕ) =
      Finsupp.single 0 m + Finsupp.single 1 n ↔ a = m ∧ j = n := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The binomial theorem for one monomial:
`[v^m ξ^n] v^a (1 - 4ξ)^b = (-4)^n binom(b, n)` if `a = m`, and `0` otherwise. -/
theorem exAI_sb_coeff_monomial (a b m n : ℕ) :
    (MvPolynomial.X 0 ^ a * (1 - 4 * MvPolynomial.X 1) ^ b : MvPolynomial (Fin 2) ℚ).coeff
      (Finsupp.single 0 m + Finsupp.single 1 n) =
      if a = m then (-4 : ℚ) ^ n * (b.choose n : ℚ) else 0 := by
  classical
  have h1 : (1 - 4 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.C (-4) * MvPolynomial.X 1 + 1 := by
    rw [map_neg, map_ofNat]
    ring
  have h2 : ∀ j : ℕ, (MvPolynomial.X 0 ^ a * ((MvPolynomial.C (-4) * MvPolynomial.X 1) ^ j *
      1 ^ (b - j) * (b.choose j : MvPolynomial (Fin 2) ℚ)) : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 j)
        ((-4 : ℚ) ^ j * (b.choose j : ℚ)) := by
    intro j
    rw [MvPolynomial.monomial_single_add, ← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul,
      map_pow, map_natCast]
    ring
  rw [h1, add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
  simp only [h2, MvPolynomial.coeff_monomial, exAI_sb_exp_inj]
  by_cases ham : a = m
  · simp only [ham, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hn
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · simp only [ham, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- The substitution `q = 1 - 4ξ` in a polynomial `r(v, q)` all of whose monomials `v^a q^b`
have `b ≤ a`: `[v^m ξ^n] r(v, 1 - 4ξ) = (-4)^n Σ_{k ≤ m} binom(k, n) [v^m q^k] r`. -/
theorem exAI_sb_coeff_aeval (r : MvPolynomial (Fin 2) ℚ)
    (hr : ∀ e ∈ r.support, e 1 ≤ e 0) (m n : ℕ) :
    (MvPolynomial.aeval ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] r :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 m + Finsupp.single 1 n) =
      (-4 : ℚ) ^ n * ∑ k ∈ Finset.range (m + 1), (k.choose n : ℚ) *
        r.coeff (Finsupp.single 0 m + Finsupp.single 1 k) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum, Finset.mul_sum]
  have h1 : ∀ e : Fin 2 →₀ ℕ, ((algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) (r.coeff e) *
        ∏ i, (![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] :
          Fin 2 → MvPolynomial (Fin 2) ℚ) i ^ e i).coeff
        (Finsupp.single 0 m + Finsupp.single 1 n) =
      r.coeff e * if e 0 = m then (-4 : ℚ) ^ n * ((e 1).choose n : ℚ) else 0 := by
    intro e
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exAI_sb_coeff_monomial]
  simp only [h1]
  refine Finset.sum_bij_ne_zero (fun e _ _ ↦ e 1) ?_ ?_ ?_ ?_
  · intro e he hne
    have h0 : e 0 = m := by
      by_contra h
      exact hne (by simp only [h, ↓reduceIte, mul_zero])
    have := hr e he
    rw [Finset.mem_range]
    omega
  · intro e₁ _ hne₁ e₂ _ hne₂ h
    have h1 : e₁ 0 = m := by
      by_contra h
      exact hne₁ (by simp only [h, ↓reduceIte, mul_zero])
    have h2 : e₂ 0 = m := by
      by_contra h
      exact hne₂ (by simp only [h, ↓reduceIte, mul_zero])
    rw [exAI_fin2_eq e₁, exAI_fin2_eq e₂, h1, h2, h]
  · intro k _ hne
    have hc : r.coeff (Finsupp.single 0 m + Finsupp.single 1 k) ≠ 0 := by
      intro h
      exact hne (by rw [h, mul_zero, mul_zero])
    refine ⟨Finsupp.single 0 m + Finsupp.single 1 k, MvPolynomial.mem_support_iff.2 hc, ?_, ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one,
        not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add, ↓reduceIte]
      intro h
      exact hne (by linear_combination h)
    · simp
  · intro e _ hne
    have h0 : e 0 = m := by
      by_contra h
      exact hne (by simp only [h, ↓reduceIte, mul_zero])
    have he : Finsupp.single 0 m + Finsupp.single 1 (e 1) = e := by
      rw [← h0]
      exact (exAI_fin2_eq e).symm
    simp only [h0, ↓reduceIte, he]
    ring

/-- **The logarithm at `q = 1 - 4ξ`.** For all `m`, `n`,
`[v^m ξ^n] log P_L(v, 1 - 4ξ) = (-4)^n Σ_{k ≤ m} binom(k, n) [v^m q^k] log P_L(v, q)`: the
coefficient of `v^m` of `log P_L(v, q)` is a polynomial of degree at most `m` in `q`, in which
`q = 1 - 4ξ` is substituted. -/
theorem exAI_sb_coeff_log_Pxi (L : ℕ) [NeZero L] (m n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n)
      ((PowerSeries.log ℚ).subst
        ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPowerSeries (Fin 2) ℚ) - 1)) =
      (-4 : ℚ) ^ n * ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) := by
  classical
  set p : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (exAI_P L) - 1
    with hp
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) - 1 =
      MvPolynomial.aeval ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] p := by
    have hg : (fun i : Fin 2 ↦ MvPolynomial.map (Int.castRingHom ℚ)
        ((![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) i)) =
        ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] := by
      funext i
      fin_cases i <;> simp
    rw [hp, map_sub, map_one, exAI_Pxi, MvPolynomial.map_aeval_eq_aeval_map_map, hg]
  have hU1 : ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) - 1 =
      ((MvPolynomial.aeval ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] p :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
    rw [← hmap]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
  have hU2 : ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_P L) : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) - 1 = (p : MvPowerSeries (Fin 2) ℚ) := by
    simp only [p, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
  have hsupp : ∀ e ∈ p.support, e 1 ≤ e 0 := by
    intro e he
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ he) with h | h
    · exact exAI_P_support_qdeg L e (MvPolynomial.support_map_subset _ _ h)
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at h
      split_ifs at h with h0
      · rw [← h0]
        simp
      · exact absurd rfl h
  have hdeg : ∀ k : ℕ, (Finsupp.single 0 m + Finsupp.single 1 k : Fin 2 →₀ ℕ).degree = m + k := by
    intro k
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have hlog : ∀ k ∈ Finset.range (m + 1),
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
        ∑ j ∈ Finset.range (2 * m + n + 1), PowerSeries.coeff j (PowerSeries.log ℚ) *
          (p ^ j).coeff (Finsupp.single 0 m + Finsupp.single 1 k) := by
    intro k hk
    have hk1 := Finset.mem_range.1 hk
    rw [exAI_logP, cubAA_coeff_subst_eq_sum (PowerSeries.log ℚ)
      (exAI_fm_constantCoeff_sub_one _ (exAI_constantCoeff_P L)) _
      (N := 2 * m + n + 1) (by rw [hdeg]; omega), hU2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  rw [cubAA_coeff_subst_eq_sum (PowerSeries.log ℚ)
    (exAI_fm_constantCoeff_sub_one _ (exAI_sb_constantCoeff_Pxi L)) _
    (N := 2 * m + n + 1) (by rw [hdeg]; omega), hU1]
  have hrhs : ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
        ∑ j ∈ Finset.range (2 * m + n + 1), PowerSeries.coeff j (PowerSeries.log ℚ) *
          (p ^ j).coeff (Finsupp.single 0 m + Finsupp.single 1 k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hlog k hk]
  rw [hrhs]
  have hterm : ∀ j : ℕ, MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n)
      (((MvPolynomial.aeval ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] p :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) ^ j) =
      (-4 : ℚ) ^ n * ∑ k ∈ Finset.range (m + 1), (k.choose n : ℚ) *
        (p ^ j).coeff (Finsupp.single 0 m + Finsupp.single 1 k) := by
    intro j
    rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe, ← map_pow]
    exact exAI_sb_coeff_aeval (p ^ j) (fun e he ↦ exAI_fm_qdeg_pow hsupp j he) m n
  simp only [hterm, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The logarithmic derivative in `ξ`.** In `ℚ⟦v⟧⟦ξ⟧`, with `P = P_L(v, 1 - 4ξ)`:
`P · ∂_ξ log P = ∂_ξ P`. -/
theorem exAI_sb_logderiv (L : ℕ) [NeZero L] :
    exAI_slice ℚ ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
      d⁄dX (exAI_slice ℚ ((PowerSeries.log ℚ).subst
        ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPowerSeries (Fin 2) ℚ) - 1))) =
      d⁄dX (exAI_slice ℚ ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ)) := by
  have hP := exAI_sb_constantCoeff_Pxi L
  have hc : MvPowerSeries.constantCoeff
      ((exAI_Pxi L : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) = ((1 : ℤˣ) : ℤ) := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hP, Units.val_one]
  have H : ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.pderiv 1 ((PowerSeries.log ℚ).subst
        ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPowerSeries (Fin 2) ℚ) - 1)) =
      MvPowerSeries.pderiv 1 ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
        MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
    rw [exAI_fm_pderiv_log _ hP 1, exAI_fm_coe_map, ← map_mul, ← mul_assoc,
      MvPowerSeries.mul_invOfUnit _ _ hc, one_mul, exAI_fm_map_pderiv]
  rw [← exAI_sl_pderiv, ← exAI_sl_pderiv, ← map_mul, H]

end

end Ising3D
