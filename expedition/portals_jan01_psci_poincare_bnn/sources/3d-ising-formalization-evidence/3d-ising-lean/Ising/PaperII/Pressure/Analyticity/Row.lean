import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Pressure.Truncation.Append
import Ising.PaperII.ClosedForms.Moments.Definitions

/-!
# Paper II, stage P2M: the substitution `y = ((1 - τ)/(1 + τ))²` and the value `y = 0`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C
(`appendices/C-series-expansions.tex`), audit entries C.02 and C.13.

* `p2M_thermal_row_field`, `p2M_thermal_row_complex`, `p2M_thermal_row` (C.02, eq:thermal-row):
  with `τ = tanh K`, `y = (1 - τ)²/(1 + τ)²` and
  `ξ₀^n B_n(y) = τ^n Σ_{k=0}^{2n} a_{n,k} (1 - τ)^{2k}/(1 + τ)^{2n+2k}`; over any field, for complex
  `K` with `cosh K ≠ 0`, and for real `K`;
* `p2M_Q_at_zero` (C.13): `Q_V(t, 0) = 1 + t^V` on the torus, because only the empty and the full
  set of minus spins have no unlike neighbours (`p2M_torus_no_boundary`).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### The high-temperature variable -/

/-- **(eq:thermal-row) over a field** in which `4 ≠ 0`: for `τ ≠ -1`, `y = ((1 - τ)/(1 + τ))²`,
`ξ₀ = (1 - y)/4` and `n ≥ 1`,
`ξ₀^n B_n(y) = τ^n Σ_{k=0}^{2n} a_{n,k} (1 - τ)^{2k}/(1 + τ)^{2n+2k}`. The proof is
`ξ₀ = τ/(1 + τ)²`. -/
theorem p2M_thermal_row_field {F : Type*} [Field F] (h4 : (4 : F) ≠ 0) (τ : F)
    (hτ : 1 + τ ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ((1 - ((1 - τ) / (1 + τ)) ^ 2) / 4) ^ n * aeval (((1 - τ) / (1 + τ)) ^ 2) (exAE_B n) =
      τ ^ n * ∑ k ∈ Finset.range (2 * n + 1),
        (exAR_arr n k : F) * ((1 - τ) ^ (2 * k) / (1 + τ) ^ (2 * n + 2 * k)) := by
  have h1 : (1 - ((1 - τ) / (1 + τ)) ^ 2) / 4 = τ / (1 + τ) ^ 2 := by
    field_simp
    ring
  rw [h1, aeval_eq_sum_range' (Nat.lt_succ_of_le (exAE_height_divisibility n hn).2), div_pow,
    div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, exAR_arr, div_pow, pow_add, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  field_simp

/-- `1 + tanh K = e^K/cosh K ≠ 0` and `((1 - tanh K)/(1 + tanh K))² = e^{-4K}`, for complex `K`
with `cosh K ≠ 0`. -/
theorem p2M_tanh_complex (K : ℂ) (hK : Complex.cosh K ≠ 0) :
    1 + Complex.tanh K ≠ 0 ∧
      ((1 - Complex.tanh K) / (1 + Complex.tanh K)) ^ 2 = Complex.exp (-4 * K) := by
  have h1 : 1 + Complex.tanh K = Complex.exp K / Complex.cosh K := by
    rw [Complex.tanh_eq_sinh_div_cosh, ← Complex.cosh_add_sinh]
    field_simp
  have h2 : 1 - Complex.tanh K = Complex.exp (-K) / Complex.cosh K := by
    rw [Complex.tanh_eq_sinh_div_cosh, ← Complex.cosh_sub_sinh]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact div_ne_zero (Complex.exp_ne_zero K) hK
  · rw [h1, h2, div_div_div_cancel_right₀ hK, ← Complex.exp_sub, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring

/-- **Audit C.02, (eq:thermal-row), complex couplings** (appendix C, l.11-18; the paper works in a
complex neighbourhood of `K = 0`). For `cosh K ≠ 0`, `τ = tanh K`, `y = e^{-4K}`,
`ξ₀ = (1 - y)/4` and `n ≥ 1`: `y = (1 - τ)²/(1 + τ)²` and
`ξ₀^n B_n(y) = τ^n Σ_{k=0}^{2n} a_{n,k} (1 - τ)^{2k}/(1 + τ)^{2n+2k}`. -/
theorem p2M_thermal_row_complex (K : ℂ) (hK : Complex.cosh K ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Complex.exp (-4 * K) = (1 - Complex.tanh K) ^ 2 / (1 + Complex.tanh K) ^ 2 ∧
    ((1 - Complex.exp (-4 * K)) / 4) ^ n * aeval (Complex.exp (-4 * K)) (exAE_B n) =
      Complex.tanh K ^ n * ∑ k ∈ Finset.range (2 * n + 1), (exAR_arr n k : ℂ) *
        ((1 - Complex.tanh K) ^ (2 * k) / (1 + Complex.tanh K) ^ (2 * n + 2 * k)) := by
  obtain ⟨h1, h2⟩ := p2M_tanh_complex K hK
  refine ⟨by rw [← h2, div_pow], ?_⟩
  rw [← h2]
  exact p2M_thermal_row_field (by norm_num) _ h1 n hn

/-- **Audit C.02, (eq:thermal-row)** (appendix C, l.14-18), real couplings. For every real `K`,
`τ = tanh K`, `y = e^{-4K}`, `ξ₀ = (1 - y)/4` and `n ≥ 1`: `y = (1 - τ)²/(1 + τ)²` and
`ξ₀^n B_n(y) = τ^n Σ_{k=0}^{2n} a_{n,k} (1 - τ)^{2k}/(1 + τ)^{2n+2k}`, `a_{n,k} = [y^k] B_n`. -/
theorem p2M_thermal_row (K : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    exAE_y K = (1 - Real.tanh K) ^ 2 / (1 + Real.tanh K) ^ 2 ∧
    exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) =
      Real.tanh K ^ n * ∑ k ∈ Finset.range (2 * n + 1), (exAR_arr n k : ℝ) *
        ((1 - Real.tanh K) ^ (2 * k) / (1 + Real.tanh K) ^ (2 * n + 2 * k)) := by
  have hc : Complex.cosh (K : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos K).ne'
  obtain ⟨h1, h2⟩ := p2M_tanh_complex K hc
  have h3 : 1 + Real.tanh K ≠ 0 := by
    rw [← Complex.ofReal_tanh] at h1
    exact_mod_cast h1
  have h4 : ((1 - Real.tanh K) / (1 + Real.tanh K)) ^ 2 = exAE_y K := by
    rw [← Complex.ofReal_tanh] at h2
    rw [exAE_y]
    exact_mod_cast h2
  refine ⟨by rw [← h4, div_pow], ?_⟩
  rw [exAE_d, ← h4]
  exact p2M_thermal_row_field (by norm_num) _ h3 n hn

/-! ### The value `y = 0` -/

/-- "Only the two configurations with no unlike neighbours contribute" (appendix C, l.61-62): a
set `S` of sites of the torus with `e(S) = 3|S|` (no bond joins `S` to its complement) is empty
or everything; conversely both have `e(S) = 3|S|`. -/
theorem p2M_torus_no_boundary (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    (exAH_torusBonds L S).card ≤ 3 * S.card ∧
      (3 * S.card - (exAH_torusBonds L S).card = 0 ↔ S = ∅ ∨ S = Finset.univ) := by
  have hcard : (S ×ˢ (Finset.univ : Finset (Fin 3))).card = 3 * S.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hle : (exAH_torusBonds L S).card ≤ 3 * S.card := by
    rw [← hcard]
    exact Finset.card_filter_le _ _
  refine ⟨hle, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : exAH_torusBonds L S = S ×ˢ Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      rw [hcard]
      omega
    have hstep : ∀ x ∈ S, ∀ i : Fin 3, x + infraUnit L i ∈ S := by
      intro x hx i
      have h1 : (x, i) ∈ exAH_torusBonds L S := by
        rw [heq]
        exact Finset.mem_product.2 ⟨hx, Finset.mem_univ i⟩
      exact (Finset.mem_filter.1 h1).2
    rcases S.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · exact Or.inl h0
    refine Or.inr (Finset.eq_univ_iff_forall.2 fun x ↦ ?_)
    have hmul : ∀ (i : Fin 3) (m : ℕ) (z : InfraSite L), z ∈ S → z + m • infraUnit L i ∈ S := by
      intro i m
      induction m with
      | zero => intro z hz; simpa using hz
      | succ m ih =>
        intro z hz
        rw [succ_nsmul, ← add_assoc]
        exact hstep _ (ih z hz) i
    have hkey : ∀ a : Fin 3 → ℕ, (∀ i, (a i : ZMod L) = x i - x₀ i) →
        x = x₀ + a 0 • infraUnit L 0 + a 1 • infraUnit L 1 + a 2 • infraUnit L 2 := by
      intro a ha
      funext j
      fin_cases j <;> simp [infraUnit, ha]
    have hx := hkey (fun i ↦ ((x - x₀) i).val) fun i ↦ by
      rw [ZMod.natCast_zmod_val, Pi.sub_apply]
    rw [hx]
    exact hmul 2 _ _ (hmul 1 _ _ (hmul 0 _ _ hx₀))
  · rcases h with rfl | rfl
    · simp
    · have h1 : exAH_torusBonds L Finset.univ = Finset.univ ×ˢ Finset.univ := by
        rw [exAH_torusBonds]
        exact Finset.filter_true_of_mem fun b _ ↦ Finset.mem_univ _
      rw [h1, hcard]
      omega

/-- **Audit C.13** (appendix C, l.61-62). At `y = 0` only the two configurations with no unlike
neighbours contribute: `Q_V(t, 0) = 1 + t^V` in `ℤ[t]`, `V = L³`, for every side `L ≥ 1`. -/
theorem p2M_Q_at_zero (L : ℕ) [NeZero L] :
    (exAH_Q L).map (evalRingHom 0) = 1 + X ^ (L ^ 3) := by
  have hcard : (Finset.univ : Finset (InfraSite L)).card = L ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hne : (∅ : Finset (InfraSite L)) ≠ Finset.univ := by
    intro h
    have h1 := congrArg Finset.card h
    rw [hcard, Finset.card_empty] at h1
    have := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) 3
    omega
  rw [exAH_Q, Polynomial.map_sum, Finset.sum_eq_add (∅ : Finset (InfraSite L)) Finset.univ hne]
  · rw [Polynomial.map_monomial, Polynomial.map_monomial,
      ((p2M_torus_no_boundary L ∅).2).2 (Or.inl rfl),
      ((p2M_torus_no_boundary L Finset.univ).2).2 (Or.inr rfl), hcard]
    simp [← X_pow_eq_monomial]
  · intro S _ hS
    have h1 : 3 * S.card - (exAH_torusBonds L S).card ≠ 0 := fun h ↦
      (((p2M_torus_no_boundary L S).2).1 h).elim hS.1 hS.2
    rw [Polynomial.map_monomial, coe_evalRingHom, eval_pow, eval_X, zero_pow h1,
      monomial_zero_right]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

end Ising3D
