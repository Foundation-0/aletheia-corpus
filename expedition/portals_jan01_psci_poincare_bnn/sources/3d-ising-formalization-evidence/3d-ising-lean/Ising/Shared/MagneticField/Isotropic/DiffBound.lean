import Ising.Shared.LowTemperature.DifferentialEquations.Bound

/-!
# The differential lemma in gap form: the degree count

Let `φ : ℕ → ℝ`. A two-variable series `F(q, u)` is `(φ, N, R)`-bounded (`isoFldD_Bd φ N R F`)
if every monomial `q^a u^m` of `F` has `a ≤ R + Σ_j φ(l_j)` for some list `l` with entries
`l_j < N` and `Σ_j l_j ≤ m`. This class contains the polynomials in `q, u` of `q`-degree at most
`R` (with `l = []`) and the jets `δ^i H_N` of the truncation `H_N = Σ_{n < N} b_n uⁿ` of a series
with `deg_q b_n ≤ φ(n)` (with `R = 0`, `l = [n]`), and it is closed under sums and products
(add the constants, concatenate the lists). Hence `P(δ⁰ H_N, δ¹ H_N, …)` is `(φ, N, B)`-bounded
when the coefficients of `P` have `q`-degree at most `B` (`isoFldD_Bd_aeval`).

This is `lowTD_Bd` of `LowTDiffBound` with the degree function `⌊m²/4⌋` replaced by `φ`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- `F(q, u)` is `(φ, N, R)`-bounded: for every monomial `q^a u^m` of `F` there is a list `l`
with entries `l_j < N`, `Σ_j l_j ≤ m` and `a ≤ R + Σ_j φ(l_j)`. -/
def isoFldD_Bd (φ : ℕ → ℝ) (N : ℕ) (R : ℝ) (F : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ a m : ℕ, PowerSeries.coeff a (uLayer m F) ≠ 0 →
    ∃ l : List ℕ, (∀ x ∈ l, x < N) ∧ l.sum ≤ m ∧ (a : ℝ) ≤ R + (l.map φ).sum

/-- The zero series is bounded. -/
theorem isoFldD_Bd_zero (φ : ℕ → ℝ) (N : ℕ) (R : ℝ) : isoFldD_Bd φ N R 0 := by
  intro a m h
  simp at h

/-- Bounded series are closed under addition. -/
theorem isoFldD_Bd_add {φ : ℕ → ℝ} {N : ℕ} {R : ℝ} {F F' : MvPowerSeries (Fin 2) ℂ}
    (hF : isoFldD_Bd φ N R F) (hF' : isoFldD_Bd φ N R F') : isoFldD_Bd φ N R (F + F') := by
  intro a m h
  rw [map_add, map_add] at h
  by_cases h1 : PowerSeries.coeff a (uLayer m F) = 0
  · rw [h1, zero_add] at h
    exact hF' a m h
  · exact hF a m h1

/-- Bounded series are closed under finite sums. -/
theorem isoFldD_Bd_sum {ι : Type*} (s : Finset ι) {φ : ℕ → ℝ} {N : ℕ} {R : ℝ}
    (F : ι → MvPowerSeries (Fin 2) ℂ) (hF : ∀ i ∈ s, isoFldD_Bd φ N R (F i)) :
    isoFldD_Bd φ N R (∑ i ∈ s, F i) :=
  Finset.sum_induction F (isoFldD_Bd φ N R) (fun _ _ ↦ isoFldD_Bd_add) (isoFldD_Bd_zero φ N R)
    hF

/-- Products of bounded series are bounded, with the constants added: concatenate the lists. -/
theorem isoFldD_Bd_mul {φ : ℕ → ℝ} {N : ℕ} {R R' : ℝ} {F F' : MvPowerSeries (Fin 2) ℂ}
    (hF : isoFldD_Bd φ N R F) (hF' : isoFldD_Bd φ N R' F') :
    isoFldD_Bd φ N (R + R') (F * F') := by
  intro a m h
  rw [uLayer_mul, map_sum] at h
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [PowerSeries.coeff_mul] at hp0
  obtain ⟨e, he, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp he
  obtain ⟨l₁, hl₁, hs₁, ha₁⟩ := hF e.1 p.1 (left_ne_zero_of_mul he0)
  obtain ⟨l₂, hl₂, hs₂, ha₂⟩ := hF' e.2 p.2 (right_ne_zero_of_mul he0)
  refine ⟨l₁ ++ l₂, fun x hx ↦ ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hl₁ x hx
    · exact hl₂ x hx
  · rw [List.sum_append]
    omega
  · rw [List.map_append, List.sum_append, ← he]
    push_cast
    linarith

/-- The constant series `1` is `(φ, N, 0)`-bounded. -/
theorem isoFldD_Bd_one (φ : ℕ → ℝ) (N : ℕ) : isoFldD_Bd φ N 0 1 := by
  intro a m h
  refine ⟨[], by simp, by simp, ?_⟩
  rw [lowTD_coeff_uLayer, MvPowerSeries.coeff_one] at h
  split_ifs at h with h0
  · have := DFunLike.congr_fun h0 0
    simp [lowT_mono] at this
    simp [this]
  · exact absurd rfl h

/-- Finite products of `(φ, N, 0)`-bounded series are `(φ, N, 0)`-bounded. -/
theorem isoFldD_Bd_prod {ι : Type*} (s : Finset ι) {φ : ℕ → ℝ} {N : ℕ}
    (F : ι → MvPowerSeries (Fin 2) ℂ) (hF : ∀ i ∈ s, isoFldD_Bd φ N 0 (F i)) :
    isoFldD_Bd φ N 0 (∏ i ∈ s, F i) :=
  Finset.prod_induction F (isoFldD_Bd φ N 0)
    (fun _ _ ha hb ↦ by simpa using isoFldD_Bd_mul ha hb) (isoFldD_Bd_one φ N) hF

/-- Powers of a `(φ, N, 0)`-bounded series are `(φ, N, 0)`-bounded. -/
theorem isoFldD_Bd_pow {φ : ℕ → ℝ} {N : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hF : isoFldD_Bd φ N 0 F) (k : ℕ) : isoFldD_Bd φ N 0 (F ^ k) := by
  induction k with
  | zero => simpa using isoFldD_Bd_one φ N
  | succ k ih => simpa [pow_succ] using isoFldD_Bd_mul ih hF

/-- A polynomial in `q, u` of `q`-degree at most `B` is `(φ, N, B)`-bounded. -/
theorem isoFldD_Bd_algebraMap (φ : ℕ → ℝ) (N B : ℕ) (c : MvPolynomial (Fin 2) ℂ)
    (hc : ∀ e ∈ c.support, e 0 ≤ B) :
    isoFldD_Bd φ N B (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ) c) := by
  intro a m h
  refine ⟨[], by simp, by simp, ?_⟩
  rw [lowTD_coeff_uLayer, MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
    MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coeff_coe] at h
  have := hc _ (MvPolynomial.mem_support_iff.mpr h)
  simp only [lowT_mono, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
  simp only [List.map_nil, List.sum_nil, add_zero]
  have h10 : (Finsupp.single (1 : Fin 2) m) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  exact_mod_cast (show a ≤ B by omega)

/-- Evaluating a polynomial with coefficients of `q`-degree at most `B` at `(φ, N, 0)`-bounded
series gives a `(φ, N, B)`-bounded series. -/
theorem isoFldD_Bd_aeval {φ : ℕ → ℝ} {N B : ℕ} (x : ℕ → MvPowerSeries (Fin 2) ℂ)
    (hx : ∀ i, isoFldD_Bd φ N 0 (x i)) (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ))
    (hQ : lowTD_CoeffBd B Q) : isoFldD_Bd φ N B (MvPolynomial.aeval x Q) := by
  rw [Q.as_sum, map_sum]
  refine isoFldD_Bd_sum _ _ fun v _ ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  have h := isoFldD_Bd_mul (isoFldD_Bd_algebraMap φ N B (Q.coeff v) (hQ v))
    (isoFldD_Bd_prod v.support (fun i ↦ x i ^ v i) fun i _ ↦ isoFldD_Bd_pow (hx i) (v i))
  rw [add_zero] at h
  exact h

/-- The jets `δ^i H_N` of the truncation `H_N = Σ_{n < N} b_n uⁿ` of a series with
`deg_q b_n ≤ φ(n)` are `(φ, N, 0)`-bounded. -/
theorem isoFldD_Bd_trunc_jet (G : MvPowerSeries (Fin 2) ℂ) (φ : ℕ → ℝ)
    (hφ : ∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) G ≠ 0 → (a : ℝ) ≤ φ m)
    (N i : ℕ) : isoFldD_Bd φ N 0 (mixedJet (uTrunc N G) i 0) := by
  intro a m h
  rw [uLayer_mixedJet, uLayer_uTrunc, lowTD_coeff_natCast_pow_mul] at h
  have h' := right_ne_zero_of_mul h
  by_cases hm : m < N
  · simp only [hm, ↓reduceIte] at h'
    rw [iterDeriv, Function.iterate_zero, id, lowTD_coeff_uLayer] at h'
    have ha := hφ a m h'
    exact ⟨[m], by simpa using hm, by simp, by simpa using ha⟩
  · simp only [hm, ↓reduceIte] at h'
    rw [iterDeriv, Function.iterate_zero, id, map_zero] at h'
    exact absurd rfl h'

end Ising3D
