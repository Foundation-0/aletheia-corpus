import Ising.Shared.LowTemperature.Expansion.Quad
import Ising.Shared.Anisotropic.DifferentialEquations.Core

/-!
# The low-temperature obstruction: the degree count (`LT-DEGREE-CONTRADICTION`, step 4)

A two-variable series `F(q, u)` is `(M, c)`-bounded (`lowTD_Bd M c F`) if every monomial
`q^a u^m` of `F` has `a ≤ c + Σ_j d(l_j)` for some list `l` with entries at most `M` and
`Σ_j l_j ≤ m`. This class contains the polynomials in `q, u` of `q`-degree at most `c`
(with `l = []`) and the jets `δ^i H_N` of the truncation `H_N = Σ_{n < N} b_n uⁿ` of a series
with `deg_q b_n ≤ d(n)` (with `M = N - 1`, `l = [n]`), and it is closed under sums and products
(concatenate the lists). Hence `P(δ⁰ H_N, δ¹ H_N, …)` is `(N - 1, B)`-bounded when the
coefficients of `P` have `q`-degree at most `B`, and the capped convexity `lowT_quad_capped`
(with `M = N - 1`, `R = h + 1`) bounds the `q`-degree of its `u^{N+h}`-coefficient by
`B + d(N - 1) + d(h + 1)`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The exponent of `q^a u^m` in the coordinates used by `uLayer`. -/
theorem lowTD_mono_eq (a m : ℕ) : lowT_mono a m = Finsupp.equivFunOnFinite.symm ![a, m] := by
  ext i
  fin_cases i <;> simp [lowT_mono]

/-- The coefficient of `q^a` in the `m`-th `u`-layer is the coefficient of `q^a u^m`. -/
theorem lowTD_coeff_uLayer (a m : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    PowerSeries.coeff a (uLayer m F) = MvPowerSeries.coeff (lowT_mono a m) F := by
  rw [coeff_uLayer, lowTD_mono_eq]

/-- Multiplying a series in `q` by `n^i` multiplies each coefficient by `n^i`. -/
theorem lowTD_coeff_natCast_pow_mul (a n i : ℕ) (s : ℂ⟦X⟧) :
    PowerSeries.coeff a ((n : ℂ⟦X⟧) ^ i * s) = (n : ℂ) ^ i * PowerSeries.coeff a s := by
  rw [← map_natCast (PowerSeries.C (R := ℂ)), ← map_pow, PowerSeries.coeff_C_mul]

/-- `F(q, u)` is `(M, c)`-bounded: for every monomial `q^a u^m` of `F` there is a list `l` with
entries at most `M`, `Σ_j l_j ≤ m` and `a ≤ c + Σ_j d(l_j)`. -/
def lowTD_Bd (M c : ℕ) (F : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ a m : ℕ, PowerSeries.coeff a (uLayer m F) ≠ 0 →
    ∃ l : List ℕ, (∀ x ∈ l, x ≤ M) ∧ l.sum ≤ m ∧ a ≤ c + (l.map lowT_d).sum

/-- The zero series is bounded. -/
theorem lowTD_Bd_zero (M c : ℕ) : lowTD_Bd M c 0 := by
  intro a m h
  simp at h

/-- Boundedness is monotone in the constant `c`. -/
theorem lowTD_Bd_mono {M c c' : ℕ} {F : MvPowerSeries (Fin 2) ℂ} (hc : c ≤ c')
    (hF : lowTD_Bd M c F) : lowTD_Bd M c' F := by
  intro a m h
  obtain ⟨l, hl, hs, ha⟩ := hF a m h
  exact ⟨l, hl, hs, by omega⟩

/-- Bounded series are closed under addition. -/
theorem lowTD_Bd_add {M c : ℕ} {F F' : MvPowerSeries (Fin 2) ℂ} (hF : lowTD_Bd M c F)
    (hF' : lowTD_Bd M c F') : lowTD_Bd M c (F + F') := by
  intro a m h
  rw [map_add, map_add] at h
  by_cases h1 : PowerSeries.coeff a (uLayer m F) = 0
  · rw [h1, zero_add] at h
    exact hF' a m h
  · exact hF a m h1

/-- Bounded series are closed under finite sums. -/
theorem lowTD_Bd_sum {ι : Type*} (s : Finset ι) {M c : ℕ} (F : ι → MvPowerSeries (Fin 2) ℂ)
    (hF : ∀ i ∈ s, lowTD_Bd M c (F i)) : lowTD_Bd M c (∑ i ∈ s, F i) :=
  Finset.sum_induction F (lowTD_Bd M c) (fun _ _ ↦ lowTD_Bd_add) (lowTD_Bd_zero M c) hF

/-- Products of bounded series are bounded, with the constants added: concatenate the lists. -/
theorem lowTD_Bd_mul {M c c' : ℕ} {F F' : MvPowerSeries (Fin 2) ℂ} (hF : lowTD_Bd M c F)
    (hF' : lowTD_Bd M c' F') : lowTD_Bd M (c + c') (F * F') := by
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
  · rw [List.map_append, List.sum_append]
    omega

/-- The constant series `1` is `(M, 0)`-bounded. -/
theorem lowTD_Bd_one (M : ℕ) : lowTD_Bd M 0 1 := by
  intro a m h
  refine ⟨[], by simp, by simp, ?_⟩
  rw [lowTD_coeff_uLayer, MvPowerSeries.coeff_one] at h
  split_ifs at h with h0
  · have := DFunLike.congr_fun h0 0
    simp [lowT_mono] at this
    simp [this]
  · exact absurd rfl h

/-- Finite products of `(M, 0)`-bounded series are `(M, 0)`-bounded. -/
theorem lowTD_Bd_prod {ι : Type*} (s : Finset ι) {M : ℕ} (F : ι → MvPowerSeries (Fin 2) ℂ)
    (hF : ∀ i ∈ s, lowTD_Bd M 0 (F i)) : lowTD_Bd M 0 (∏ i ∈ s, F i) :=
  Finset.prod_induction F (lowTD_Bd M 0) (fun _ _ ha hb ↦ by simpa using lowTD_Bd_mul ha hb)
    (lowTD_Bd_one M) hF

/-- Powers of an `(M, 0)`-bounded series are `(M, 0)`-bounded. -/
theorem lowTD_Bd_pow {M : ℕ} {F : MvPowerSeries (Fin 2) ℂ} (hF : lowTD_Bd M 0 F) (k : ℕ) :
    lowTD_Bd M 0 (F ^ k) := by
  induction k with
  | zero => simpa using lowTD_Bd_one M
  | succ k ih => simpa [pow_succ] using lowTD_Bd_mul ih hF

/-- The coefficients of `Q ∈ ℂ[q, u][y_0, y_1, …]` have `q`-degree at most `B`. -/
def lowTD_CoeffBd (B : ℕ) (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) : Prop :=
  ∀ v, ∀ e ∈ (Q.coeff v).support, e 0 ≤ B

/-- Every polynomial has a bound for the `q`-degrees of its coefficients. -/
theorem lowTD_exists_coeffBd (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) :
    ∃ B, lowTD_CoeffBd B Q := by
  classical
  refine ⟨Q.support.sup fun v ↦ (Q.coeff v).support.sup fun e ↦ e 0, fun v e he ↦ ?_⟩
  have hv : v ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0] at he
    simp at he
  exact le_trans (Finset.le_sup (f := fun e : Fin 2 →₀ ℕ ↦ e 0) he)
    (Finset.le_sup (f := fun v ↦ (Q.coeff v).support.sup fun e : Fin 2 →₀ ℕ ↦ e 0) hv)

/-- A polynomial in `q, u` of `q`-degree at most `B` is `(M, B)`-bounded. -/
theorem lowTD_Bd_algebraMap (M B : ℕ) (c : MvPolynomial (Fin 2) ℂ)
    (hc : ∀ e ∈ c.support, e 0 ≤ B) :
    lowTD_Bd M B (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ) c) := by
  intro a m h
  refine ⟨[], by simp, by simp, ?_⟩
  rw [lowTD_coeff_uLayer, MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
    MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coeff_coe] at h
  have := hc _ (MvPolynomial.mem_support_iff.mpr h)
  simp only [lowT_mono, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
  simp only [List.map_nil, List.sum_nil, add_zero]
  have h10 : (Finsupp.single (1 : Fin 2) m) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  omega

/-- Evaluating a polynomial with coefficients of `q`-degree at most `B` at `(M, 0)`-bounded
series gives an `(M, B)`-bounded series. -/
theorem lowTD_Bd_aeval {M B : ℕ} (x : ℕ → MvPowerSeries (Fin 2) ℂ) (hx : ∀ i, lowTD_Bd M 0 (x i))
    (Q : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) (hQ : lowTD_CoeffBd B Q) :
    lowTD_Bd M B (MvPolynomial.aeval x Q) := by
  rw [Q.as_sum, map_sum]
  refine lowTD_Bd_sum _ _ fun v _ ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  have h := lowTD_Bd_mul (lowTD_Bd_algebraMap M B (Q.coeff v) (hQ v))
    (lowTD_Bd_prod v.support (fun i ↦ x i ^ v i) fun i _ ↦ lowTD_Bd_pow (hx i) (v i))
  rw [add_zero] at h
  exact h

/-- The jets `δ^i H_N` of the truncation `H_N = Σ_{n < N} b_n uⁿ` of a series with
`deg_q b_n ≤ d(n)` are `(N - 1, 0)`-bounded. -/
theorem lowTD_Bd_trunc_jet (G : MvPowerSeries (Fin 2) ℂ)
    (hvan : ∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) G ≠ 0 → 2 ≤ m ∧ a ≤ lowT_d m)
    (N i : ℕ) : lowTD_Bd (N - 1) 0 (mixedJet (uTrunc N G) i 0) := by
  intro a m h
  rw [uLayer_mixedJet, uLayer_uTrunc, lowTD_coeff_natCast_pow_mul] at h
  have h' := right_ne_zero_of_mul h
  by_cases hm : m < N
  · simp only [hm, ↓reduceIte] at h'
    rw [iterDeriv, Function.iterate_zero, id, lowTD_coeff_uLayer] at h'
    have ha := (hvan a m h').2
    exact ⟨[m], by simp; omega, by simp, by simpa using ha⟩
  · simp only [hm, ↓reduceIte] at h'
    rw [iterDeriv, Function.iterate_zero, id, map_zero] at h'
    exact absurd rfl h'

/-- **Capped degree count.** If `F` is `(M, c)`-bounded, `R ≤ M` and `m ≤ M + R`, then the
`u^m`-coefficient of `F` has `q`-degree at most `c + d(M) + d(R)`. -/
theorem lowTD_coeff_eq_zero_of_Bd {M c : ℕ} {F : MvPowerSeries (Fin 2) ℂ} (hF : lowTD_Bd M c F)
    {R m : ℕ} (hR : R ≤ M) (hm : m ≤ M + R) {a : ℕ} (ha : c + lowT_d M + lowT_d R < a) :
    PowerSeries.coeff a (uLayer m F) = 0 := by
  by_contra hne
  obtain ⟨l, hl, hs, hal⟩ := hF a m hne
  have := lowT_quad_capped M R hR l hl (by omega)
  omega

end Ising3D
