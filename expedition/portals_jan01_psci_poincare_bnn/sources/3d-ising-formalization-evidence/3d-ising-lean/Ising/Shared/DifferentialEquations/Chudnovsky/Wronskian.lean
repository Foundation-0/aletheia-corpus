import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: the Wronskian lemma in `ℚ⟦X⟧`

* `chud_wronskian_pair` — `λ μ' = λ' μ` with `λ ≠ 0` forces `μ ∈ ℚ λ`;
* `chud_wronskian_dependent` — if some nonzero vector `λ` of power series kills the columns of
  the Wronskian matrix of `ψ_1, …, ψ_n ∈ ℚ⟦X⟧`, then the `ψ_i` are linearly dependent over `ℚ`.
-/

open Polynomial

namespace Ising3D

/-- Coefficients of the Euler derivative `X f'`. -/
theorem chud_coeff_X_mul_derivative (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative f) =
      k * PowerSeries.coeff k f := by
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- A nonzero power series has a least nonzero coefficient. -/
theorem chud_exists_least_coeff {f : PowerSeries ℚ} (hf : f ≠ 0) :
    ∃ a, PowerSeries.coeff a f ≠ 0 ∧ ∀ k < a, PowerSeries.coeff k f = 0 := by
  classical
  have hex : ∃ k, PowerSeries.coeff k f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (PowerSeries.ext hc)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ by simpa using Nat.find_min hex hk⟩

/-- If `f` vanishes below `a` and `g` below `b`, the coefficient of `X^(a+b)` in `f * (w g)`,
for a coefficientwise weight, only sees the pair `(a, b)`. -/
theorem chud_coeff_mul_of_least {f g : PowerSeries ℚ} {a b : ℕ}
    (hf : ∀ k < a, PowerSeries.coeff k f = 0) (hg : ∀ k < b, PowerSeries.coeff k g = 0) :
    PowerSeries.coeff (a + b) (f * g) = PowerSeries.coeff a f * PowerSeries.coeff b g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = a + b := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : i < a
    · rw [hf i hi, zero_mul]
    · have hj : j < b := by
        by_contra hj
        exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
      rw [hg j hj, mul_zero]
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
      (rfl : (a, b).1 + (a, b).2 = a + b)) hnot

/-- **Two-function Wronskian lemma (A9.2).** If `λ, μ ∈ ℚ⟦X⟧`, `λ ≠ 0` and `λ μ' = λ' μ`, then
`μ = c λ` for some `c ∈ ℚ`.
Proof: with `a := ord λ`, `c := coeff_a μ / coeff_a λ`, `ν := μ - c λ` one has
`λ ν' = λ' ν` and `coeff_a ν = 0`; if `ν ≠ 0` with `b := ord ν ≠ a`, the coefficient of
`X^(a+b-1)` in `λ ν' - λ' ν` is `(b - a) coeff_a λ · coeff_b ν ≠ 0`. -/
theorem chud_wronskian_pair (lam mu : PowerSeries ℚ) (hlam : lam ≠ 0)
    (h : lam * PowerSeries.derivative mu = PowerSeries.derivative lam * mu) :
    ∃ c : ℚ, mu = c • lam := by
  obtain ⟨a, ha, hamin⟩ := chud_exists_least_coeff hlam
  refine ⟨PowerSeries.coeff a mu / PowerSeries.coeff a lam, ?_⟩
  by_contra hne
  have hν : mu - (PowerSeries.coeff a mu / PowerSeries.coeff a lam) • lam ≠ 0 :=
    fun h0 ↦ hne (sub_eq_zero.mp h0)
  obtain ⟨b, hb, hbmin⟩ := chud_exists_least_coeff hν
  have hab : b ≠ a := by
    rintro rfl
    apply hb
    rw [map_sub, PowerSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]
  set ν := mu - (PowerSeries.coeff a mu / PowerSeries.coeff a lam) • lam with hνdef
  have hrel : lam * (PowerSeries.X * PowerSeries.derivative ν) =
      (PowerSeries.X * PowerSeries.derivative lam) * ν := by
    have hd : PowerSeries.derivative ν = PowerSeries.derivative mu -
        (PowerSeries.coeff a mu / PowerSeries.coeff a lam) • PowerSeries.derivative lam := by
      rw [hνdef, map_sub, Derivation.map_smul]
    rw [hd, hνdef]
    simp only [PowerSeries.smul_eq_C_mul]
    linear_combination (PowerSeries.X : PowerSeries ℚ) * h
  have h1 := congrArg (PowerSeries.coeff (a + b)) hrel
  have hXl : ∀ k < a, PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative lam) = 0 :=
    fun k hk ↦ by rw [chud_coeff_X_mul_derivative, hamin k hk, mul_zero]
  have hXν : ∀ k < b, PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ν) = 0 :=
    fun k hk ↦ by rw [chud_coeff_X_mul_derivative, hbmin k hk, mul_zero]
  rw [chud_coeff_mul_of_least hamin hXν, chud_coeff_mul_of_least hXl hbmin,
    chud_coeff_X_mul_derivative, chud_coeff_X_mul_derivative] at h1
  have h2 : ((b : ℚ) - a) * (PowerSeries.coeff a lam * PowerSeries.coeff b ν) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hab (by exact_mod_cast sub_eq_zero.mp h3)
  · exact mul_ne_zero ha hb h3

/-- Finset version of the Wronskian lemma: a nonzero vector `λ` of power series killing the
first `|s|` derivatives of the family `ψ` over `s` yields a nonzero rational relation over `s`. -/
theorem chud_wronskian_finset {ι : Type*} [DecidableEq ι] (ψ : ι → PowerSeries ℚ) (k : ℕ) :
    ∀ (s : Finset ι), s.card = k → ∀ lam : ι → PowerSeries ℚ, (∃ i ∈ s, lam i ≠ 0) →
      (∀ j < k, ∑ i ∈ s,
        lam i * (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] (ψ i) = 0) →
      ∃ c : ι → ℚ, (∃ i ∈ s, c i ≠ 0) ∧ ∑ i ∈ s, c i • ψ i = 0 := by
  induction k with
  | zero =>
    rintro s hs lam ⟨i, hi, -⟩ -
    rw [Finset.card_eq_zero] at hs
    rw [hs] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ k ih =>
    rintro s hs lam ⟨p, hp, hlp⟩ h
    have hsum : ∀ j < k, ∑ i ∈ s,
        (lam p * PowerSeries.derivative (lam i) - lam i * PowerSeries.derivative (lam p)) *
          (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] (ψ i) = 0 := by
      intro j hj
      have h0 := h j (by omega)
      have h1 := h (j + 1) (by omega)
      have hd := congrArg PowerSeries.derivative h0
      rw [map_sum, map_zero] at hd
      simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at hd
      simp only [chud_iterate_derivative_succ] at h1
      rw [h1, zero_add] at hd
      calc ∑ i ∈ s, (lam p * PowerSeries.derivative (lam i) -
              lam i * PowerSeries.derivative (lam p)) *
              (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] (ψ i)
          = lam p * ∑ i ∈ s, (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] (ψ i) *
                PowerSeries.derivative (lam i) -
              PowerSeries.derivative (lam p) * ∑ i ∈ s,
                lam i * (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] (ψ i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hd, h0, mul_zero, mul_zero, sub_zero]
    by_cases hcase : ∃ i ∈ s.erase p,
        lam p * PowerSeries.derivative (lam i) - lam i * PowerSeries.derivative (lam p) ≠ 0
    · have hcard : (s.erase p).card = k := by
        rw [Finset.card_erase_of_mem hp, hs]
        rfl
      obtain ⟨c, ⟨i, hi, hci⟩, hc⟩ := ih (s.erase p) hcard
        (fun i ↦ lam p * PowerSeries.derivative (lam i) - lam i * PowerSeries.derivative (lam p))
        hcase (fun j hj ↦ by
          rw [Finset.sum_erase _ (by rw [mul_comm (lam p), sub_self, zero_mul])]
          exact hsum j hj)
      refine ⟨Function.update c p 0, ⟨i, Finset.mem_of_mem_erase hi, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        exact hci
      · rw [← Finset.sum_erase s (a := p) (by rw [Function.update_self, zero_smul]), ← hc]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · push Not at hcase
      have hall : ∀ i ∈ s, ∃ c : ℚ, lam i = c • lam p := by
        intro i hi
        refine chud_wronskian_pair (lam p) (lam i) hlp ?_
        by_cases hip : i = p
        · rw [hip, mul_comm]
        · have := hcase i (Finset.mem_erase.mpr ⟨hip, hi⟩)
          rw [mul_comm (PowerSeries.derivative (lam p))]
          exact sub_eq_zero.mp this
      choose! c hc using hall
      refine ⟨c, ⟨p, hp, ?_⟩, ?_⟩
      · intro h0
        apply hlp
        have := hc p hp
        rwa [h0, zero_smul] at this
      · have h0 := h 0 (Nat.succ_pos k)
        simp only [Function.iterate_zero, id_eq] at h0
        have h2 : lam p * ∑ i ∈ s, c i • ψ i = 0 := by
          rw [Finset.mul_sum, ← h0]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [hc i hi, smul_mul_assoc, mul_smul_comm]
        exact (mul_eq_zero.mp h2).resolve_left hlp

/-- **Wronskian lemma (A9.3).** Let `ψ, λ : Fin n → ℚ⟦X⟧` with `λ ≠ 0` and
`Σ_i λ_i ψ_i^{(j)} = 0` for all `j < n`. Then there is `c : Fin n → ℚ`, `c ≠ 0`, with
`Σ_i c_i ψ_i = 0`.
Proof: prove the version for a finite subset `s` of the index set (`λ` supported on `s`,
`j < |s|`, conclusion with `c` supported on `s`) by induction on `|s|`: pick `p ∈ s` with
`λ_p ≠ 0` and put `μ_i := λ_p λ_i' - λ_i λ_p'`; then `μ_p = 0` and `Σ_i μ_i ψ_i^{(j)} = 0` for
`j < |s| - 1`. If `μ ≠ 0` use the induction hypothesis on `s.erase p`; if `μ = 0`,
`chud_wronskian_pair` gives `λ_i = c_i λ_p` and the equation `j = 0` gives `Σ c_i ψ_i = 0`. -/
theorem chud_wronskian_dependent {n : ℕ} (ψ lam : Fin n → PowerSeries ℚ) (hlam : lam ≠ 0)
    (h : ∀ j < n, ∑ i, lam i * (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j] (ψ i) = 0) :
    ∃ c : Fin n → ℚ, c ≠ 0 ∧ ∑ i, c i • ψ i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hlam
  obtain ⟨c, ⟨i', -, hc0⟩, hc⟩ := chud_wronskian_finset ψ n Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]) lam ⟨i, Finset.mem_univ i, hi⟩ h
  exact ⟨c, fun h0 ↦ hc0 (by rw [h0, Pi.zero_apply]), hc⟩

end Ising3D
