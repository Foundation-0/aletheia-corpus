import Ising.Shared.DifferentialEquations.Chudnovsky.KeyLemma
import Ising.Shared.DifferentialEquations.Chudnovsky.OrderBound

/-!
# Chudnovsky's theorem over `ℚ`: the zero estimate

`chud_zero_estimate`: for `M` larger than a constant depending only on `(T, B, f)`, every
type-II Padé approximant `(Q, P)` of `f` with `Q ≠ 0`, `natDegree Q ≤ N` and order `N + M` has
`det (Y^{0,P}_0 | … | Y^{0,P}_{n-1}) ≠ 0`. Assembled from the key lemma `chud_key_lemma` and the
bound on orders `chud_order_bound`.
-/

open Polynomial Matrix

namespace Ising3D

/-- If `Q ≠ 0` has degree at most `N` and `X^(N+M)` divides `Q g`, then `X^M` divides `g`. -/
theorem chud_X_pow_dvd_of_smul {Q : ℚ[X]} (hQ : Q ≠ 0) {N M : ℕ} (hN : Q.natDegree ≤ N)
    {g : PowerSeries ℚ} (h : (PowerSeries.X : PowerSeries ℚ) ^ (N + M) ∣ Q • g) :
    (PowerSeries.X : PowerSeries ℚ) ^ M ∣ g := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  have h1 : ((N + M : ℕ) : ℕ∞) ≤ (Q • g).order := PowerSeries.nat_le_order _ _ h
  rw [chud_smul_eq_coe_mul, PowerSeries.order_mul] at h1
  have h2 : (Q : PowerSeries ℚ).order ≤ (N : ℕ∞) := by
    refine (PowerSeries.order_le Q.natDegree ?_).trans (by exact_mod_cast hN)
    rw [Polynomial.coeff_coe]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  have h3 : ((M : ℕ) : ℕ∞) ≤ g.order := by
    have h4 : ((N : ℕ) : ℕ∞) + (M : ℕ∞) ≤ (N : ℕ∞) + g.order := by
      calc ((N : ℕ) : ℕ∞) + (M : ℕ∞) = ((N + M : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (Q : PowerSeries ℚ).order + g.order := h1
        _ ≤ (N : ℕ∞) + g.order := by gcongr
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top N)).mp h4
  intro m hm
  exact PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (by exact_mod_cast hm) h3)

/-- **Zero estimate (A9).** Let `T ≠ 0`, `B ∈ M_n(ℚ[X])`, and let `f ∈ ℚ⟦X⟧^n` be linearly
independent over `ℚ[X]`. There is `c`, depending only on `(T, B, f)`, such that for all `N`,
`M > c`, all `Q ≠ 0` with `natDegree Q ≤ N` and all `P` with `X^(N+M) ∣ Q f_i - P_i`:
`det (Y^{0,P}_0 | … | Y^{0,P}_{n-1}) ≠ 0`. -/
theorem chud_zero_estimate {n : ℕ} (T : ℚ[X]) (hT : T ≠ 0) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (f : Fin n → PowerSeries ℚ)
    (hind : ∀ l : Fin n → ℚ[X], ∑ i, l i • f i = 0 → l = 0) :
    ∃ c : ℕ, ∀ N M : ℕ, c < M → ∀ (Q : ℚ[X]) (P : Fin n → ℚ[X]), Q ≠ 0 → Q.natDegree ≤ N →
      ChudPade f (N + M) Q P → (chudYmat T B P).det ≠ 0 := by
  obtain ⟨c0, hc0⟩ := chud_key_lemma T hT B
  obtain ⟨c1, hc1⟩ := chud_order_bound f c0
  refine ⟨c1, fun N M hM Q P hQ hQN hP hdet ↦ ?_⟩
  obtain ⟨l, hl0, hldeg, hlP⟩ := hc0 P hdet
  have hg : ∑ i, l i • f i ≠ 0 := fun h ↦ hl0 (hind l h)
  refine hc1 l hldeg hg ?_
  have hlP' : ∑ i, (l i : PowerSeries ℚ) * (P i : PowerSeries ℚ) = 0 := by
    have := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hlP
    simpa only [map_sum, map_mul, map_zero, Polynomial.coeToPowerSeries.ringHom_apply]
      using this
  have h1 : (PowerSeries.X : PowerSeries ℚ) ^ (N + M) ∣ Q • ∑ i, l i • f i := by
    have h2 : Q • ∑ i, l i • f i = ∑ i, l i • (Q • f i - (P i : PowerSeries ℚ)) := by
      simp only [chud_smul_eq_coe_mul, mul_sub, Finset.sum_sub_distrib, hlP', sub_zero,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2]
    exact Finset.dvd_sum fun i _ ↦ Dvd.dvd.mul_left (hP i) _
  exact (pow_dvd_pow _ (by omega)).trans (chud_X_pow_dvd_of_smul hQ hQN h1)

end Ising3D
