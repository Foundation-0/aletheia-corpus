import Ising.PaperI.Anisotropic.Transfer.Degree

/-!
# Degree bounds along paths of generator transitions (audit entry DE2, per-path form)

`manuscript/ising_obstructions_combined.tex`, l.620-632: "any resonant generator transition with
`Δk = r h ≠ 0` flips at least `2r|h|` sites and therefore has degree at least
`2r|h| - 1 ≥ m|h|`. Summing this lower bound along any path from the empty state to a state with
`k = t r` yields a total degree of at least `t m`, and the same bound holds along the reverse
path. In particular, reaching a nonempty resonant endpoint requires degree at least `m`, whereas
an endpoint with `k ≥ 2r` requires degree at least `2m`."

The library (`CombQADegree.lean`) states this for nonzero coefficients of `W^n` and `exp W`.
Here it is stated per path, as written. Setting: `W` is graded, resonant and connected
(`combAN_GRC r W`), `W S' S` is the entry from `S` to `S'`, `k(S) = |S| / 2`, `m = 2r - 1`. A
path of `n` generator transitions is a sequence of states `S 0, …, S n` together with
multidegrees `ν 0, …, ν (n - 1)` such that the coefficient of `c^{ν i}` in the entry of `W` from
`S i` to `S (i + 1)` does not vanish; its total degree is `Σ_i |ν i|`.

* `combQ2A_path_resonant`: the endpoint of a path is resonant with its starting state.
* `combQ2A_path_degree`: if `k(S n) - k(S 0) = r t` then the total degree is at least `m|t|`.
* `combQ2A_path_from_vac`, `combQ2A_path_to_vac`: from or to the empty state, with the other end
  at `k = t r`, the total degree is at least `t m`.
* `combQ2A_path_endpoint`: a path from (or to) the empty state with a non-empty other end has
  total degree at least `m`, and at least `2m` if the other end has `k ≥ 2r`. No resonance
  hypothesis: the other end is automatically resonant with the empty state.
* `combQ2A_path_endpoint_coeff`: the corresponding statement for the coefficients of the
  truncated exponential, without resonance hypothesis (`combQ2A_path_pow_resonant`).

No hypothesis `1 ≤ r` is needed: for `r = 0` all the bounds are trivial since `m = 0` in `ℕ`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {Ω : Finset Site}

/-- **DE2** (l.628-630). Every state reached along a path of generator transitions of a
resonant matrix `W` is resonant with the starting state: `k(S n) ≡ k(S 0) mod r`. -/
theorem combQ2A_path_resonant {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {n : ℕ}
    (S : Fin (n + 1) → combA_State Ω) (ν : Fin n → Bond →₀ ℕ)
    (hstep : ∀ i : Fin n, MvPowerSeries.coeff (ν i) (W (S i.succ) (S i.castSucc)) ≠ 0) :
    combAN_Res r (S (Fin.last n)) (S 0) := by
  induction n with
  | zero => exact combAN_res_refl r _
  | succ n ih =>
    have h1 := ih (fun i ↦ S i.castSucc) (fun i ↦ ν i.castSucc) (fun i ↦ by
      have := hstep i.castSucc
      rwa [Fin.succ_castSucc] at this)
    have h2 := h.resonant _ _ _ (hstep (Fin.last n))
    rw [Fin.succ_last] at h2
    exact combAN_res_trans h2 h1

/-- **DE2** (l.628-630). Along a path of generator transitions from `S 0` to `S n` with
`k(S n) - k(S 0) = r t`, the total degree `Σ_i |ν i|` is at least `m|t|`, `m = 2r - 1` (sum of
the bound of DE1 over the steps). -/
theorem combQ2A_path_degree {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {n : ℕ}
    (S : Fin (n + 1) → combA_State Ω) (ν : Fin n → Bond →₀ ℕ)
    (hstep : ∀ i : Fin n, MvPowerSeries.coeff (ν i) (W (S i.succ) (S i.castSucc)) ≠ 0) {t : ℤ}
    (ht : (((S (Fin.last n) : Finset Site).card / 2 : ℕ) : ℤ) -
      (((S 0 : Finset Site).card / 2 : ℕ) : ℤ) = r * t) :
    (2 * r - 1) * t.natAbs ≤ ∑ i, (ν i).degree := by
  induction n generalizing t with
  | zero =>
    have hl : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hl, sub_self] at ht
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    · have : t = 0 := by
        have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
        exact (mul_eq_zero.mp ht.symm).resolve_left hr'
      simp [this]
  | succ n ih =>
    obtain ⟨s, hs⟩ := h.resonant _ _ _ (hstep (Fin.last n))
    rw [Fin.succ_last] at hs
    have b1 := ih (fun i ↦ S i.castSucc) (fun i ↦ ν i.castSucc) (fun i ↦ by
      have := hstep i.castSucc
      rwa [Fin.succ_castSucc] at this) (t := t - s) (by
      simp only [Fin.castSucc_zero]
      rw [mul_sub, ← ht, ← hs]
      ring)
    have b2 := combQA_generator_degree_le h (hstep (Fin.last n)) (t := s) (by
      rw [Fin.succ_last]
      exact hs)
    have habs : t.natAbs ≤ (t - s).natAbs + s.natAbs := by
      have := Int.natAbs_add_le (t - s) s
      rwa [sub_add_cancel] at this
    rw [Fin.sum_univ_castSucc]
    calc (2 * r - 1) * t.natAbs ≤ (2 * r - 1) * ((t - s).natAbs + s.natAbs) :=
          Nat.mul_le_mul_left _ habs
      _ = (2 * r - 1) * (t - s).natAbs + (2 * r - 1) * s.natAbs := by ring
      _ ≤ _ := Nat.add_le_add b1 b2

/-- `k(∅) = 0`: the empty state has no sites. -/
theorem combQ2A_path_half_card_vac :
    ((combA_vac Ω : combA_State Ω) : Finset Site).card / 2 = 0 := by
  simp [combA_vac]

/-- **DE2** (l.628-630), the path from the empty state. Along a path of generator transitions
from the empty state to a state with `k = t r` (`|S n| = 2 t r`) the total degree is at least
`t m`, `m = 2r - 1`. -/
theorem combQ2A_path_from_vac {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {n : ℕ}
    (S : Fin (n + 1) → combA_State Ω) (ν : Fin n → Bond →₀ ℕ)
    (hstep : ∀ i : Fin n, MvPowerSeries.coeff (ν i) (W (S i.succ) (S i.castSucc)) ≠ 0)
    (hS0 : S 0 = combA_vac Ω) {t : ℕ}
    (hT : (S (Fin.last n) : Finset Site).card = 2 * (t * r)) :
    t * (2 * r - 1) ≤ ∑ i, (ν i).degree := by
  have hk : (S (Fin.last n) : Finset Site).card / 2 = t * r := by omega
  have := combQ2A_path_degree h S ν hstep (t := (t : ℤ)) (by
    rw [hk, hS0, combQ2A_path_half_card_vac]
    push_cast
    ring)
  rwa [Int.natAbs_natCast, mul_comm] at this

/-- **DE2** (l.628-630), the reverse path. Along a path of generator transitions from a state
with `k = t r` (`|S 0| = 2 t r`) to the empty state the total degree is at least `t m`,
`m = 2r - 1`. -/
theorem combQ2A_path_to_vac {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {n : ℕ}
    (S : Fin (n + 1) → combA_State Ω) (ν : Fin n → Bond →₀ ℕ)
    (hstep : ∀ i : Fin n, MvPowerSeries.coeff (ν i) (W (S i.succ) (S i.castSucc)) ≠ 0)
    (hSn : S (Fin.last n) = combA_vac Ω) {t : ℕ}
    (hT : (S 0 : Finset Site).card = 2 * (t * r)) :
    t * (2 * r - 1) ≤ ∑ i, (ν i).degree := by
  have hk : (S 0 : Finset Site).card / 2 = t * r := by omega
  have := combQ2A_path_degree h S ν hstep (t := -(t : ℤ)) (by
    rw [hk, hSn, combQ2A_path_half_card_vac]
    push_cast
    ring)
  rwa [Int.natAbs_neg, Int.natAbs_natCast, mul_comm] at this

/-- Arithmetic core of the endpoint bounds. Let `T` be a state resonant with the empty state
and `D` a number with `t m ≤ D` whenever `|T| = 2 t r`, `m = 2r - 1`. If `T` is non-empty then
`m ≤ D`, and if `k(T) ≥ 2r` then `2m ≤ D`. -/
theorem combQ2A_path_endpoint_of_bound {r : ℕ} {T : combA_State Ω}
    (hres : combAN_Res r T (combA_vac Ω)) {D : ℕ}
    (hD : ∀ t : ℕ, (T : Finset Site).card = 2 * (t * r) → t * (2 * r - 1) ≤ D) :
    (T ≠ combA_vac Ω → 2 * r - 1 ≤ D) ∧
      (2 * r ≤ (T : Finset Site).card / 2 → 2 * (2 * r - 1) ≤ D) := by
  obtain ⟨a, ha⟩ := (mem_evenStates.mp T.2).2
  simp only [combAN_Res, combQ2A_path_half_card_vac, Nat.cast_zero, sub_zero] at hres
  obtain ⟨t, ht⟩ := Int.natCast_dvd_natCast.mp hres
  have hcard : (T : Finset Site).card = 2 * (t * r) := by
    have : (T : Finset Site).card / 2 = a := by omega
    rw [this] at ht
    rw [ha, ht]
    ring
  have hb := hD t hcard
  refine ⟨fun hT ↦ ?_, fun hk ↦ ?_⟩
  · have hne := combAN_ne_empty_of_ne_vac hT
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, zero_mul, mul_zero] at hcard
        exact absurd (Finset.card_eq_zero.mp hcard) hne
      · exact h0
    calc 2 * r - 1 = 1 * (2 * r - 1) := (one_mul _).symm
      _ ≤ t * (2 * r - 1) := Nat.mul_le_mul_right _ ht1
      _ ≤ D := hb
  · rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    · have ht2 : 2 ≤ t := by
        by_contra hlt
        have hle : t * r ≤ 1 * r := Nat.mul_le_mul_right _ (by omega)
        omega
      calc 2 * (2 * r - 1) ≤ t * (2 * r - 1) := Nat.mul_le_mul_right _ ht2
        _ ≤ D := hb

/-- **DE2** (l.630-632), per path and in both directions. Along a path of generator transitions
from the empty state, reaching a non-empty endpoint requires total degree at least `m = 2r - 1`
and reaching an endpoint with `k ≥ 2r` requires total degree at least `2m`; the same holds for a
path to the empty state from a non-empty starting state, resp. from a state with `k ≥ 2r`. The
tex's hypothesis that the endpoint be resonant with the empty state is automatic for the endpoint
of a path (`combQ2A_path_resonant`), so it is not assumed. -/
theorem combQ2A_path_endpoint {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) {n : ℕ}
    (S : Fin (n + 1) → combA_State Ω) (ν : Fin n → Bond →₀ ℕ)
    (hstep : ∀ i : Fin n, MvPowerSeries.coeff (ν i) (W (S i.succ) (S i.castSucc)) ≠ 0) :
    (S 0 = combA_vac Ω →
      (S (Fin.last n) ≠ combA_vac Ω → 2 * r - 1 ≤ ∑ i, (ν i).degree) ∧
      (2 * r ≤ (S (Fin.last n) : Finset Site).card / 2 →
        2 * (2 * r - 1) ≤ ∑ i, (ν i).degree)) ∧
    (S (Fin.last n) = combA_vac Ω →
      (S 0 ≠ combA_vac Ω → 2 * r - 1 ≤ ∑ i, (ν i).degree) ∧
      (2 * r ≤ (S 0 : Finset Site).card / 2 → 2 * (2 * r - 1) ≤ ∑ i, (ν i).degree)) := by
  have hres := combQ2A_path_resonant h S ν hstep
  refine ⟨fun hS0 ↦ ?_, fun hSn ↦ ?_⟩
  · rw [hS0] at hres
    exact combQ2A_path_endpoint_of_bound hres fun t ht ↦
      combQ2A_path_from_vac h S ν hstep hS0 ht
  · rw [hSn] at hres
    exact combQ2A_path_endpoint_of_bound (combAN_res_symm hres) fun t ht ↦
      combQ2A_path_to_vac h S ν hstep hSn ht

/-- **DE2**, resonance for the powers: if the coefficient of `c^μ` in the entry of `W^n` from
`T'` to `T` does not vanish, then `T` and `T'` are resonant. -/
theorem combQ2A_path_pow_resonant {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (n : ℕ)
    {T T' : combA_State Ω} {μ : Bond →₀ ℕ} (hμ : MvPowerSeries.coeff μ ((W ^ n) T T') ≠ 0) :
    combAN_Res r T T' := by
  by_contra hn
  exact hμ (by rw [combAN_pow_eq_zero h n hn, map_zero])

/-- **DE2**, resonance for the truncated exponential: if the coefficient of `c^μ` in the entry
of `exp W` (truncated at degree `d`) from `T'` to `T` does not vanish, then `T` and `T'` are
resonant. -/
theorem combQ2A_path_expTrunc_resonant {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (d : ℕ)
    {T T' : combA_State Ω} {μ : Bond →₀ ℕ}
    (hμ : MvPowerSeries.coeff μ (combA_expTrunc W d T T') ≠ 0) : combAN_Res r T T' := by
  by_contra hn
  exact hμ (by rw [combAN_expTrunc_eq_zero h d hn, map_zero])

/-- **DE2** (l.630-632) for the truncated exponential, first clause without resonance
hypothesis: the entries of `exp W` between the empty state and a non-empty state `T` vanish in
all degrees below `m = 2r - 1`. -/
theorem combQ2A_path_endpoint_coeff_ne_vac {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    (d : ℕ) {T : combA_State Ω} {μ : Bond →₀ ℕ} :
    (T ≠ combA_vac Ω → μ.degree < 2 * r - 1 →
      MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) = 0 ∧
        MvPowerSeries.coeff μ (combA_expTrunc W d (combA_vac Ω) T) = 0) := by
  intro hT hμ
  by_cases hres : combAN_Res r T (combA_vac Ω)
  · exact (combQA_endpoint_degree_two (by omega) h d hT hres).1 hμ
  · have hres' : ¬ combAN_Res r (combA_vac Ω) T := fun h' ↦ hres (combAN_res_symm h')
    rw [combAN_expTrunc_eq_zero h d hres, combAN_expTrunc_eq_zero h d hres', map_zero]
    exact ⟨rfl, rfl⟩

/-- **DE2** (l.630-632) for the truncated exponential, without resonance hypothesis and without
`T ≠ ∅`: the entries of `exp W` (truncated at any degree `d`) between the empty state and a state
`T` with `k(T) ≥ 2r` vanish in all degrees below `2m`, `m = 2r - 1`. A nonzero coefficient forces
`T` to be resonant with the empty state (`combQ2A_path_expTrunc_resonant`). -/
theorem combQ2A_path_endpoint_coeff {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W) (d : ℕ)
    {T : combA_State Ω} {μ : Bond →₀ ℕ} :
    (2 * r ≤ (T : Finset Site).card / 2 → μ.degree < 2 * (2 * r - 1) →
      MvPowerSeries.coeff μ (combA_expTrunc W d T (combA_vac Ω)) = 0 ∧
        MvPowerSeries.coeff μ (combA_expTrunc W d (combA_vac Ω) T) = 0) := by
  intro hk hμ
  have hr : 1 ≤ r := by omega
  by_cases hres : combAN_Res r T (combA_vac Ω)
  · have hT : T ≠ combA_vac Ω := by
      rintro rfl
      rw [combQ2A_path_half_card_vac] at hk
      omega
    exact (combQA_endpoint_degree_two hr h d hT hres).2 hk hμ
  · have hres' : ¬ combAN_Res r (combA_vac Ω) T := fun h' ↦ hres (combAN_res_symm h')
    rw [combAN_expTrunc_eq_zero h d hres, combAN_expTrunc_eq_zero h d hres', map_zero]
    exact ⟨rfl, rfl⟩

end Ising3D
