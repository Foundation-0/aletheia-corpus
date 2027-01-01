import Ising.Shared.Lattice.PeriodicBoxes.GraphCauchyBound

/-!
# Cauchy's bound for log D_X per site (audit entry ANAp5, per-site form)

`manuscript/ising_obstructions_combined.tex`, l.392-396 (proof of Lemma `lem:analytic`): for a
finite loopless graph `X = (V, E)` of maximal degree at most `Δ ≥ 1` and `R = (8Δ²)⁻¹`,
"Cauchy's inequality gives, for `0 < ρ < R`, `|[z^k] (log D_X) / |V(X)|| ≤ log(3/2) R^{-k}`".
The library theorem `combQA_graph_log_coeff_bound` states the bound multiplied by `|V(X)|`.
Here it is stated per site, as written.

* `combQ2A_cauchy_per_site`: `|[z^k] (|V|⁻¹ log D_X)| ≤ log(3/2) (8Δ²)^k`.
* `combQ2A_cauchy_per_site_div`: `|([z^k] log D_X) / |V|| ≤ log(3/2) (8Δ²)^k`.
* `combQ2A_cauchy_graphLog_of_isEmpty`: for the empty vertex set, `log D_X = 0`.

Convention for `|V| = 0`: Lean's `0⁻¹ = 0` (and `x / 0 = 0`) makes the per-site coefficient `0`
in that case. This is harmless: a graph without vertices has no edges, `D_X = 1` and
`log D_X = 0` (`combQ2A_cauchy_graphLog_of_isEmpty`), so the normalised logarithm is `0` under
any convention. No hypothesis `Nonempty V` is needed.
-/

set_option autoImplicit false

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **ANAp5** (l.392-396), per site, in the form `([z^k] log D_X) / |V(X)|`. For a finite
loopless graph `(V, E)` of maximal degree at most `Δ ≥ 1` and `R = (8Δ²)⁻¹`, for every `k`:
`|([z^k] log D_X) / |V(X)|| ≤ log(3/2) R^{-k}`. Convention for `|V| = 0`: the division by `0`
gives `0` (in that case `log D_X = 0` anyway, `combQ2A_cauchy_graphLog_of_isEmpty`). -/
theorem combQ2A_cauchy_per_site_div (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (k : ℕ) :
    |((PowerSeries.coeff k (combQA_graphLog E) : ℚ) : ℝ) / (Fintype.card V : ℝ)| ≤
      Real.log (3 / 2) * (8 * (Δ : ℝ) ^ 2) ^ k := by
  have hb := combQA_graph_log_coeff_bound E hE hΔ hdeg k
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hR : 0 ≤ Real.log (3 / 2) * (8 * (Δ : ℝ) ^ 2) ^ k := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · rw [hV, Nat.cast_zero, div_zero, abs_zero]
    exact hR
  · have hVpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hVpos, mul_comm]
    exact hb

/-- **ANAp5** (l.392-396), per site, in the form `[z^k] (|V(X)|⁻¹ log D_X)`. For a finite
loopless graph `(V, E)` of maximal degree at most `Δ ≥ 1` and `R = (8Δ²)⁻¹`, for every `k`:
`|[z^k] (log D_X / |V(X)|)| ≤ log(3/2) R^{-k}`. Convention for `|V| = 0`: `0⁻¹ = 0`, so the
normalised logarithm is `0` (in that case `log D_X = 0` anyway,
`combQ2A_cauchy_graphLog_of_isEmpty`). -/
theorem combQ2A_cauchy_per_site (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (k : ℕ) :
    |((PowerSeries.coeff k ((Fintype.card V : ℚ)⁻¹ • combQA_graphLog E) : ℚ) : ℝ)| ≤
      Real.log (3 / 2) * (8 * (Δ : ℝ) ^ 2) ^ k := by
  have he : ((PowerSeries.coeff k ((Fintype.card V : ℚ)⁻¹ • combQA_graphLog E) : ℚ) : ℝ) =
      ((PowerSeries.coeff k (combQA_graphLog E) : ℚ) : ℝ) / (Fintype.card V : ℝ) := by
    rw [map_smul, smul_eq_mul]
    push_cast
    ring
  rw [he]
  exact combQ2A_cauchy_per_site_div E hE hΔ hdeg k

/-- A graph without vertices has `D_X = 1`, hence `log D_X = 0`. -/
theorem combQ2A_cauchy_graphLog_of_isEmpty [IsEmpty V] (E : Finset (Sym2 V)) :
    combQA_graphLog E = 0 := by
  have hE : E = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦
    Sym2.ind (fun a _ ↦ isEmptyElim a) e
  subst hE
  have h1 : evenDetEnum ℚ (∅ : Finset (Sym2 V)) = 1 := by
    simp [evenDetEnum]
  rw [combQA_graphLog, h1, Polynomial.coe_one, sub_self]
  exact PowerSeries.subst_zero_of_constantCoeff_zero (PowerSeries.constantCoeff_log (A := ℚ))

end Ising3D
