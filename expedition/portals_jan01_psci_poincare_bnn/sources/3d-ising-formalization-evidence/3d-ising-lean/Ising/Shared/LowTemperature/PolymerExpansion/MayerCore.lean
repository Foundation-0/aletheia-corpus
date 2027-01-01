import Ising.Shared.LowTemperature.PolymerExpansion.Polymer
import Ising.Shared.Analysis.PowerSeries.LogSubstMul
import Ising.Shared.HighField.Virial.ExpFormula
import Ising.Shared.LowTemperature.PolymerExpansion.MayerCoreBlow

/-!
# The formal connected-graph (Mayer) identity for a finite hard-core gas (audit entry MAY, core)

Lines 1113-1127 of `manuscript/ising_obstructions_combined.tex`, in the generality of a finite
set `P` of polymers with a symmetric, reflexive incompatibility relation and independent
activities `z_p` (one variable per polymer): with `Ξ(z) = Σ_F ∏_{p ∈ F} z_p` over the families
of pairwise compatible polymers,

`log Ξ(z) = Σ_{n ≥ 1} (1/n!) Σ_{(p_1, …, p_n) ∈ Pⁿ} φ(p_1, …, p_n) z_{p_1} ⋯ z_{p_n}`

as formal power series: the right side is the series `combQL_ursellSeries inc` whose coefficient
at the monomial `z^k` is `(1/|k|!) Σ φ(p_1, …, p_{|k|})` over the tuples of multiplicity vector
`k` (homogeneity in `z` makes every coefficient a finite sum, which is the formal meaning of the
infinite sum over `n`). The tex's verification: `Ξ = Σ_n (1/n!) Σ_{tuples} ∏ z ∏_{i<j} (1 +
η_{ij})` (the pair factor kills every incompatible tuple, including repetitions, and counts
each compatible family `n!` times), the pair product expands into all labelled graphs, each
graph decomposes uniquely into connected components and its weight factors over them, so the
exponential of the right side is `Ξ`.

* `combQL_mayer_exp` (proved): `exp (combQL_ursellSeries inc) = Ξ(z)`.
* `combQL_mayer_formal` (proved from it): the coefficientwise form of `log Ξ(z)`.

**Proof of `combQL_mayer_exp`** (blow-up of the library's exponential formula for labelled
graphs with positions, `blockEq_exp_formula`, which has no vertex weights). For `N : P → ℕ` take
the positions `T_N = {(p, j) : j < N p}` (`combQL_mc_blowup`) with the bond
`η((p, j), (p', j')) = η(p, p')` (`combQL_mc_bond`, symmetric). A sum over `T_Nⁿ` of a function of
the underlying polymers is the sum over `Pⁿ` weighted by `∏_i N(p_i)`
(`combQL_mc_sum_blowup`), so the connected sum is `Σ_{p ∈ Pⁿ} ∏_i N(p_i) φ(p)` and the gas sum is
`n!` times the degree-`n` part of `Ξ` at `z = N` (the pair product kills the tuples with a
repetition or an incompatible pair, and a compatible family of `n` polymers is enumerated by `n!`
tuples, `combQL_mc_tuples_eq_families`). Hence both sides have the same image under the ray
substitution `z_p ↦ N_p X` (`combQL_mc_line`, which commutes with `exp`,
`combQL_mc_line_exp`): `combQL_mc_line_ursellSeries`, `combQL_mc_line_gasSeries`. The image
determines the series, because its `X^n` coefficient is the value at `N` of the degree-`n`
homogeneous part and a polynomial over `ℚ` vanishing on `ℕ^P` is zero (`combQL_mc_eq_of_line`).
The helpers are in `CombQLMayerCoreLine.lean` (ray substitution) and `CombQLMayerCoreBlow.lean`
(blow-up, tuples versus families).
-/

set_option autoImplicit false

namespace Ising3D

/-- The hard-core gas polynomial with independent activities, `Ξ(z) = Σ_F ∏_{p ∈ F} z_p` over
the families `F` of pairwise compatible polymers, as a formal power series in the `z_p`. -/
noncomputable def combQL_gasSeries {P : Type*} [Fintype P] (inc : P → P → Prop) :
    MvPowerSeries P ℚ :=
  ((combQL_gasXi inc (fun p ↦ (MvPolynomial.X p : MvPolynomial P ℚ)) Finset.univ :
    MvPolynomial P ℚ) : MvPowerSeries P ℚ)

open Classical in
/-- The connected-graph series `Σ_{n ≥ 1} (1/n!) Σ_{(p_1, …, p_n)} φ(p_1, …, p_n) z_{p_1} ⋯
z_{p_n}` as a formal power series: its coefficient at `z^k` is `(1/|k|!) Σ φ(p_1, …, p_{|k|})`
over the tuples with multiplicity vector `k`. -/
noncomputable def combQL_ursellSeries {P : Type*} [Fintype P] (inc : P → P → Prop) :
    MvPowerSeries P ℚ := fun k ↦
  (1 / (k.degree.factorial : ℚ)) *
    ∑ γ ∈ (Finset.univ : Finset (Fin k.degree → P)).filter (fun γ ↦ combQL_tupleType γ = k),
      (combQL_ursell inc γ : ℚ)

/-- The connected-graph series has no constant term. -/
theorem combQL_constantCoeff_ursellSeries {P : Type*} [Fintype P] (inc : P → P → Prop) :
    MvPowerSeries.constantCoeff (combQL_ursellSeries inc) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change combQL_ursellSeries inc 0 = 0
  rw [combQL_ursellSeries]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun γ _ ↦ ?_)
  have h : ∀ (n : ℕ) (γ : Fin n → P), n = 0 → combQL_ursell inc γ = 0 := by
    rintro n γ rfl
    exact combQL_ursell_empty inc γ
  rw [h _ γ (by simp), Int.cast_zero]

open Classical in
/-- The coefficient of the connected-graph series at a multi-index `e` of total degree `n`,
with the tuple length written as `n`. -/
theorem combQL_mc_coeff_ursellSeries {P : Type*} [Fintype P] (inc : P → P → Prop) {n : ℕ}
    {e : P →₀ ℕ} (he : e.degree = n) :
    MvPowerSeries.coeff e (combQL_ursellSeries inc) =
      (1 / (n.factorial : ℚ)) *
        ∑ γ ∈ (Finset.univ : Finset (Fin n → P)).filter (fun γ ↦ combQL_tupleType γ = e),
          (combQL_ursell inc γ : ℚ) := by
  subst he
  rfl

open Classical in
/-- The connected-graph series restricted to the ray `z = N X`, `N ∈ ℕ^P`: the coefficient of
`X^n` is `C_n(T_N)/n!`, the connected sum of the blow-up `T_N` divided by `n!`. -/
theorem combQL_mc_line_ursellSeries {P : Type*} [Fintype P] (inc : P → P → Prop) (N : P → ℕ) :
    MvPowerSeries.subst (combQL_mc_line fun p ↦ (N p : ℝ)) (combQL_ursellSeries inc) =
      PowerSeries.mk fun n ↦
        blockEq_ursellSum (combQL_mc_bond inc) (combQL_mc_blowup N) n / n.factorial := by
  ext n
  rw [combQL_mc_coeff_line, PowerSeries.coeff_mk, combQL_mc_ursellSum_blowup]
  have h : ∀ e ∈ Finset.univ.finsuppAntidiag n,
      ((MvPowerSeries.coeff e (combQL_ursellSeries inc) : ℚ) : ℝ) * ∏ p, (N p : ℝ) ^ e p =
        (1 / (n.factorial : ℝ)) *
          ((∑ γ ∈ (Finset.univ : Finset (Fin n → P)).filter (fun γ ↦ combQL_tupleType γ = e),
            (combQL_ursell inc γ : ℝ)) * ∏ p, (N p : ℝ) ^ e p) := by
    intro e he
    rw [combQL_mc_coeff_ursellSeries inc
      ((Finsupp.degree_eq_sum e).trans (Finset.mem_finsuppAntidiag.1 he).1)]
    push_cast
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, combQL_mc_sum_tupleType, one_div_mul_eq_div]

/-- The hard-core gas series restricted to the ray `z = N X`, `N ∈ ℕ^P`: the coefficient of
`X^n` is `W_n(T_N)/n!`, the gas sum of the blow-up `T_N` divided by `n!`. -/
theorem combQL_mc_line_gasSeries {P : Type*} [Fintype P] {inc : P → P → Prop}
    (hs : ∀ p p', inc p p' → inc p' p) (hr : ∀ p, inc p p) (N : P → ℕ) :
    MvPowerSeries.subst (combQL_mc_line fun p ↦ (N p : ℝ)) (combQL_gasSeries inc) =
      PowerSeries.mk fun n ↦
        blockEq_gasSum (combQL_mc_bond inc) (combQL_mc_blowup N) n / n.factorial := by
  rw [combQL_gasSeries, combQL_mc_line_gasXi]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, combQL_mc_gasSum_blowup,
    combQL_mc_tuples_eq_families hs hr (fun p ↦ (N p : ℝ)),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- **The formal Mayer identity, exponential form** (l.1127: "the exponential of the right side
of `lt:eq:mayer` is the partition polynomial"), for a finite set of polymers with a symmetric
and reflexive incompatibility relation and independent activities. -/
theorem combQL_mayer_exp {P : Type*} [Fintype P] (inc : P → P → Prop)
    (hs : ∀ p p', inc p p' → inc p' p) (hr : ∀ p, inc p p) :
    (PowerSeries.exp ℚ).subst (combQL_ursellSeries inc) = combQL_gasSeries inc := by
  refine combQL_mc_eq_of_line fun N ↦ ?_
  rw [combQL_mc_line_exp _ (combQL_constantCoeff_ursellSeries inc), combQL_mc_line_ursellSeries,
    combQL_mc_line_gasSeries hs hr, blockEq_exp_formula _ (combQL_mc_bond_symm hs)]

open Classical in
/-- **The formal Mayer identity** `lt:eq:mayer` for a finite hard-core gas with independent
activities: the coefficient of `z^k` in `log Ξ(z)` is `(1/|k|!) Σ φ(p_1, …, p_{|k|})` over the
ordered tuples with multiplicity vector `k`. -/
theorem combQL_mayer_formal {P : Type*} [Fintype P] (inc : P → P → Prop)
    (hs : ∀ p p', inc p p' → inc p' p) (hr : ∀ p, inc p p) (k : P →₀ ℕ) :
    MvPowerSeries.coeff k ((PowerSeries.log ℚ).subst (combQL_gasSeries inc - 1)) =
      (1 / (k.degree.factorial : ℚ)) *
        ∑ γ ∈ (Finset.univ : Finset (Fin k.degree → P)).filter
          (fun γ ↦ combQL_tupleType γ = k), (combQL_ursell inc γ : ℚ) := by
  rw [← combQL_mayer_exp inc hs hr,
    log_subst_exp_subst_sub_one (combQL_constantCoeff_ursellSeries inc)]
  rfl

end Ising3D
