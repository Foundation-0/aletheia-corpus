import Ising.Shared.LowTemperature.PolymerExpansion.KP
import Ising.Shared.LowTemperature.PolymerExpansion.MayerCore
import Ising.Shared.Anisotropic.Domain.DomainRoots

/-!
# Exponentiation of the connected expansion of a finite hard-core gas

Clause 2 of `combQL_kp_cluster` (`CombQLKPCluster.lean`), for a finite type `P` of polymers
with a symmetric, reflexive incompatibility relation and complex activities `w`.

* `combQL_kpc_linePoly inc w = Σ_F w^F t^{|F|}`: the partition function `t ↦ Ξ(t w)` on the
  complex line through `w`, a polynomial with constant coefficient `1`.
* `combQL_kpc_coeff_log_linePoly`: the coefficients of its formal logarithm are the terms
  `combQL_clusterTerm inc w univ n` of the connected expansion. This is the formal Mayer
  identity `combQL_mayer_exp` (`CombQLMayerCore.lean`) restricted to the line `z_p = w_p t`
  (the multiplicity vectors of degree `n` regroup the ordered `n`-tuples).
* `combQL_kpc_exp_tsum`: if `Ξ(t w) ≠ 0` for `|t| ≤ 1` (which the Kotecký-Preiss criterion
  gives, `combQL_kp_logbound`), all roots of the line polynomial have modulus `> 1`, the
  connected expansion is summable, and its sum exponentiates to `Ξ(w)`
  (`combD_hasSum_log_poly`, `CombAnisoDomainRoots.lean`).
-/

open scoped Polynomial PowerSeries

set_option autoImplicit false

namespace Ising3D

variable {P : Type*}

/-- The partition function on the complex line through `w`: the polynomial
`t ↦ Σ_F (Π_{γ ∈ F} w γ) t^{|F|}`, the sum over the families of pairwise compatible polymers. -/
noncomputable def combQL_kpc_linePoly [Fintype P] (inc : P → P → Prop) (w : P → ℂ) : ℂ[X] :=
  ∑ F ∈ combQL_gasFam inc Finset.univ, Polynomial.C (∏ γ ∈ F, w γ) * Polynomial.X ^ F.card

/-- The line polynomial at `t` is the partition function at the activities `t w`. -/
theorem combQL_kpc_eval_linePoly [Fintype P] (inc : P → P → Prop) (w : P → ℂ) (t : ℂ) :
    (combQL_kpc_linePoly inc w).eval t = combQL_gasXi inc (fun γ ↦ t * w γ) Finset.univ := by
  rw [combQL_kpc_linePoly, Polynomial.eval_finsetSum, combQL_gasXi]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

/-- The line polynomial has constant coefficient `1` (only the empty family has no member). -/
theorem combQL_kpc_coeff_zero_linePoly [Fintype P] (inc : P → P → Prop) (w : P → ℂ) :
    (combQL_kpc_linePoly inc w).coeff 0 = 1 := by
  rw [combQL_kpc_linePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro F _ hF
    have h : (0 : ℕ) ≠ F.card := fun h ↦ hF (Finset.card_eq_zero.mp h.symm)
    simp only [h, ↓reduceIte]
  · intro h
    exact absurd (combQL_mem_gasFam.mpr ⟨Finset.empty_subset _, by simp⟩) h

/-- The substitution `z_p ↦ w_p t` onto the complex line through `w`. -/
noncomputable def combQL_kpc_lineSubst (w : P → ℂ) : P → ℂ⟦X⟧ :=
  fun p ↦ PowerSeries.C (w p) * PowerSeries.X

/-- The line substitution is admissible. -/
theorem combQL_kpc_hasSubst_lineSubst [Finite P] (w : P → ℂ) :
    MvPowerSeries.HasSubst (combQL_kpc_lineSubst w) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro p
  rw [combQL_kpc_lineSubst, map_mul,
    show MvPowerSeries.constantCoeff (PowerSeries.X : ℂ⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- A monomial evaluated on a line: `Π_p (a_p x)^{e_p} = (Π_p a_p^{e_p}) x^{|e|}`. -/
theorem combQL_kpc_finsuppProd_line [Fintype P] {R : Type*} [CommSemiring R] (a : P → R)
    (x : R) (e : P →₀ ℕ) :
    (e.prod fun d k ↦ (a d * x) ^ k) = (∏ d, a d ^ e d) * x ^ e.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

/-- Coefficients of a series in the variables `z_p` restricted to the line through `w`. -/
theorem combQL_kpc_coeff_subst [Fintype P] [DecidableEq P] (w : P → ℂ)
    (f : MvPowerSeries P ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (combQL_kpc_lineSubst w) f) =
      ∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ p, w p ^ e p := by
  have hline : ∀ e : P →₀ ℕ, (e.prod fun d k ↦ combQL_kpc_lineSubst w d ^ k) =
      PowerSeries.C (∏ p, w p ^ e p) * PowerSeries.X ^ e.degree := by
    intro e
    rw [map_prod]
    simp only [map_pow]
    exact combQL_kpc_finsuppProd_line (fun p ↦ PowerSeries.C (w p)) PowerSeries.X e
  have hterm : ∀ e : P →₀ ℕ, MvPowerSeries.coeff e f •
      MvPowerSeries.coeff (Finsupp.single () n)
        (e.prod fun d k ↦ combQL_kpc_lineSubst w d ^ k) =
      if e.degree = n then ((MvPowerSeries.coeff e f : ℚ) : ℂ) * ∏ p, w p ^ e p else 0 := by
    intro e
    rw [hline]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · simp [Rat.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (combQL_kpc_hasSubst_lineSubst w), finsum_congr hterm,
    finsum_eq_sum_of_support_subset (s := Finset.univ.finsuppAntidiag n)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] at he
    simp only [he.1, ↓reduceIte]
  · intro e he
    rw [Function.mem_support] at he
    have h : e.degree = n := by
      by_contra h
      exact he (by simp [h])
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
    exact ⟨h, Finset.subset_univ _⟩

/-- The line substitution turns the gas series into the line polynomial. -/
theorem combQL_kpc_subst_gasSeries [Fintype P] (inc : P → P → Prop) (w : P → ℂ) :
    MvPowerSeries.subst (combQL_kpc_lineSubst w) (combQL_gasSeries inc) =
      ((combQL_kpc_linePoly inc w : ℂ[X]) : ℂ⟦X⟧) := by
  rw [combQL_gasSeries, MvPowerSeries.subst_coe, combQL_gasXi, map_sum, combQL_kpc_linePoly,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [map_prod, map_mul, map_pow, MvPolynomial.aeval_X, combQL_kpc_lineSubst,
    Finset.prod_mul_distrib, Finset.prod_const]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

/-- The gas series has constant coefficient `1`. -/
theorem combQL_kpc_constantCoeff_gasSeries [Fintype P] (inc : P → P → Prop) :
    MvPowerSeries.constantCoeff (combQL_gasSeries inc) = 1 := by
  rw [combQL_gasSeries, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, combQL_gasXi, map_sum]
  simp only [map_prod, MvPolynomial.constantCoeff_X]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro F _ hF
    obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hF
    exact Finset.prod_eq_zero hp rfl
  · intro h
    exact absurd (combQL_mem_gasFam.mpr ⟨Finset.empty_subset _, by simp⟩) h

/-- The line substitution commutes with the formal logarithm of the gas series. -/
theorem combQL_kpc_subst_log [Fintype P] (inc : P → P → Prop) (w : P → ℂ) :
    MvPowerSeries.subst (combQL_kpc_lineSubst w)
        ((PowerSeries.log ℚ).subst (combQL_gasSeries inc - 1)) =
      (PowerSeries.log ℂ).subst (((combQL_kpc_linePoly inc w : ℂ[X]) : ℂ⟦X⟧) - 1) := by
  have hh : PowerSeries.HasSubst (combQL_gasSeries inc - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by rw [map_sub, combQL_kpc_constantCoeff_gasSeries, map_one, sub_self])
  have hq : PowerSeries.HasSubst (((combQL_kpc_linePoly inc w : ℂ[X]) : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, map_one]
      change PowerSeries.constantCoeff _ - 1 = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        combQL_kpc_coeff_zero_linePoly, sub_self])
  have h1 : MvPowerSeries.subst (combQL_kpc_lineSubst w) (combQL_gasSeries inc - 1) =
      ((combQL_kpc_linePoly inc w : ℂ[X]) : ℂ⟦X⟧) - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom (combQL_kpc_hasSubst_lineSubst w), map_sub, map_one,
      MvPowerSeries.coe_substAlgHom, combQL_kpc_subst_gasSeries]
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦ combQL_gasSeries inc - 1) (PowerSeries.hasSubst_iff.mp hh)
    (combQL_kpc_hasSubst_lineSubst w), h1,
    ← PowerSeries.map_log (algebraMap ℚ ℂ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hq, PowerSeries.subst_X hq]
  rfl

/-- The multiplicity vector of an `m`-tuple has degree `m`. -/
theorem combQL_kpc_degree_tupleType {m : ℕ} (γ : Fin m → P) :
    (combQL_tupleType γ).degree = m := by
  rw [combQL_tupleType, map_sum]
  simp [Finsupp.degree_single]

/-- The monomial of the multiplicity vector of a tuple is the product over the tuple. -/
theorem combQL_kpc_prod_tupleType [Fintype P] [DecidableEq P] {m : ℕ} (w : P → ℂ)
    (γ : Fin m → P) : ∏ p, w p ^ (combQL_tupleType γ) p = ∏ i, w (γ i) := by
  have hcount : ∀ p, (combQL_tupleType γ) p = (Finset.univ.filter fun i ↦ γ i = p).card := by
    intro p
    rw [combQL_tupleType, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.card_filter]
  have h1 : ∀ p, w p ^ (combQL_tupleType γ) p =
      ∏ i ∈ Finset.univ.filter (fun i ↦ γ i = p), w (γ i) := by
    intro p
    rw [hcount, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl fun p _ ↦ h1 p]
  exact Finset.prod_fiberwise Finset.univ γ fun i ↦ w (γ i)

open Classical in
/-- **Regrouping the tuples by multiplicity vector.** On the line through `w`, the degree-`n`
part of the connected-graph series is the `n`-th term of the connected expansion. -/
theorem combQL_kpc_sum_ursellSeries [Fintype P] (inc : P → P → Prop) (w : P → ℂ) (n : ℕ) :
    ∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e (combQL_ursellSeries inc) : ℚ) : ℂ) * ∏ p, w p ^ e p =
      (1 / (n.factorial : ℂ)) * ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.univ),
        (combQL_ursell inc γ : ℂ) * ∏ i, w (γ i) := by
  have htransport : ∀ (m k : ℕ), m = k → ∀ e : P →₀ ℕ,
      ∑ γ ∈ (Finset.univ : Finset (Fin m → P)).filter (fun γ ↦ combQL_tupleType γ = e),
        (combQL_ursell inc γ : ℂ) =
      ∑ γ ∈ (Finset.univ : Finset (Fin k → P)).filter (fun γ ↦ combQL_tupleType γ = e),
        (combQL_ursell inc γ : ℂ) := by
    rintro m k rfl e
    rfl
  rw [Fintype.piFinset_univ,
    ← Finset.sum_fiberwise_of_maps_to (g := combQL_tupleType)
      (t := Finset.univ.finsuppAntidiag n), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hen : e.degree = n := by
      rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] at he
      exact he.1
    change (((1 / (e.degree.factorial : ℚ)) * ∑ γ ∈ (Finset.univ : Finset (Fin e.degree → P)).filter
      (fun γ ↦ combQL_tupleType γ = e), (combQL_ursell inc γ : ℚ) : ℚ) : ℂ) * _ = _
    push_cast
    rw [htransport e.degree n hen e, hen, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← (Finset.mem_filter.mp hγ).2, combQL_kpc_prod_tupleType]
    ring
  · intro γ _
    rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
    exact ⟨combQL_kpc_degree_tupleType γ, Finset.subset_univ _⟩

/-- **The connected expansion as the formal logarithm on a line.** For a symmetric, reflexive
incompatibility relation, the coefficients of the formal logarithm of `t ↦ Ξ(t w)` are the
terms of the connected expansion. -/
theorem combQL_kpc_coeff_log_linePoly [Fintype P] {inc : P → P → Prop}
    (hs : ∀ p q, inc p q → inc q p) (hr : ∀ p, inc p p) (w : P → ℂ) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.log ℂ).subst (((combQL_kpc_linePoly inc w : ℂ[X]) : ℂ⟦X⟧) - 1)) =
      (1 / (n.factorial : ℂ)) * ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.univ),
        (combQL_ursell inc γ : ℂ) * ∏ i, w (γ i) := by
  classical
  rw [← combQL_kpc_subst_log, ← combQL_mayer_exp inc hs hr,
    log_subst_exp_subst_sub_one (combQL_constantCoeff_ursellSeries inc),
    combQL_kpc_coeff_subst, combQL_kpc_sum_ursellSeries]

/-- **Exponentiation of the connected expansion.** For a symmetric, reflexive incompatibility
relation and activities `w` such that `Ξ(t w) ≠ 0` for `|t| ≤ 1`, the terms
`(1/n!) Σ_{γ ∈ Pⁿ} φ(γ) Π_i w(γ_i)` of the connected expansion have a sum `ℓ` with
`exp ℓ = Ξ(w)`. -/
theorem combQL_kpc_exp_hasSum [Fintype P] {inc : P → P → Prop}
    (hs : ∀ p q, inc p q → inc q p) (hr : ∀ p, inc p p) (w : P → ℂ)
    (hzf : ∀ t : ℂ, ‖t‖ ≤ 1 → combQL_gasXi inc (fun γ ↦ t * w γ) Finset.univ ≠ 0) :
    ∃ ℓ : ℂ, HasSum (fun n : ℕ ↦ (1 / (n.factorial : ℂ)) *
        ∑ γ ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.univ),
          (combQL_ursell inc γ : ℂ) * ∏ i, w (γ i)) ℓ ∧
      Complex.exp ℓ = combQL_gasXi inc w Finset.univ := by
  have hQ0 := combQL_kpc_coeff_zero_linePoly inc w
  have hroots : ∀ ρ ∈ (combQL_kpc_linePoly inc w).roots, 1 < ‖ρ‖ := by
    intro ρ hρ
    by_contra hle
    push Not at hle
    have hroot := Polynomial.isRoot_of_mem_roots hρ
    rw [Polynomial.IsRoot.def, combQL_kpc_eval_linePoly] at hroot
    exact hzf ρ hle hroot
  obtain ⟨hsum, hexp⟩ := combD_hasSum_log_poly _ hQ0 hroots
  refine ⟨_, ?_, hexp.trans ?_⟩
  · convert hsum using 1
    funext n
    exact (combQL_kpc_coeff_log_linePoly hs hr w n).symm
  · rw [combQL_kpc_eval_linePoly]
    simp only [one_mul]

end Ising3D
