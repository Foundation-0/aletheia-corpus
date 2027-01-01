import Ising.Shared.LowTemperature.PolymerExpansion.MayerCore

/-!
# The connected-graph identity `lt:eq:mayer` for `log Ξ_L` (audit entry MAY)

Equation `lt:eq:mayer` (l.1120-1126 of `manuscript/ising_obstructions_combined.tex`):

`log Ξ_L = Σ_{n ≥ 1} (1/n!) Σ_{γ_1, …, γ_n ⊆ Λ_L} φ(γ_1, …, γ_n) Q^{Σ_i A(γ_i)} V^{Σ_i B(γ_i)}`,

the inner sum over the ordered `n`-tuples of polymers of `Λ_L`, repetitions allowed. Since
`B(γ) ≥ 2`, the coefficient of `Q^a V^m` involves only the tuple lengths `n ≤ m/2`
(`combQL_mayerTerm_eq_zero`), so this is a valid formal identity without an analytic convergence
assumption; it is stated coefficientwise, `combQL_mayerTerm L n e` being the coefficient of
`Q^{e₀} V^{e₁}` in the `n`-th term.

* `combQL_mayer`: `[Q^a V^m] log Ξ_L = Σ_{1 ≤ n ≤ m/2} combQL_mayerTerm`.
* `combQL_mayer_of_le` (proved from it): the same with any upper limit `N ≥ m/2`.

**Proof.** `combQL_mayer_formal` (`CombQLMayerCore.lean`) is applied to the finite type
`P = {γ // γ ∈ combQL_polymers L}` with `inc p p' = combQL_inc p.1 p'.1` (`combQL_ml_inc`;
symmetric by `combQL_inc_symm`, reflexive by `combQL_inc_self` since polymers are nonempty), and
the activities are substituted, `z_p ↦ Q^{A(p)} V^{B(p)}` (`combQL_ml_weights`; an admissible
`MvPowerSeries.subst` because `B(p) ≥ 2`, `combQL_ml_hasSubst`).
1. The substitution maps the gas series `combQL_gasSeries` to `Ξ_L` (`combQL_ml_subst_gasSeries`,
   from `combQL_Xi_eq_polymerGas`; the compatible families of `P` and of
   `combQL_polymers L` correspond through `Finset.map (Embedding.subtype _)`), and it commutes
   with the formal logarithm (`combQL_ml_subst_log`, `MvPowerSeries.subst_comp_subst_apply`).
2. `MvPowerSeries.coeff_subst` writes `[Q^{e₀} V^{e₁}] log Ξ_L` as `Σᶠ_k [z^k] log Ξ(z) ·
   [Q^{e₀} V^{e₁}] ∏_p (Q^{A(p)} V^{B(p)})^{k_p}`; the monomial has the exponent
   `Σ_p k_p (A(p), B(p))`, which is `Σ_i (A(γ_i), B(γ_i))` for every tuple `γ` of type `k`, so
   the `k`-th summand is `combQL_ml_term L e k` (`combQL_ml_coeff_term`).
3. Only the `k` with `1 ≤ |k| ≤ e₁/2` contribute (`combQL_ml_support_term`), and the `n`-th term
   `combQL_mayerTerm L n e` is the sum of `combQL_ml_term L e k` over the `k` of degree `n`
   (`combQL_ml_mayerTerm_eq`: tuples of `P` are transported to tuples of polymers and regrouped
   by their type).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The substitution `z_γ ↦ Q^{A(γ)} V^{B(γ)}` -/

/-- The incompatibility relation `combQL_inc` on the subtype of the polymers of `Λ_L`. -/
def combQL_ml_inc (L : ℕ) (p p' : {γ // γ ∈ combQL_polymers L}) : Prop :=
  combQL_inc p.1 p'.1

/-- The substitution of the polymer weights for the activities: the polymer `γ` of `Λ_L` gets
the monomial `Q^{A(γ)} V^{B(γ)}`. -/
noncomputable def combQL_ml_weights (L : ℕ) :
    {γ // γ ∈ combQL_polymers L} → MvPowerSeries (Fin 2) ℚ :=
  fun p ↦ MvPowerSeries.monomial (lowTM_expo p.1) 1

/-- A polymer of `Λ_L` is nonempty. -/
theorem combQL_ml_nonempty {L : ℕ} (p : {γ // γ ∈ combQL_polymers L}) : p.1.Nonempty :=
  magGerm_nonempty_of_connected (combQL_mem_polymers.1 p.2).2

/-- A polymer of `Λ_L` has `B(γ) ≥ 2`. -/
theorem combQL_ml_two_le_B {L : ℕ} (p : {γ // γ ∈ combQL_polymers L}) : 2 ≤ lowT_B p.1 :=
  ((lowT_A_B_bounds p.1).2 (combQL_ml_nonempty p)).2

/-- The substitution is admissible: the monomials `Q^{A(γ)} V^{B(γ)}` have no constant term. -/
theorem combQL_ml_hasSubst (L : ℕ) : MvPowerSeries.HasSubst (combQL_ml_weights L) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun p ↦ ?_
  have hne : (0 : Fin 2 →₀ ℕ) ≠ lowTM_expo p.1 := by
    intro h
    have h1 := congrArg (· 1) h
    simp only [Finsupp.coe_zero, Pi.zero_apply, lowTM_expo, lowTM_mono_one] at h1
    have := combQL_ml_two_le_B p
    omega
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, combQL_ml_weights,
    MvPowerSeries.coeff_monomial]
  simp only [hne, ↓reduceIte]

/-- The polymer weight `Q^{A(γ)} V^{B(γ)}`, as a power series over `ℚ`, is the monomial of
exponent `(A(γ), B(γ))`. -/
theorem combQL_ml_coe_polyWeight (γ : Finset Site) :
    ((MvPolynomial.map (Int.castRingHom ℚ) (combQL_polyWeight γ) : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.monomial (lowTM_expo γ) 1 := by
  rw [combQL_polyWeight, map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow, MvPolynomial.coe_X,
    MvPolynomial.coe_X, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, mul_one]
  rfl

/-- The gas series `Ξ(z)` has constant term `1` (the empty family). -/
theorem combQL_ml_constantCoeff_gasSeries {P : Type*} [Fintype P] (inc : P → P → Prop) :
    MvPowerSeries.constantCoeff (combQL_gasSeries inc) = 1 := by
  classical
  rw [combQL_gasSeries, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, combQL_gasXi, map_sum]
  simp only [map_prod, MvPolynomial.constantCoeff_X]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro F _ hF
    obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hF
    exact Finset.prod_eq_zero hp rfl
  · intro h
    exact absurd (by simp [combQL_gasFam]) h

/-- The substitution maps the gas series of the polymers of `Λ_L` with independent activities
to `Ξ_L` (`combQL_Xi_eq_polymerGas`). -/
theorem combQL_ml_subst_gasSeries (L : ℕ) :
    MvPowerSeries.subst (combQL_ml_weights L) (combQL_gasSeries (combQL_ml_inc L)) =
      ((MvPolynomial.map (Int.castRingHom ℚ) (lowT_Xi L) : MvPolynomial (Fin 2) ℚ) :
        MvPowerSeries (Fin 2) ℚ) := by
  classical
  rw [combQL_gasSeries, MvPowerSeries.subst_coe, combQL_Xi_eq_polymerGas, combQL_gasXi,
    combQL_gasXi, map_sum, map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_bij' (fun F _ ↦ F.map (Function.Embedding.subtype _))
    (fun F' _ ↦ F'.subtype (· ∈ combQL_polymers L)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [combQL_gasFam, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    refine ⟨fun γ hγ ↦ ?_, fun γ hγ γ' hγ' hne ↦ ?_⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hγ
      exact p.2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hγ
      obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hγ'
      exact hF.2 p hp p' hp' fun h ↦ hne (h ▸ rfl)
  · intro F' hF'
    simp only [combQL_gasFam, Finset.mem_filter, Finset.mem_powerset] at hF' ⊢
    refine ⟨Finset.subset_univ _, fun p hp p' hp' hne ↦ ?_⟩
    rw [Finset.mem_subtype] at hp hp'
    exact hF'.2 _ hp _ hp' fun h ↦ hne (Subtype.ext h)
  · intro F _
    ext p
    simp
  · intro F' hF'
    simp only [combQL_gasFam, Finset.mem_filter, Finset.mem_powerset] at hF'
    exact Finset.subtype_map_of_mem fun γ hγ ↦ hF'.1 hγ
  · intro F _
    rw [map_prod, map_prod, map_prod, Finset.prod_map]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [MvPolynomial.aeval_X, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      combQL_ml_coe_polyWeight]
    rfl

/-- The substitution commutes with the formal logarithm: it maps `log Ξ(z)` of the gas of the
polymers of `Λ_L` to `log Ξ_L`. -/
theorem combQL_ml_subst_log (L : ℕ) :
    MvPowerSeries.subst (combQL_ml_weights L)
        ((PowerSeries.log ℚ).subst (combQL_gasSeries (combQL_ml_inc L) - 1)) =
      lowT_logXi L := by
  have hh : PowerSeries.HasSubst (combQL_gasSeries (combQL_ml_inc L) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_sub, combQL_ml_constantCoeff_gasSeries, map_one, sub_self])
  have h1 : MvPowerSeries.subst (combQL_ml_weights L) (combQL_gasSeries (combQL_ml_inc L) - 1) =
      ((MvPolynomial.map (Int.castRingHom ℚ) (lowT_Xi L) : MvPolynomial (Fin 2) ℚ) :
        MvPowerSeries (Fin 2) ℚ) - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom (combQL_ml_hasSubst L), map_sub, map_one,
      MvPowerSeries.coe_substAlgHom, combQL_ml_subst_gasSeries]
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦ combQL_gasSeries (combQL_ml_inc L) - 1)
    (PowerSeries.hasSubst_iff.mp hh) (combQL_ml_hasSubst L), h1]
  rfl

/-! ### Regrouping the tuples by multiplicity vector -/

/-- A multiplicity vector lies in the antidiagonal of `n` iff its degree is `n`. -/
theorem combQL_ml_mem_antidiag {P : Type*} [Fintype P] [DecidableEq P] {n : ℕ}
    {k : P →₀ ℕ} : k ∈ (Finset.univ : Finset P).finsuppAntidiag n ↔ k.degree = n := by
  rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
  exact ⟨And.left, fun h ↦ ⟨h, Finset.subset_univ _⟩⟩

/-- The antidiagonals of distinct degrees are disjoint. -/
theorem combQL_ml_pairwiseDisjoint {P : Type*} [Fintype P] [DecidableEq P] (s : Set ℕ) :
    s.PairwiseDisjoint fun n ↦ (Finset.univ : Finset P).finsuppAntidiag n := by
  intro n _ m _ hnm
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk hk'
  rw [combQL_ml_mem_antidiag] at hk hk'
  exact hnm (hk.symm.trans hk')

/-- The coefficient of `Q^{e₀} V^{e₁}` in `∏_p (Q^{A(p)} V^{B(p)})^{k_p}` is `1` if
`e = Σ_p k_p (A(p), B(p))` and `0` otherwise. -/
theorem combQL_ml_coeff_prod (L : ℕ) (k : {γ // γ ∈ combQL_polymers L} →₀ ℕ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (k.prod fun p m ↦ combQL_ml_weights L p ^ m) =
      if e = k.sum (fun p m ↦ m • lowTM_expo p.1) then 1 else 0 := by
  simp only [Finsupp.prod, Finsupp.sum, combQL_ml_weights, MvPowerSeries.monomial_pow, one_pow,
    MvPowerSeries.prod_monomial, Finset.prod_const_one, MvPowerSeries.coeff_monomial]

/-- For a tuple `γ` of polymers of type `k`, `Σ_p k_p (A(p), B(p)) = Σ_i (A(γ_i), B(γ_i))`. -/
theorem combQL_ml_sum_tupleType {L n : ℕ} (γ : Fin n → {γ // γ ∈ combQL_polymers L}) :
    (combQL_tupleType γ).sum (fun p m ↦ m • lowTM_expo p.1) = ∑ i, lowTM_expo (γ i).1 := by
  rw [combQL_tupleType, ← Finsupp.sum_finsetSum_index
    (h := fun (p : {γ // γ ∈ combQL_polymers L}) (m : ℕ) ↦ m • lowTM_expo p.1)
    (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_single_index (h := fun (p : {γ // γ ∈ combQL_polymers L}) (m : ℕ) ↦
    m • lowTM_expo p.1) (zero_smul _ _), one_smul]

/-- The type of a tuple of length `n` has degree `n`. -/
theorem combQL_ml_degree_tupleType {P : Type*} {n : ℕ} (γ : Fin n → P) :
    (combQL_tupleType γ).degree = n := by
  simp [combQL_tupleType, map_sum, Finsupp.degree_single]

/-- An `n`-tuple of polymers has `Σ_i B(γ_i) ≥ 2n`. -/
theorem combQL_ml_two_mul_le {L n : ℕ} (γ : Fin n → {γ // γ ∈ combQL_polymers L}) :
    2 * n ≤ (∑ i, lowTM_expo (γ i).1) 1 := by
  rw [Finsupp.finsetSum_apply]
  simp only [lowTM_expo, lowTM_mono_one]
  calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ combQL_ml_two_le_B (γ i)

open Classical in
/-- The contribution of the multiplicity vector `k` to `[Q^{e₀} V^{e₁}] log Ξ_L`:
`(1/|k|!) Σ φ(γ_1, …, γ_{|k|})` over the tuples of polymers of type `k` with
`Σ_i (A(γ_i), B(γ_i)) = e`. -/
noncomputable def combQL_ml_term (L : ℕ) (e : Fin 2 →₀ ℕ)
    (k : {γ // γ ∈ combQL_polymers L} →₀ ℕ) : ℚ :=
  (1 / (k.degree.factorial : ℚ)) *
    ∑ γ ∈ (Finset.univ : Finset (Fin k.degree → {γ // γ ∈ combQL_polymers L})).filter
      (fun γ ↦ combQL_tupleType γ = k ∧ ∑ i, lowTM_expo (γ i).1 = e),
      (combQL_ursell (combQL_ml_inc L) γ : ℚ)

/-- The `k`-th summand of `[Q^{e₀} V^{e₁}]` of the substituted `log Ξ(z)`,
`[z^k] log Ξ(z) · [Q^{e₀} V^{e₁}] ∏_p (Q^{A(p)} V^{B(p)})^{k_p}`, is the contribution of `k`
(by the abstract Mayer identity `combQL_mayer_formal`). -/
theorem combQL_ml_coeff_term (L : ℕ) (e : Fin 2 →₀ ℕ) (k : {γ // γ ∈ combQL_polymers L} →₀ ℕ) :
    MvPowerSeries.coeff k
        ((PowerSeries.log ℚ).subst (combQL_gasSeries (combQL_ml_inc L) - 1)) •
      MvPowerSeries.coeff e (k.prod fun p m ↦ combQL_ml_weights L p ^ m) =
      combQL_ml_term L e k := by
  rw [combQL_mayer_formal (combQL_ml_inc L) (fun _ _ h ↦ combQL_inc_symm h)
    (fun p ↦ combQL_inc_self (combQL_ml_nonempty p)) k, combQL_ml_coeff_prod, smul_eq_mul,
    combQL_ml_term, mul_assoc]
  congr 1
  rw [Finset.sum_mul, ← Finset.filter_filter]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr (by ext; simp) fun γ hγ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [← combQL_ml_sum_tupleType, hγ]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The `n`-th term of `lt:eq:mayer` is the sum of the contributions of the multiplicity vectors
of degree `n`. -/
theorem combQL_ml_mayerTerm_eq (L n : ℕ) (e : Fin 2 →₀ ℕ) :
    combQL_mayerTerm L n e =
      ∑ k ∈ (Finset.univ : Finset {γ // γ ∈ combQL_polymers L}).finsuppAntidiag n,
        combQL_ml_term L e k := by
  have key : ∀ (m : ℕ) (k : {γ // γ ∈ combQL_polymers L} →₀ ℕ), k.degree = m →
      (1 / (m.factorial : ℚ)) *
        ∑ γ ∈ (Finset.univ : Finset (Fin m → {γ // γ ∈ combQL_polymers L})).filter
          (fun γ ↦ combQL_tupleType γ = k ∧ ∑ i, lowTM_expo (γ i).1 = e),
          (combQL_ursell (combQL_ml_inc L) γ : ℚ) = combQL_ml_term L e k := by
    rintro m k rfl
    rw [combQL_ml_term]
  have htrans : ∑ γ ∈ (Fintype.piFinset fun _ : Fin n ↦ combQL_polymers L).filter
      (fun γ ↦ ∑ i, lowTM_expo (γ i) = e), (combQL_ursell combQL_inc γ : ℚ) =
      ∑ γ ∈ (Finset.univ : Finset (Fin n → {γ // γ ∈ combQL_polymers L})).filter
        (fun γ ↦ ∑ i, lowTM_expo (γ i).1 = e), (combQL_ursell (combQL_ml_inc L) γ : ℚ) := by
    symm
    refine Finset.sum_bij' (fun γ _ i ↦ (γ i).1)
      (fun γ hγ i ↦ ⟨γ i, Fintype.mem_piFinset.1 (Finset.mem_filter.1 hγ).1 i⟩) ?_ ?_ ?_ ?_ ?_
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ (γ i).2, hγ⟩
    · intro γ hγ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hγ).2⟩
    · intro γ _
      rfl
    · intro γ _
      rfl
    · intro γ _
      rfl
  rw [combQL_mayerTerm, htrans, ← Finset.sum_fiberwise_of_maps_to (g := combQL_tupleType)
    (t := (Finset.univ : Finset {γ // γ ∈ combQL_polymers L}).finsuppAntidiag n), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k ↦ ?_
    rw [combQL_ml_mem_antidiag]
    intro hk
    rw [← key n k hk, Finset.filter_filter]
    congr 2
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  · intro γ _
    rw [combQL_ml_mem_antidiag, combQL_ml_degree_tupleType]

/-- Only the multiplicity vectors `k` with `1 ≤ |k| ≤ e₁/2` contribute: the Ursell function of
the empty tuple vanishes, and `B ≥ 2` for every polymer. -/
theorem combQL_ml_support_term (L : ℕ) (e : Fin 2 →₀ ℕ) :
    Function.support (combQL_ml_term L e) ⊆
      ↑((Finset.Icc 1 (e 1 / 2)).biUnion fun n ↦
        (Finset.univ : Finset {γ // γ ∈ combQL_polymers L}).finsuppAntidiag n) := by
  intro k hk
  rw [Function.mem_support, combQL_ml_term] at hk
  obtain ⟨γ, hγ, hφ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
  rw [Finset.mem_filter] at hγ
  have h0 : ∀ (m : ℕ) (γ : Fin m → {γ // γ ∈ combQL_polymers L}), m = 0 →
      combQL_ursell (combQL_ml_inc L) γ = 0 := by
    rintro m γ rfl
    exact combQL_ursell_empty _ γ
  have h1 : k.degree ≠ 0 := fun h ↦ hφ (by rw [h0 _ γ h, Int.cast_zero])
  have h2 := combQL_ml_two_mul_le γ
  rw [hγ.2.2] at h2
  simp only [Finset.coe_biUnion, Finset.coe_Icc, Set.mem_iUnion, Set.mem_Icc, Finset.mem_coe,
    Finset.mem_finsuppAntidiag]
  exact ⟨k.degree, ⟨by omega, by omega⟩, by rw [← Finsupp.degree_eq_sum],
    Finset.subset_univ _⟩

/-- **The formal connected-graph identity `lt:eq:mayer`** (l.1120-1126), coefficientwise: the
coefficient of `Q^a V^m` in `log Ξ_L` is the sum over `1 ≤ n ≤ m/2` of `(1/n!) Σ φ(γ_1, …, γ_n)`
over the ordered `n`-tuples of polymers of `Λ_L` with `Σ_i A(γ_i) = a`, `Σ_i B(γ_i) = m`. -/
theorem combQL_mayer (L : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowT_logXi L) =
      ∑ n ∈ Finset.Icc 1 (e 1 / 2), combQL_mayerTerm L n e := by
  rw [← combQL_ml_subst_log, MvPowerSeries.coeff_subst (combQL_ml_hasSubst L),
    finsum_congr (combQL_ml_coeff_term L e),
    finsum_eq_sum_of_support_subset _ (combQL_ml_support_term L e),
    Finset.sum_biUnion (combQL_ml_pairwiseDisjoint _)]
  exact Finset.sum_congr rfl fun n _ ↦ (combQL_ml_mayerTerm_eq L n e).symm

/-- The identity `lt:eq:mayer` with any truncation `N ≥ m/2` of the sum over the tuple lengths:
the further terms vanish. -/
theorem combQL_mayer_of_le (L : ℕ) (e : Fin 2 →₀ ℕ) {N : ℕ} (hN : e 1 / 2 ≤ N) :
    MvPowerSeries.coeff e (lowT_logXi L) = ∑ n ∈ Finset.Icc 1 N, combQL_mayerTerm L n e := by
  rw [combQL_mayer]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) fun n hn hn' ↦ ?_
  refine combQL_mayerTerm_eq_zero ?_
  rw [Finset.mem_Icc] at hn hn'
  omega

end Ising3D
