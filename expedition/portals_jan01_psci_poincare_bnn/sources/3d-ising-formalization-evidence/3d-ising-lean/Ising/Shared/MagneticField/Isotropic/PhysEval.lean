import Ising.Shared.MagneticField.Isotropic.GasLimit
import Ising.Shared.HighField.LatticeGas.MayerBulkLimit

/-!
# The isotropic model in a field: evaluating the formal cluster weights at `w = e^{-4K}`

A set of `n` sites has at most `6n` boundary bonds, so every monomial `μ^n w^m` of `Ξ(T) - 1`,
of its powers, of `log Ξ(T)` and of the cluster weights has `m ≤ 3n`; the coefficient of `μⁿ` is a
polynomial in `w`. For `S ⊆ T` the bonds of `nbhd T` with exactly one end in `S` are all bonds of
`ℤ³` with exactly one end in `S`, so the lattice-gas polynomial of `nbhd T` restricted to `T' ⊆ T`
is the partial evaluation `w ↦ e^{-4K}` of `Ξ(T')`. Partial evaluation is a ring hom on
polynomials, and the coefficient of `zⁿ` of a logarithm only involves the powers `k ≤ n`, so the
coefficient of `zⁿ` of the bulk cluster weight `bulkWeight K T` is
`Σ_{m ≤ 3n} [μ^n w^m] isoFldM_w T · e^{-4Km}`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### The boundary bound `|∂S|/2 ≤ 3|S|` -/

/-- A direction-`i` boundary set of `S` has at most `2|S|` elements. -/
theorem isoFldY_bdry_card_le (i : Fin 3) (S : Finset Site) :
    (lowT_bdry i S).card ≤ 2 * S.card := by
  unfold lowT_bdry
  calc _ ≤ (S ∪ S.image (· - unitVec i)).card := Finset.card_filter_le _ _
    _ ≤ S.card + (S.image (· - unitVec i)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by ring

/-- `|∂S|/2 ≤ 3|S|`: each site has six bonds. -/
theorem isoFldY_half_le (S : Finset Site) : isoFld_half S ≤ 3 * S.card := by
  unfold isoFld_half
  have h0 := isoFldY_bdry_card_le 0 S
  have h1 := isoFldY_bdry_card_le 1 S
  have h2 := isoFldY_bdry_card_le 2 S
  omega

/-- Every monomial `μ^n w^m` of `(Ξ(T) - 1)^k` has `k ≤ n` and `m ≤ 3n`. -/
theorem isoFldY_le_of_coeff_pow_ne_zero (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ k) ≠ 0 →
      k ≤ e 0 ∧ e 1 ≤ 3 * e 0 := by
  induction k with
  | zero =>
    intro e he
    rw [pow_zero, MvPowerSeries.coeff_one] at he
    have h0 : e = 0 := by
      by_contra h
      simp [h] at he
    subst h0
    simp
  | succ k ih =>
    intro e he
    rw [pow_succ, MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨h1, h2⟩ := ih p.1 (left_ne_zero_of_mul hne)
    have h3 : MvPowerSeries.coeff p.2 (isoFldM_ser T - 1) ≠ 0 := right_ne_zero_of_mul hne
    rw [isoFldM_coeff_ser_sub_one] at h3
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    have hS' : S.Nonempty ∧ isoFldM_expo S = p.2 := by
      by_contra h
      simp [h] at hS
    have hcard : 1 ≤ S.card := hS'.1.card_pos
    have hhalf := isoFldY_half_le S
    have he : e = p.1 + p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm
    have e0 : e 0 = p.1 0 + S.card := by
      rw [he, Finsupp.add_apply, ← hS'.2, isoFldM_expo_zero]
    have e1 : e 1 = p.1 1 + isoFld_half S := by
      rw [he, Finsupp.add_apply, ← hS'.2, isoFldM_expo_one]
    omega

/-- `log Ξ(T)` has no monomial `μ^n w^m` with `3n < m`. -/
theorem isoFldY_coeff_log_eq_zero (T : Finset Site) {e : Fin 2 →₀ ℕ} (he : 3 * e 0 < e 1) :
    MvPowerSeries.coeff e (isoFldM_log T) = 0 := by
  rw [isoFldM_coeff_log]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h : MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ k) = 0
  · rw [h, smul_zero]
  · have := isoFldY_le_of_coeff_pow_ne_zero T k e h
    omega

/-- The cluster weights have no monomial `μ^n w^m` with `3n < m`. -/
theorem isoFldY_coeff_w_eq_zero (T : Finset Site) {e : Fin 2 →₀ ℕ} (he : 3 * e 0 < e 1) :
    MvPowerSeries.coeff e (isoFldM_w T) = 0 := by
  rw [isoFldM_w, map_sum]
  refine Finset.sum_eq_zero fun T' _ ↦ ?_
  rw [map_smul, isoFldY_coeff_log_eq_zero T' he, smul_zero]

/-! ### Partial evaluation -/

/-- The partial evaluation `μ ↦ z`, `w ↦ w₀` of a rational polynomial in `μ, w`, a real polynomial
in `z`. -/
noncomputable def isoFldY_ev (w₀ : ℝ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C w₀]

/-- The coefficient of `zⁿ` in the evaluation of `a μ^{e_0} w^{e_1}` is `a w₀^{e_1}` if `e_0 = n`
and `0` otherwise. -/
theorem isoFldY_coeff_ev_monomial (w₀ : ℝ) (e : Fin 2 →₀ ℕ) (a : ℚ) (n : ℕ) :
    (isoFldY_ev w₀ (MvPolynomial.monomial e a)).coeff n =
      if e 0 = n then (a : ℝ) * w₀ ^ e 1 else 0 := by
  rw [isoFldY_ev, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow,
    Polynomial.algebraMap_apply]
  rw [mul_comm (Polynomial.X ^ e 0), ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow]
  simp [eq_comm]

/-- The coefficient of `zⁿ` in the evaluation of a polynomial all of whose monomials `μ^n w^m`
have `m ≤ 3n` is `Σ_{m ≤ 3n} [μ^n w^m] Q · w₀^m`. -/
theorem isoFldY_coeff_ev (w₀ : ℝ) (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ e, Q.coeff e ≠ 0 → e 1 ≤ 3 * e 0) (n : ℕ) :
    (isoFldY_ev w₀ Q).coeff n = ∑ m ∈ Finset.range (3 * n + 1),
      (Q.coeff (lowT_mono n m) : ℝ) * w₀ ^ m := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [isoFldY_coeff_ev_monomial]
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun m ↦ lowT_mono n m) (Finset.range (3 * n + 1) : Set ℕ) :=
    fun a _ b _ h ↦ (lowTM_mono_inj.1 h).2
  have himg : ∑ m ∈ Finset.range (3 * n + 1), (Q.coeff (lowT_mono n m) : ℝ) * w₀ ^ m =
      ∑ e ∈ (Finset.range (3 * n + 1)).image (fun m ↦ lowT_mono n m),
        (Q.coeff e : ℝ) * w₀ ^ e 1 := by
    rw [Finset.sum_image hinj]
    simp
  rw [himg]
  refine Finset.sum_subset (fun e he ↦ ?_) (fun e he hne ↦ ?_)
  · rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at he
    rw [Finset.mem_image]
    refine ⟨e 1, Finset.mem_range.2 ?_, ?_⟩
    · have := hQ e he.1
      omega
    · rw [← he.2]
      exact lowTM_mono_eq e
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 he
    have h0 : Q.coeff (lowT_mono n m) = 0 := by
      by_contra h
      exact hne (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h, lowTM_mono_zero n m⟩)
    rw [h0]
    simp

/-! ### The lattice gas of `nbhd T` -/

/-- For `S ⊆ T`, the bonds of `nbhd T` with exactly one end in `S` are all bonds of `ℤ³` with
exactly one end in `S`: `cutCount (nbhd T) S = |∂_0 S| + |∂_1 S| + |∂_2 S|`. -/
theorem isoFldY_cutCount_eq {S T : Finset Site} (hST : S ⊆ T) :
    cutCount (nbhd T) S =
      (lowT_bdry 0 S).card + (lowT_bdry 1 S).card + (lowT_bdry 2 S).card := by
  rw [cutCount, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _), Fin.sum_univ_three]
  have key : ∀ i : Fin 3, (((bonds (nbhd T)).filter
      fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)).filter fun b ↦ b.2 = i).card =
        (lowT_bdry i S).card := by
    intro i
    refine Finset.card_nbij' Prod.fst (fun v ↦ (v, i)) ?_ ?_ ?_ ?_
    · rintro ⟨v, j⟩ hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hb
      obtain ⟨⟨-, hcut⟩, rfl⟩ := hb
      simp only [lowT_bdry, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_union,
        Finset.mem_image, ne_eq, eq_iff_iff]
      refine ⟨?_, hcut⟩
      by_cases hv : v ∈ S
      · exact Or.inl hv
      · exact Or.inr ⟨v + unitVec j, by tauto, add_sub_cancel_right _ _⟩
    · intro v hv
      simp only [lowT_bdry, Finset.coe_filter, Set.mem_ofPred_eq, ne_eq, eq_iff_iff] at hv
      have hends := cut_ends_mem_nbhd (S := S) (b := (v, i)) hv.2
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, bonds, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨⟨nbhd_mono hST hends.1, nbhd_mono hST hends.2⟩, hv.2⟩
    · rintro ⟨v, j⟩ hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hb
      rw [hb.2]
    · intro v _
      rfl
  rw [key 0, key 1, key 2]

/-- For `S ⊆ T`, `cutCount (nbhd T) S = 2 · (|∂S|/2)`: the directional boundary counts are
even. -/
theorem isoFldY_cutCount_eq_two_mul {S T : Finset Site} (hST : S ⊆ T) :
    cutCount (nbhd T) S = 2 * isoFld_half S := by
  rw [isoFldY_cutCount_eq hST, isoFld_half]
  obtain ⟨a, ha⟩ := lowT_bdry_card_even 0 S
  obtain ⟨b, hb⟩ := lowT_bdry_card_even 1 S
  obtain ⟨c, hc⟩ := lowT_bdry_card_even 2 S
  omega

/-- For `T' ⊆ T`, the evaluation of `Ξ(T')` at `w = e^{-4K}` is the lattice-gas polynomial of
`nbhd T` restricted to the subsets of `T'`. -/
theorem isoFldY_ev_poly {T T' : Finset Site} (hT' : T' ⊆ T) (K : ℝ) :
    isoFldY_ev (Real.exp (-4 * K)) (MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T')) =
      subGasPoly (nbhd T) K T' := by
  rw [isoFldM_poly, subGasPoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [isoFldY_cutCount_eq_two_mul ((Finset.mem_powerset.1 hS).trans hT')]
  simp only [map_mul, map_pow, MvPolynomial.map_X, isoFldY_ev, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_pow, mul_comm, ← Real.exp_natCast_mul]
  congr 3
  push_cast
  ring

/-! ### Logarithms -/

/-- The coefficient of `zⁿ` in the logarithm of a real polynomial `P` with `P(0) = 1` is
`Σ_{k ≤ n} [log]_k [zⁿ] (P - 1)^k`. -/
theorem isoFldY_coeff_log_real (P : ℝ[X]) (hP : P.coeff 0 = 1) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.log ℝ).subst ((P : ℝ⟦X⟧) - 1)) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (PowerSeries.log ℝ) *
        ((P - 1) ^ k).coeff n := by
  have hY : PowerSeries.constantCoeff ((P : ℝ⟦X⟧) - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hP]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hY)]
  rw [finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, ← Polynomial.coe_one, ← Polynomial.coe_sub, ← Polynomial.coe_pow,
      Polynomial.coeff_coe]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    rw [PowerSeries.coeff_of_lt_order (φ := ((P : ℝ⟦X⟧) - 1) ^ k) n, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < k))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hY)

/-- For `T' ⊆ T`, the coefficient of `zⁿ` in the logarithm of the lattice-gas polynomial of
`nbhd T` restricted to `T'` is `Σ_{m ≤ 3n} [μ^n w^m] log Ξ(T') · e^{-4Km}`. -/
theorem isoFldY_coeff_subGasLog {T T' : Finset Site} (hT' : T' ⊆ T) (K : ℝ) (n : ℕ) :
    PowerSeries.coeff n (subGasLog (nbhd T) K T') = ∑ m ∈ Finset.range (3 * n + 1),
      ((MvPowerSeries.coeff (lowT_mono n m) (isoFldM_log T') : ℚ) : ℝ) *
        Real.exp (-4 * K) ^ m := by
  set Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T')
    with hQ
  have hcoe : ∀ (k : ℕ) (e : Fin 2 →₀ ℕ),
      MvPowerSeries.coeff e ((isoFldM_ser T' - 1) ^ k) = ((Q - 1) ^ k).coeff e := by
    intro k e
    have h : ((isoFldM_ser T' - 1) ^ k : MvPowerSeries (Fin 2) ℚ) =
        (((Q - 1) ^ k : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_pow, map_sub, map_one,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      rfl
    rw [h, MvPolynomial.coeff_coe]
  have hsupp : ∀ (k : ℕ) (e : Fin 2 →₀ ℕ), ((Q - 1) ^ k).coeff e ≠ 0 →
      k ≤ e 0 ∧ e 1 ≤ 3 * e 0 := by
    intro k e he
    rw [← hcoe] at he
    exact isoFldY_le_of_coeff_pow_ne_zero T' k e he
  have hlogQ : ∀ m : ℕ, MvPowerSeries.coeff (lowT_mono n m) (isoFldM_log T') =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (PowerSeries.log ℚ) *
        ((Q - 1) ^ k).coeff (lowT_mono n m) := by
    intro m
    rw [isoFldM_coeff_log, lowTM_degree_eq, lowTM_mono_zero, lowTM_mono_one]
    simp only [hcoe, smul_eq_mul]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk ↦ ?_
    by_cases h : ((Q - 1) ^ k).coeff (lowT_mono n m) = 0
    · rw [h, mul_zero]
    · have := (hsupp k _ h).1
      rw [lowTM_mono_zero] at this
      exact absurd (Finset.mem_range.2 (by omega)) hk
  have hP0 : (subGasPoly (nbhd T) K T').coeff 0 = 1 := by
    rw [← Polynomial.coeff_coe, coeff_subGasPoly,
      Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T')
        fun S _ hS ↦ by simp [Finset.card_eq_zero, hS]]
    simp [cutCount_empty]
  rw [subGasLog, isoFldY_coeff_log_real _ hP0, ← isoFldY_ev_poly hT', ← hQ]
  simp only [hlogQ, ← map_one (isoFldY_ev (Real.exp (-4 * K))), ← map_sub, ← map_pow]
  simp only [isoFldY_coeff_ev _ _ (fun e he ↦ (hsupp _ e he).2), Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_log, PowerSeries.coeff_log]
  split_ifs <;> simp [mul_assoc]

/-- **Bulk cluster weights are evaluated formal cluster weights.** The coefficient of `zⁿ` in the
bulk cluster weight of `T` is `Σ_{m ≤ 3n} [μ^n w^m] isoFldM_w T · e^{-4Km}`. -/
theorem isoFldY_coeff_bulkWeight (K : ℝ) (T : Finset Site) (n : ℕ) :
    PowerSeries.coeff n (bulkWeight K T) = ∑ m ∈ Finset.range (3 * n + 1),
      ((MvPowerSeries.coeff (lowT_mono n m) (isoFldM_w T) : ℚ) : ℝ) *
        Real.exp (-4 * K) ^ m := by
  rw [bulkWeight, gasClusterWeight, map_sum, isoFldM_w]
  simp only [map_sum, map_rat_smul, map_smul, smul_eq_mul, Rat.smul_def]
  rw [Finset.sum_congr rfl fun T' hT' ↦ by
    rw [isoFldY_coeff_subGasLog (Finset.mem_powerset.1 hT')]]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun T' _ ↦ ?_
  ring

end Ising3D
