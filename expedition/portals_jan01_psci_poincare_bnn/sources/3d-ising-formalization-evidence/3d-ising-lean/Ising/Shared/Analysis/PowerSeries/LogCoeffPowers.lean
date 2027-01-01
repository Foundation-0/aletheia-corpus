import Ising.Shared.Lattice.Series.LowOrder

/-!
# Coefficients of `log Z` through powers of a truncated polynomial
-/

namespace Ising3D

/-- The coefficient of `m` in `log Z_G` as a finite alternating sum over powers of `Z_G - 1`. -/
theorem coeff_logSeries_eq_sum_pow (G : Finset Bond) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff m (logSeries G) = ∑ r ∈ Finset.range m.degree,
      (-1 : ℚ) ^ r / ((r : ℚ) + 1) *
        MvPowerSeries.coeff m ((halfSeries G - 1) ^ (r + 1)) := by
  have hY : MvPowerSeries.constantCoeff (halfSeries G - 1) = 0 := by
    rw [map_sub, map_one, constantCoeff_halfSeries, sub_self]
  rw [logSeries, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (m.degree + 1)) ?_,
    Finset.sum_range_succ']
  · simp only [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero _), ↓reduceIte,
      zero_mul, add_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    ring
  · intro k hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    dsimp only
    rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : m.degree < k))
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k hY)

/-- The coefficient of `m` in a power only depends on the coefficients at exponents `≤ m`. -/
theorem coeff_pow_eq_of_forall_le_coeff_eq {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) (m : σ →₀ ℕ) (h : ∀ k, k ≤ m → P.coeff k = Q.coeff k) (r : ℕ) :
    (P ^ r).coeff m = (Q ^ r).coeff m := by
  classical
  have H : ∀ k, k ≤ m → (P ^ r).coeff k = (Q ^ r).coeff k := by
    induction r with
    | zero => exact fun _ _ ↦ rfl
    | succ r ih =>
      intro k hk
      rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≤ m := le_trans (hx ▸ le_self_add) hk
      have h2 : x.2 ≤ m := le_trans (hx ▸ le_add_self) hk
      rw [ih x.1 h1, h x.2 h2]
  exact H m le_rfl

/-- The coefficients of the sum of the half-degree monomials of the even subsets of `G` whose
exponents satisfy a predicate `p`. -/
theorem coeff_sum_filter_halfMonomial (G : Finset Bond) (p : (Fin 3 →₀ ℕ) → Prop)
    [DecidablePred p] (k : Fin 3 →₀ ℕ) :
    (∑ E ∈ (evenSubsets G).filter (fun E ↦ p (halfMonomial E)),
      (MvPolynomial.monomial (halfMonomial E) 1 : MvPolynomial (Fin 3) ℕ)).coeff k =
      if p k then ((evenSubsets G).filter (halfMonomial · = k)).card else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  split_ifs with hk
  · congr 1
    refine Finset.filter_congr fun E _ ↦ ?_
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro E _ ⟨h1, h2⟩
    exact hk (h2 ▸ h1)

open Classical in
/-- The part of the half-degree polynomial of `G` with exponents `0 ≠ k ≤ m`, with natural
coefficients. -/
noncomputable def truncHalfPoly (G : Finset Bond) (m : Fin 3 →₀ ℕ) : MvPolynomial (Fin 3) ℕ :=
  ∑ E ∈ (evenSubsets G).filter (fun E ↦ halfMonomial E ≠ 0 ∧ halfMonomial E ≤ m),
    MvPolynomial.monomial (halfMonomial E) 1

open Classical in
/-- The coefficients of the truncated half-degree polynomial. -/
theorem coeff_truncHalfPoly (G : Finset Bond) (m k : Fin 3 →₀ ℕ) :
    (truncHalfPoly G m).coeff k =
      if k ≠ 0 ∧ k ≤ m then ((evenSubsets G).filter (halfMonomial · = k)).card else 0 := by
  rw [truncHalfPoly]
  exact coeff_sum_filter_halfMonomial G (fun k ↦ k ≠ 0 ∧ k ≤ m) k

/-- The coefficients of the truncated half-degree polynomial sum to at most `2 ^ |G|`. -/
theorem eval_one_truncHalfPoly_le (G : Finset Bond) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.eval (fun _ ↦ 1) (truncHalfPoly G m) ≤ 2 ^ G.card := by
  classical
  rw [truncHalfPoly, map_sum]
  simp only [MvPolynomial.eval_monomial, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one,
    Finset.sum_const, smul_eq_mul]
  calc _ ≤ (evenSubsets G).card := Finset.card_filter_le _ _
    _ ≤ G.powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ G.card := Finset.card_powerset G

/-- The coefficient of `m` in `(Z_G - 1)^r` is the coefficient of `m` in the `r`-th power of the
truncated half-degree polynomial. -/
theorem coeff_halfSeries_sub_one_pow_eq (G : Finset Bond) (m : Fin 3 →₀ ℕ) (r : ℕ) :
    MvPowerSeries.coeff m ((halfSeries G - 1) ^ r) =
      (((truncHalfPoly G m ^ r).coeff m : ℕ) : ℚ) := by
  classical
  set Yp : MvPolynomial (Fin 3) ℕ := ∑ E ∈ (evenSubsets G).filter (fun E ↦ halfMonomial E ≠ 0),
    MvPolynomial.monomial (halfMonomial E) 1
  have hcoeff : ∀ k, Yp.coeff k = if k ≠ 0 then ((evenSubsets G).filter (halfMonomial · = k)).card
      else 0 := fun k ↦ coeff_sum_filter_halfMonomial G (· ≠ 0) k
  have hY : halfSeries G - 1 =
      ((MvPolynomial.map (Nat.castRingHom ℚ) Yp : MvPolynomial (Fin 3) ℚ) :
        MvPowerSeries (Fin 3) ℚ) := by
    ext k
    rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_map, hcoeff, MvPowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_halfSeries]
      simp
    · simp [hk, coeff_halfSeries]
  rw [hY, ← MvPolynomial.coe_pow, ← map_pow, MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    eq_natCast]
  congr 1
  refine coeff_pow_eq_of_forall_le_coeff_eq _ _ m (fun k hk ↦ ?_) r
  rw [hcoeff, coeff_truncHalfPoly]
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp [hk0, hk]

end Ising3D
