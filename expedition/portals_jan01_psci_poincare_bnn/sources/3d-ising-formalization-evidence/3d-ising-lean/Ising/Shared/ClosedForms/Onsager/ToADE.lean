import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Onsager-type closed forms: linear equations are algebraic differential equations

A nonzero linear equation `Σ c_{α,a} t^α δ^a F = 0` is rewritten through
`δ^a = Σ_k S(a, k) t^k ∂^k` (Stirling numbers of the second kind). In two variables this is a
nonzero polynomial relation among the jets `δ_u^b ∂_q^k F` (`SatisfiesADE₂`); in one variable it
is a nonzero linear differential equation with polynomial coefficients (`IsDFinite`), hence an
algebraic differential equation (`SatisfiesADE`). The coefficient of the jet of highest
`∂_q`-order in a fixed `δ_u`-order is the nonzero polynomial `Σ_α c_{α,a} t^α q^{a_0}`.

Implementation: coefficientwise, `[t^e] q^k ∂_q^k G = e_0 (e_0 - 1) ⋯ (e_0 - k + 1) [t^e] G`
(a descending factorial) and `e_0^N = Σ_k S(N, k) e_0 (e_0 - 1) ⋯ (e_0 - k + 1)`
(`Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`).
-/

open scoped PowerSeries

namespace Ising3D

/-- Coefficients of iterated `q`-derivatives:
`[t^e] ∂_q^k F = (e_0 + k)(e_0 + k - 1) ⋯ (e_0 + 1) [t^{e + k e_0}] F`. -/
theorem onsager_ade_coeff_iterate_pderiv (F : MvPowerSeries (Fin 2) ℂ) (k : ℕ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((⇑(MvPowerSeries.pderiv (0 : Fin 2)))^[k] F) =
      (((e 0 + k).descFactorial k : ℕ) : ℂ) *
        MvPowerSeries.coeff (e + Finsupp.single 0 k) F := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    have hd : (e 0 + (k + 1)).descFactorial (k + 1) =
        (e 0 + k + 1) * (e 0 + k).descFactorial k := by
      rw [← add_assoc]
      exact Nat.succ_descFactorial_succ _ _
    rw [Function.iterate_succ_apply, ih, MvPowerSeries.coeff_pderiv, add_assoc,
      ← Finsupp.single_add, hd]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    push_cast
    ring

/-- The Euler operator `δ_u = u ∂_u` multiplies the coefficient of `t^e` by `e_1`. -/
theorem onsager_ade_coeff_euler_one (H : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H) =
      ((e 1 : ℕ) : ℂ) * MvPowerSeries.coeff e H := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · rw [MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le h, one_mul]
    have h1 : 1 ≤ e 1 := by simpa using h 1
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Nat.cast_sub h1]
    ring
  · have h1 : e 1 = 0 := by
      rw [Finsupp.single_le_iff] at h
      omega
    simp [h1]

/-- Iterated `δ_u`: `[t^e] δ_u^b G = e_1^b [t^e] G`. -/
theorem onsager_ade_coeff_euler_one_iterate (G : MvPowerSeries (Fin 2) ℂ) (b : ℕ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        ((fun H ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H)^[b] G) =
      ((e 1 : ℕ) : ℂ) ^ b * MvPowerSeries.coeff e G := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', onsager_ade_coeff_euler_one, ih, pow_succ]
    ring

/-- Coefficients of `q^k` times a jet:
`[t^e] q^k δ_u^b ∂_q^k F = e_1^b e_0 (e_0 - 1) ⋯ (e_0 - k + 1) [t^e] F`. -/
theorem onsager_ade_coeff_X_pow_mixedJet (F : MvPowerSeries (Fin 2) ℂ) (b k : ℕ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ k * mixedJet F b k) =
      ((e 1 : ℕ) : ℂ) ^ b * (((e 0).descFactorial k : ℕ) : ℂ) * MvPowerSeries.coeff e F := by
  rw [mixedJet, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul, onsager_ade_coeff_euler_one_iterate, onsager_ade_coeff_iterate_pderiv,
      tsub_add_cancel_of_le h]
    rw [Finsupp.single_le_iff] at h
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Nat.sub_add_cancel h, Finsupp.single_eq_of_ne (by decide), Nat.sub_zero]
    ring
  · rw [Finsupp.single_le_iff] at h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-- The Stirling expansion of an operator monomial in two variables:
`t^α δ^a F = Σ_{k ≤ a_0} S(a_0, k) t^α q^k δ_u^{a_1} ∂_q^k F`. -/
theorem onsager_ade_eulerMono_eq_sum (F : MvPowerSeries (Fin 2) ℂ) (α a : Fin 2 →₀ ℕ) :
    onsager_eulerMono α a F = ∑ k ∈ Finset.range (a 0 + 1),
      ((Nat.stirlingSecond (a 0) k : ℕ) : ℂ) •
        (MvPowerSeries.monomial α 1 * (MvPowerSeries.X 0 ^ k * mixedJet F (a 1) k)) := by
  ext e
  rw [map_sum]
  simp only [MvPowerSeries.coeff_smul, onsager_eulerMono, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · simp only [one_mul, onsager_ade_coeff_X_pow_mixedJet]
    change (∏ i, (((e - α) i : ℕ) : ℂ) ^ a i) * MvPowerSeries.coeff (e - α) F = _
    rw [Fin.prod_univ_two, ← Nat.cast_pow ((e - α) 0 : ℕ),
      Nat.pow_eq_sum_stirlingSecond_mul_descFactorial ((e - α) 0) (a 0)]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · simp

/-- A monomial in `ℂ[q, u]`, viewed as a power series, is the power series monomial. -/
theorem onsager_ade_algebraMap_monomial (β : Fin 2 →₀ ℕ) (r : ℂ) :
    algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ) (MvPolynomial.monomial β r) =
      MvPowerSeries.monomial β r := by
  rw [MvPowerSeries.algebraMap_apply', MvPolynomial.coe_monomial]
  ext e
  simp [MvPowerSeries.coeff_monomial]

/-- A nonzero linear equation in Euler form for a two-variable series is an algebraic
differential equation over `ℂ(q, u)`. -/
theorem onsager_satisfiesADE₂_of_eulerAnnihilated {F : MvPowerSeries (Fin 2) ℂ}
    (h : onsager_EulerAnnihilated F) : SatisfiesADE₂ F := by
  classical
  obtain ⟨c, hc, hcF⟩ := h
  set P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ) :=
    ∑ p ∈ c.support, ∑ k ∈ Finset.range (p.2 0 + 1),
      MvPolynomial.C (MvPolynomial.monomial (p.1 + Finsupp.single 0 k)
        (c p * ((Nat.stirlingSecond (p.2 0) k : ℕ) : ℂ))) * MvPolynomial.X (p.2 1, k) with hP
  refine ⟨P, ?_, ?_⟩
  · have key : ∀ (b K : ℕ) (β : Fin 2 →₀ ℕ),
        (P.coeff (Finsupp.single (b, K) 1)).coeff β =
          ∑ p ∈ c.support, ∑ k ∈ Finset.range (p.2 0 + 1),
            if (p.2 1, k) = (b, K) ∧ p.1 + Finsupp.single 0 k = β then
              c p * ((Nat.stirlingSecond (p.2 0) k : ℕ) : ℂ) else 0 := by
      intro b K β
      simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : (p.2 1, k) = (b, K) <;> by_cases h2 : p.1 + Finsupp.single 0 k = β <;>
        simp [h1, h2, MvPolynomial.coeff_monomial]
    obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hc
    obtain ⟨p₀, hp₀s, hp₀max⟩ := (c.support.filter (fun p ↦ p.2 1 = q₀.2 1)).exists_max_image
      (fun p ↦ p.2 0) ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, rfl⟩⟩
    rw [Finset.mem_filter] at hp₀s
    intro hP0
    have hcoef := key (p₀.2 1) (p₀.2 0) (p₀.1 + Finsupp.single 0 (p₀.2 0))
    rw [hP0] at hcoef
    change (0 : ℂ) = _ at hcoef
    rw [Finset.sum_eq_single p₀, Finset.sum_eq_single (p₀.2 0)] at hcoef
    · simp only [and_self, ↓reduceIte, Nat.stirlingSecond_self, Nat.cast_one, mul_one] at hcoef
      exact Finsupp.mem_support_iff.mp hp₀s.1 hcoef.symm
    · intro k _ hk
      have : (p₀.2 1, k) ≠ (p₀.2 1, p₀.2 0) := fun h ↦ hk (Prod.mk.inj h).2
      simp [this]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hk
    · intro p hp hpp₀
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exfalso
      obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
      subst h1b
      have hle := hp₀max p (Finset.mem_filter.mpr ⟨hp, h1a.trans hp₀s.2⟩)
      have hk' := Finset.mem_range.mp hk
      have hk0 : p.2 0 = p₀.2 0 := by omega
      apply hpp₀
      refine Prod.ext (add_right_cancel h2) ?_
      ext i
      fin_cases i
      · exact hk0
      · exact h1a
    · intro hp
      exact absurd hp₀s.1 hp
  · rw [hP, map_sum, ← hcF, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, onsager_ade_eulerMono_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, onsager_ade_algebraMap_monomial,
      MvPowerSeries.X_pow_eq, ← mul_assoc, MvPowerSeries.monomial_mul_monomial, one_mul,
      smul_smul, ← smul_mul_assoc, ← map_smul, smul_eq_mul, mul_one]

/-- Renaming the single variable `Fin 1 → Unit`: `[t^N] F(t) = [t_0^N] F`. -/
theorem onsager_ade_coeff_rename (F : MvPowerSeries (Fin 1) ℂ) (N : ℕ) :
    PowerSeries.coeff N (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) =
      MvPowerSeries.coeff (Finsupp.single 0 N) F := by
  let e : Fin 1 ↪ Unit := ⟨fun _ ↦ (), fun a b _ ↦ Subsingleton.elim a b⟩
  have := MvPowerSeries.coeff_embDomain_rename e F (Finsupp.single 0 N)
  rw [Finsupp.embDomain_single] at this
  exact this

/-- Coefficients of iterated derivatives in one variable:
`[t^N] G^{(k)} = (N + k)(N + k - 1) ⋯ (N + 1) [t^{N + k}] G`. -/
theorem onsager_ade_coeff_iterDeriv (k : ℕ) (G : ℂ⟦X⟧) (N : ℕ) :
    PowerSeries.coeff N (iterDeriv k G) =
      (((N + k).descFactorial k : ℕ) : ℂ) * PowerSeries.coeff (N + k) G := by
  rw [Nat.add_descFactorial_eq_ascFactorial]
  exact PowerSeries.coeff_iterate_derivative G k N

/-- The Stirling expansion of `r t^α δ^a` in one variable, coefficientwise:
`[t^N] Σ_{k ≤ a} r S(a, k) t^{α + k} G^{(k)} = r [t^N] t^α δ^a F` for `G = F(t)`. -/
theorem onsager_ade_coeff_term (F : MvPowerSeries (Fin 1) ℂ) (α a : Fin 1 →₀ ℕ) (r : ℂ)
    (N : ℕ) :
    PowerSeries.coeff N (∑ k ∈ Finset.range (a 0 + 1),
      (Polynomial.C (r * ((Nat.stirlingSecond (a 0) k : ℕ) : ℂ)) * Polynomial.X ^ (α 0 + k)) •
        iterDeriv k (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F)) =
      r * MvPowerSeries.coeff (Finsupp.single 0 N) (onsager_eulerMono α a F) := by
  rw [map_sum]
  have hsmul : ∀ (q : Polynomial ℂ) (H : ℂ⟦X⟧), q • H = (q : ℂ⟦X⟧) * H := fun q H ↦ by
    rw [Algebra.smul_def]
    rfl
  simp only [hsmul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', onsager_eulerMono,
    MvPowerSeries.coeff_monomial_mul]
  have hle : α ≤ Finsupp.single 0 N ↔ α 0 ≤ N := by
    rw [Finsupp.le_def, Fin.forall_fin_one, Finsupp.single_eq_same]
  by_cases h : α 0 ≤ N
  · simp only [hle.mpr h, ↓reduceIte, one_mul]
    have hsub : Finsupp.single 0 N - α = Finsupp.single 0 (N - α 0) := by
      ext
      simp
    rw [hsub]
    change _ = r * ((∏ i, (((Finsupp.single (0 : Fin 1) (N - α 0)) i : ℕ) : ℂ) ^ a i) *
      MvPowerSeries.coeff (Finsupp.single 0 (N - α 0)) F)
    rw [Fin.prod_univ_one, Finsupp.single_eq_same, ← Nat.cast_pow,
      Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [onsager_ade_coeff_iterDeriv, onsager_ade_coeff_rename]
      have : N - (α 0 + k) + k = N - α 0 := by omega
      rw [this]
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  · simp only [hle, h, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : ¬ (α 0 + k ≤ N) := by omega
    simp [this]

/-- A nonzero linear equation in Euler form for a one-variable series makes it D-finite. -/
theorem onsager_isDFinite_of_eulerAnnihilated {F : MvPowerSeries (Fin 1) ℂ}
    (h : onsager_EulerAnnihilated F) :
    IsDFinite (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) := by
  classical
  obtain ⟨c, hc, hcF⟩ := h
  set A : ℕ →₀ Polynomial ℂ := ∑ p ∈ c.support, ∑ k ∈ Finset.range (p.2 0 + 1),
    Finsupp.single k (Polynomial.C (c p * ((Nat.stirlingSecond (p.2 0) k : ℕ) : ℂ)) *
      Polynomial.X ^ (p.1 0 + k)) with hA
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨p₀, hp₀, hp₀max⟩ := c.support.exists_max_image (fun p ↦ p.2 0)
      (Finsupp.support_nonempty_iff.mpr hc)
    have hext : ∀ f g : Fin 1 →₀ ℕ, f 0 = g 0 → f = g := fun f g hfg ↦ by
      ext
      exact hfg
    intro hA0
    have hcoef := congrArg
      (fun B : ℕ →₀ Polynomial ℂ ↦ (B (p₀.2 0)).coeff (p₀.1 0 + p₀.2 0)) hA0
    simp only [hA, Finsupp.finsetSum_apply, Polynomial.finsetSum_coeff, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply, Polynomial.coeff_zero] at hcoef
    rw [Finset.sum_eq_single p₀, Finset.sum_eq_single (p₀.2 0)] at hcoef
    · simp only [↓reduceIte, Polynomial.coeff_C_mul_X_pow, Nat.stirlingSecond_self,
        Nat.cast_one, mul_one] at hcoef
      exact Finsupp.mem_support_iff.mp hp₀ hcoef
    · intro k _ hk
      simp [hk]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hk
    · intro p hp hpp₀
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      split_ifs with hkK
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
        intro hdeg
        exfalso
        subst hkK
        have hle := hp₀max p hp
        have hk' := Finset.mem_range.mp hk
        apply hpp₀
        exact Prod.ext (hext _ _ (by omega)) (hext _ _ (by omega))
      · rfl
    · intro hp
      exact absurd hp₀ hp
  · rw [hA, ← Finsupp.sum_finsetSum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
    have hin : ∀ p ∈ c.support, ((∑ k ∈ Finset.range (p.2 0 + 1),
        Finsupp.single k (Polynomial.C (c p * ((Nat.stirlingSecond (p.2 0) k : ℕ) : ℂ)) *
          Polynomial.X ^ (p.1 0 + k))).sum fun i q ↦
            q • iterDeriv i (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F)) =
        ∑ k ∈ Finset.range (p.2 0 + 1),
          (Polynomial.C (c p * ((Nat.stirlingSecond (p.2 0) k : ℕ) : ℂ)) *
            Polynomial.X ^ (p.1 0 + k)) •
              iterDeriv k (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) := by
      intro p _
      rw [← Finsupp.sum_finsetSum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
      exact Finset.sum_congr rfl fun k _ ↦ Finsupp.sum_single_index (zero_smul _ _)
    rw [Finset.sum_congr rfl hin]
    ext N
    have h0 := congrArg (MvPowerSeries.coeff (Finsupp.single 0 N)) hcF
    rw [Finsupp.sum, map_sum, map_zero] at h0
    rw [map_sum, map_zero, ← h0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [onsager_ade_coeff_term, MvPowerSeries.coeff_smul]

/-- A D-finite series satisfies an algebraic differential equation: the linear polynomial
`Σ_i a_i(t) y_i` in the jet variables. -/
theorem onsager_ade_satisfiesADE_of_isDFinite {G : ℂ⟦X⟧} (h : IsDFinite G) :
    SatisfiesADE G := by
  classical
  obtain ⟨a, ha, haG⟩ := h
  refine ⟨a.sum fun i q ↦ MvPolynomial.C q * MvPolynomial.X i, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr ha
    intro h0
    have := congrArg
      (fun Q : MvPolynomial ℕ (Polynomial ℂ) ↦ Q.coeff (Finsupp.single i₀ 1)) h0
    simp only [Finsupp.sum, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single i₀] at this
    · simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ↓reduceIte, mul_one,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      exact Finsupp.mem_support_iff.mp hi₀ this
    · intro i _ hi
      have : Finsupp.single i 1 ≠ Finsupp.single i₀ 1 := fun h ↦
        hi ((Finsupp.single_left_inj one_ne_zero).mp h)
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, this]
    · intro h
      exact absurd hi₀ h
  · rw [map_finsuppSum, ← haG]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]

/-- A nonzero linear equation in Euler form for a one-variable series is an algebraic
differential equation. -/
theorem onsager_satisfiesADE_of_eulerAnnihilated {F : MvPowerSeries (Fin 1) ℂ}
    (h : onsager_EulerAnnihilated F) :
    SatisfiesADE (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) :=
  onsager_ade_satisfiesADE_of_isDFinite (onsager_isDFinite_of_eulerAnnihilated h)

end Ising3D
