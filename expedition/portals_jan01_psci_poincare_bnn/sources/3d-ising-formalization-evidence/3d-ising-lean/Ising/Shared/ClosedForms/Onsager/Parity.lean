import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Onsager-type closed forms: shifts and the squaring substitution

Two transfers of linear partial differential equations in Euler form.

* An equation for `δ_j F` is an equation for `F` (shift the Euler exponent).
* Since `δ_t (F(t²)) = 2 (δ_w F)(t²)`, an equation `Σ c_{α,a} t^α δ^a F(t²) = 0` splits by the
  parity class of `α`; one class is nonzero and gives an equation for `F`.

Implementation: the squaring substitution has `[t^e] F(t²) = Σ_{2d = e} [w^d] F`. For a parity
class `ε` of some exponent `α₀` occurring in the equation, the coefficient of `t^{2e + ε}`
receives contributions only from the `α = 2α' + ε`, and there
`[t^{2e+ε}] t^{2α'+ε} δ^a F(t²) = 2^{|a|} [w^e] w^{α'} δ^a F`.
-/

namespace Ising3D

/-- Coefficients of an Euler power: `[t^e] δ^a F = (∏_i e_i^{a_i}) [t^e] F`. -/
theorem onsager_par_coeff_eulerPow {n : ℕ} (a : Fin n →₀ ℕ) (F : MvPowerSeries (Fin n) ℂ)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_eulerPow a F) =
      (∏ i, ((e i : ℕ) : ℂ) ^ a i) * MvPowerSeries.coeff e F :=
  rfl

/-- The substituted monomial: `∏_s (t_s²)^{d_s} = t^{2d}`. -/
theorem onsager_par_prod_X_sq {n : ℕ} (d : Fin n →₀ ℕ) :
    (d.prod fun s k ↦ ((MvPowerSeries.X s : MvPowerSeries (Fin n) ℂ) ^ 2) ^ k) =
      MvPowerSeries.monomial (2 • d) 1 := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), hf, hg,
      MvPowerSeries.monomial_mul_monomial, smul_add, one_mul]
  | single a b =>
    rw [Finsupp.prod_single_index (by simp), ← pow_mul, MvPowerSeries.X_pow_eq,
      Finsupp.smul_single, smul_eq_mul]

/-- Coefficients of the squaring substitution: `[t^e] F(t²) = Σ_{d : e = 2d} [w^d] F`. -/
theorem onsager_par_coeff_sq {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_sq F) =
      finsum fun d ↦ MvPowerSeries.coeff d F * if e = 2 • d then 1 else 0 := by
  classical
  rw [onsager_sq, MvPowerSeries.coeff_subst (MvPowerSeries.HasSubst.X_pow two_ne_zero)]
  simp only [onsager_par_prod_X_sq, MvPowerSeries.coeff_monomial, smul_eq_mul]

/-- Coefficients of the squaring substitution at even exponents: `[t^{2e}] F(t²) = [w^e] F`. -/
theorem onsager_coeff_sq_two_smul {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (2 • e) (onsager_sq F) = MvPowerSeries.coeff e F := by
  classical
  rw [onsager_par_coeff_sq, finsum_eq_single _ e]
  · simp
  · intro d hd
    have : 2 • e ≠ 2 • d := by
      intro h2
      apply hd
      ext i
      have := congrArg (· i) h2
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      omega
    simp [this]

/-- Coefficients of the squaring substitution vanish at exponents with an odd entry. -/
theorem onsager_coeff_sq_of_odd {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (e : Fin n →₀ ℕ)
    (i : Fin n) (hi : Odd (e i)) : MvPowerSeries.coeff e (onsager_sq F) = 0 := by
  classical
  rw [onsager_par_coeff_sq]
  convert finsum_zero (M := ℂ) (α := Fin n →₀ ℕ) with d
  have : e ≠ 2 • d := by
    intro h2
    have := congrArg (· i) h2
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [Nat.odd_iff] at hi
    omega
  simp [this]

/-- Euler powers compose additively: `δ^a δ^b = δ^{a + b}`. -/
theorem onsager_par_eulerPow_eulerPow {n : ℕ} (a b : Fin n →₀ ℕ)
    (F : MvPowerSeries (Fin n) ℂ) :
    onsager_eulerPow a (onsager_eulerPow b F) = onsager_eulerPow (a + b) F := by
  ext e
  rw [onsager_par_coeff_eulerPow, onsager_par_coeff_eulerPow, onsager_par_coeff_eulerPow,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [pow_add]

/-- An equation for an Euler derivative `δ_j F` gives an equation for `F`. -/
theorem onsager_eulerAnnihilated_of_euler {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (j : Fin n)
    (h : onsager_EulerAnnihilated (onsager_euler j F)) : onsager_EulerAnnihilated F := by
  obtain ⟨c, hc, hcF⟩ := h
  have hinj : Function.Injective
      (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦ (p.1, p.2 + Finsupp.single j 1)) := by
    intro p q hpq
    simp only [Prod.mk.injEq, add_left_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  refine ⟨c.mapDomain _, fun h0 ↦ hc (Finsupp.mapDomain_injective hinj
    (h0.trans Finsupp.mapDomain_zero.symm)), ?_⟩
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  refine Eq.trans (Finsupp.sum_congr fun p _ ↦ ?_) hcF
  rw [onsager_eulerMono, onsager_eulerMono, onsager_euler, onsager_par_eulerPow_eulerPow]

/-- The squaring substitution in a parity class:
`[t^{2e+ε}] t^{2α+ε} δ^a F(t²) = (∏_i 2^{a_i}) [w^e] w^α δ^a F`. -/
theorem onsager_par_coeff_eulerMono_sq {n : ℕ} (F : MvPowerSeries (Fin n) ℂ)
    (α a e ε : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (2 • e + ε) (onsager_eulerMono (2 • α + ε) a (onsager_sq F)) =
      (∏ i, (2 : ℂ) ^ a i) * MvPowerSeries.coeff e (onsager_eulerMono α a F) := by
  rw [onsager_eulerMono, onsager_eulerMono, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul]
  have hle : 2 • α + ε ≤ 2 • e + ε ↔ α ≤ e := by
    simp only [Finsupp.le_def, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    constructor
    · intro h i
      have := h i
      omega
    · intro h i
      have := h i
      omega
  by_cases h : α ≤ e
  · simp only [hle.mpr h, h, ↓reduceIte, one_mul]
    have hsub : 2 • e + ε - (2 • α + ε) = 2 • (e - α) := by
      ext i
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    rw [hsub, onsager_par_coeff_eulerPow, onsager_par_coeff_eulerPow,
      onsager_coeff_sq_two_smul, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      mul_pow]
  · simp [h, hle]

/-- Mismatched parity: if `α_i` and `E_i` have different parities, then
`[t^E] t^α δ^a F(t²) = 0`. -/
theorem onsager_par_coeff_eulerMono_sq_eq_zero {n : ℕ} (F : MvPowerSeries (Fin n) ℂ)
    (α a E : Fin n →₀ ℕ) (i : Fin n) (hi : α i % 2 ≠ E i % 2) :
    MvPowerSeries.coeff E (onsager_eulerMono α a (onsager_sq F)) = 0 := by
  rw [onsager_eulerMono, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · rw [onsager_par_coeff_eulerPow, onsager_coeff_sq_of_odd F _ i, mul_zero, mul_zero]
    have := h i
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    rw [Nat.odd_iff]
    omega
  · rfl

/-- An equation for `F(t²)` gives an equation for `F`. -/
theorem onsager_eulerAnnihilated_of_sq {n : ℕ} {F : MvPowerSeries (Fin n) ℂ}
    (h : onsager_EulerAnnihilated (onsager_sq F)) : onsager_EulerAnnihilated F := by
  classical
  obtain ⟨c, hc, hcF⟩ := h
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hc
  set ε : Fin n →₀ ℕ := Finsupp.mapRange (· % 2) (Nat.zero_mod 2) q₀.1 with hε
  set f : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
    fun p ↦ (2 • p.1 + ε, p.2) with hf
  have hfinj : Function.Injective f := by
    intro p q hpq
    simp only [hf, Prod.mk.injEq, add_left_inj] at hpq
    refine Prod.ext ?_ hpq.2
    ext i
    have := congrArg (· i) hpq.1
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    omega
  have hinj : Set.InjOn f (f ⁻¹' ↑c.support) := hfinj.injOn
  set w : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ := fun p ↦ (∏ i, (2 : ℂ) ^ p.2 i) * c (f p)
    with hw
  have hws : ∀ p, w p ≠ 0 → p ∈ c.support.preimage f hinj := by
    intro p hp
    rw [Finset.mem_preimage, Finsupp.mem_support_iff]
    exact right_ne_zero_of_mul hp
  refine ⟨Finsupp.onFinset _ w hws, ?_, ?_⟩
  · set p₀ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
      (Finsupp.mapRange (· / 2) (Nat.zero_div 2) q₀.1, q₀.2) with hp₀
    have hfp₀ : f p₀ = q₀ := by
      refine Prod.ext ?_ rfl
      ext i
      simp only [hf, hp₀, hε, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finsupp.mapRange_apply]
      omega
    intro h0
    have := congrArg (· p₀) h0
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply, hw, hfp₀,
      mul_eq_zero] at this
    rcases this with h2 | h2
    · exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ two_ne_zero) h2
    · exact (Finsupp.mem_support_iff.mp hq₀) h2
  · rw [Finsupp.onFinset_sum _ (fun _ ↦ by simp)]
    ext e
    have h0 := congrArg (MvPowerSeries.coeff (2 • e + ε)) hcF
    rw [Finsupp.sum, map_sum, map_zero] at h0
    rw [← Finset.sum_preimage f c.support hinj] at h0
    swap
    · intro x _ hx
      obtain ⟨i, hi⟩ : ∃ i, x.1 i % 2 ≠ (2 • e + ε) i % 2 := by
        by_contra hcon
        push Not at hcon
        apply hx
        refine ⟨(Finsupp.mapRange (· / 2) (Nat.zero_div 2) x.1, x.2), Prod.ext ?_ rfl⟩
        ext i
        have := hcon i
        simp only [hf, hε, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Finsupp.mapRange_apply] at this ⊢
        omega
      rw [MvPowerSeries.coeff_smul, onsager_par_coeff_eulerMono_sq_eq_zero F _ _ _ i hi,
        mul_zero]
    rw [map_sum, map_zero, ← h0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hf, hw, MvPowerSeries.coeff_smul, onsager_par_coeff_eulerMono_sq]
    ring

end Ising3D
