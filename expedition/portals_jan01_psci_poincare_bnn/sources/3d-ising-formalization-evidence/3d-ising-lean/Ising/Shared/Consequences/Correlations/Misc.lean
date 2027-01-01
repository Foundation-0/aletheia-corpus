import Ising.Shared.Foundations.CriticalPoint
import Ising.Shared.Consequences.Arithmetic.Arithmetic

/-!
# Statements C44, C53 and C67 of `Challenge_full.lean`
-/

noncomputable section

namespace Ising3D

/-- The exponent vector `(a, j, k)` of the monomial `q^a u^j v^k`. -/
def expo (a j k : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, j, k]

/-- The coefficients of a product `∏ᵢ gᵢ(Xᵢ)` of one-variable series in distinct variables. -/
theorem coeff_prod_subst_X {σ : Type*} [Fintype σ] [DecidableEq σ] (g : σ → PowerSeries ℚ)
    (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ i : σ, (g i).subst (MvPowerSeries.X i : MvPowerSeries σ ℚ)) =
      ∏ i : σ, PowerSeries.coeff (e i) (g i) := by
  set l0 : σ →₀ (σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm fun i ↦ Finsupp.single i (e i)
    with hl0
  have hl0i : ∀ i : σ, l0 i = Finsupp.single i (e i) := fun i ↦ rfl
  rw [MvPowerSeries.coeff_prod, Finset.sum_eq_single l0]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hl0i, PowerSeries.coeff_subst_single]
    simp
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    by_contra hprod
    rw [← ne_eq, Finset.prod_ne_zero_iff] at hprod
    have hli : ∀ i : σ, l i = Finsupp.single i (l i i) := by
      intro i
      have := hprod i (Finset.mem_univ i)
      rw [PowerSeries.coeff_subst_single] at this
      by_contra h
      simp [h] at this
    apply hne
    ext i : 1
    have he : e i = l i i := by
      rw [← hl.1, Finsupp.finsetSum_apply]
      calc ∑ j : σ, l j i = ∑ j : σ, Finsupp.single j (l j j) i :=
            Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (hli j) i
        _ = l i i := by simp [Finsupp.single_apply]
    rw [hli i, hl0i, he]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simp [hl0i]

/-- The series `Σ n² Xⁿ` is `X · Σ (n+1)² Xⁿ`. -/
theorem mk_sq_eq_X_mul :
    (PowerSeries.mk fun n ↦ ((n : ℚ)) ^ 2) =
      PowerSeries.X * PowerSeries.mk fun n ↦ ((n : ℚ) + 1) ^ 2 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul]

/-- The coefficient of `X²` in `(Σ n² Xⁿ)^k`. -/
theorem coeff_two_mk_sq_pow (k : ℕ) :
    PowerSeries.coeff 2 ((PowerSeries.mk fun n ↦ ((n : ℚ)) ^ 2) ^ k) =
      if k = 1 then 4 else if k = 2 then 1 else 0 := by
  rw [mk_sq_eq_X_mul, mul_pow, PowerSeries.coeff_X_pow_mul']
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk
  · simp
  · norm_num
  · simp
  · simp [show ¬ k ≤ 2 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- **C44** (§2, "log-coefficient integrality is weaker than Euler integrality"): for
`Δ = A(q) A(u) A(v)` with `A(x) = Σ n² xⁿ` one has `[q² u² v²] e^Δ = 64 + ½`. -/
theorem coeff_formalExp_square_example :
    MvPowerSeries.coeff (expo 2 2 2) (formalExp (∏ i : Fin 3,
      (PowerSeries.mk fun n ↦ ((n : ℚ)) ^ 2).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℚ))) = 64 + 1 / 2 := by
  set f : PowerSeries ℚ := PowerSeries.mk fun n ↦ ((n : ℚ)) ^ 2 with hf
  set Δ : MvPowerSeries (Fin 3) ℚ :=
    ∏ i : Fin 3, f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℚ) with hΔ
  have hpow : ∀ k : ℕ,
      Δ ^ k = ∏ i : Fin 3, (f ^ k).subst (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℚ) := by
    intro k
    rw [hΔ, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦
      (PowerSeries.subst_pow (PowerSeries.HasSubst.X i) f k).symm
  have he : ∀ i : Fin 3, expo 2 2 2 i = 2 := by
    intro i
    fin_cases i <;> rfl
  have hcoeff : ∀ k : ℕ, MvPowerSeries.coeff (expo 2 2 2) (Δ ^ k) =
      (if k = 1 then 4 else if k = 2 then 1 else 0) ^ 3 := by
    intro k
    rw [hpow, coeff_prod_subst_X, Finset.prod_congr rfl fun i _ ↦ by
      rw [he i, hf, coeff_two_mk_sq_pow], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : MvPowerSeries.constantCoeff Δ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΔ, coeff_prod_subst_X]
    simp [hf]
  rw [formalExp, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  simp_rw [hcoeff]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 3) ?_]
  · simp [Finset.sum_range_succ, PowerSeries.coeff_exp]
    norm_num
  · intro k hk
    rw [Function.mem_support] at hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hk3
    apply hk
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- Flipping all the spins of `Λ`: `σ_x(Λ \ S) = -σ_x(S)` for `x ∈ Λ`. -/
theorem spin_sdiff (Λ S : Finset Site) {x : Site} (hx : x ∈ Λ) :
    spin (Λ \ S) x = -spin S x := by
  by_cases hS : x ∈ S <;> simp [spin, hS, hx]

/-- The global spin flip exchanges the fields `h` and `-h`. -/
theorem boltzmann_sdiff (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (S : Finset Site) :
    boltzmann Λ K h (Λ \ S) = boltzmann Λ K (-h) S := by
  unfold boltzmann
  congr 1
  have hb : ∀ b ∈ bonds Λ, K b.2 * spin (Λ \ S) b.1 * spin (Λ \ S) (b.1 + unitVec b.2) =
      K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) := by
    intro b hb
    simp only [bonds, Finset.mem_filter, Finset.mem_product] at hb
    rw [spin_sdiff Λ S hb.1.1, spin_sdiff Λ S hb.2]
    ring
  rw [Finset.sum_congr rfl hb, Finset.sum_congr rfl fun x hx ↦ spin_sdiff Λ S hx,
    Finset.sum_neg_distrib]
  ring

/-- The partition function is even in the field. -/
theorem partitionFn_neg_field (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    partitionFn Λ K (-h) = partitionFn Λ K h := by
  unfold partitionFn
  refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S _
    simp
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    exact Finset.sdiff_sdiff_eq_self hS
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    exact Finset.sdiff_sdiff_eq_self hS
  · intro S _
    rw [boltzmann_sdiff]

/-- The pressure is even in the field. -/
theorem pressure_neg_field (K : Fin 3 → ℝ) (h : ℝ) : pressure K (-h) = pressure K h := by
  simp only [pressure, partitionFn_neg_field]

/-- The derivative at `0` of an even function vanishes. -/
theorem deriv_zero_of_even (f : ℝ → ℝ) (hf : ∀ x : ℝ, f (-x) = f x) : deriv f 0 = 0 := by
  have h1 : deriv (fun x ↦ f (-x)) 0 = -deriv f (-0) := deriv_comp_neg f 0
  have h2 : (fun x ↦ f (-x)) = f := funext hf
  rw [h2, neg_zero] at h1
  linarith

set_option linter.unusedVariables false in
/-- **C53** (§3.1, the Hessian argument via `χ` is dead): on the high-temperature side
`∂_β ∂_h ψ(β, 0) = 0`. (The hypothesis on `β` is not needed.) -/
theorem mixed_derivative_pressure_eq_zero (β : ℝ) (hβ : β ∈ Set.Ioo 0 criticalCoupling) :
    deriv (fun β' : ℝ ↦ deriv (fun h : ℝ ↦ pressure (fun _ ↦ β') h) 0) β = 0 := by
  have hzero : (fun β' : ℝ ↦ deriv (fun h : ℝ ↦ pressure (fun _ ↦ β') h) 0) = fun _ ↦ 0 := by
    funext β'
    exact deriv_zero_of_even _ (pressure_neg_field _)
  rw [hzero, deriv_const]

/-- `n! ∣ dⁿ ∏_{i<n} (a - i d)` for integers `a` and natural numbers `d`. -/
theorem factorial_dvd_pow_mul_prod (a : ℤ) (d n : ℕ) :
    (n.factorial : ℤ) ∣ (d : ℤ) ^ n * ∏ i ∈ Finset.range n, (a - i * d) := by
  set X : ℤ := (d : ℤ) ^ n * ∏ i ∈ Finset.range n, (a - i * d) with hX
  have key : ∀ p : ℕ, p.Prime → ((p ^ (n.factorial.factorization p) : ℕ) : ℤ) ∣ X := by
    intro p hp
    set v := n.factorial.factorization p with hv
    have hvn : v ≤ n := by
      have := Fact.mk hp
      rw [hv, Nat.factorization_def _ hp]
      exact multiplicity_factorial_le p n
    by_cases hpd : p ∣ d
    · have h1 : ((p ^ v : ℕ) : ℤ) ∣ (d : ℤ) ^ n := by
        exact_mod_cast (pow_dvd_pow p hvn).trans (pow_dvd_pow_of_dvd hpd n)
      exact h1.mul_right _
    · have hcop : Nat.Coprime d (p ^ v) :=
        Nat.Coprime.pow_right v ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
      have : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
      set u := ZMod.unitOfCoprime d hcop
      set b : ℕ := ((a : ZMod (p ^ v)) * ((u⁻¹ : (ZMod (p ^ v))ˣ) : ZMod (p ^ v))).val
      have hb : (b : ZMod (p ^ v)) * d = a := by
        rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hcop, mul_assoc, Units.inv_mul,
          mul_one]
      have hdesc : ((b.descFactorial n : ℕ) : ZMod (p ^ v)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact (Nat.ordProj_dvd _ p).trans (Nat.factorial_dvd_descFactorial b n)
      have hprod : (∏ i ∈ Finset.range n, ((b : ZMod (p ^ v)) - i)) = 0 := by
        rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial, hdesc]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      calc (X : ZMod (p ^ v))
          = (d : ZMod (p ^ v)) ^ n * ∏ i ∈ Finset.range n, ((b : ZMod (p ^ v)) * d - i * d) := by
            simp [X, hb]
        _ = (d : ZMod (p ^ v)) ^ n *
              ((d : ZMod (p ^ v)) ^ n * ∏ i ∈ Finset.range n, ((b : ZMod (p ^ v)) - i)) := by
            rw [Finset.prod_congr rfl fun (i : ℕ) _ ↦
                (sub_mul (b : ZMod (p ^ v)) (i : ZMod (p ^ v)) (d : ZMod (p ^ v))).symm,
              Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
            ring
        _ = 0 := by rw [hprod, mul_zero, mul_zero]
  rcases eq_or_ne X 0 with h0 | h0
  · rw [h0]
    exact dvd_zero _
  · have hX0 : X.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    rw [Int.natCast_dvd]
    apply (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero n) hX0).mp
    intro p hp
    rw [← hp.pow_dvd_iff_le_factorization hX0]
    exact Int.natCast_dvd.mp (key p hp)

/-- **C67** (§3.2 caveat, Eisenstein example): `(1 - 1844² t)^{203/1844} ∈ ℤ[[t]]`; the
coefficient of `tⁿ` is `binom(203/1844, n) (-1844²)ⁿ`. -/
theorem eisenstein_example (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) =
      (∏ i ∈ Finset.range n, ((203 : ℚ) / 1844 - i)) / n.factorial * (-(1844 : ℚ) ^ 2) ^ n := by
  obtain ⟨c, hc⟩ := factorial_dvd_pow_mul_prod 203 1844 n
  refine ⟨(-1) ^ n * c, ?_⟩
  have hcQ : ((1844 : ℚ) ^ n * ∏ i ∈ Finset.range n, (203 - (i : ℚ) * 1844)) =
      n.factorial * c := by
    exact_mod_cast hc
  have hprod : ∏ i ∈ Finset.range n, ((203 : ℚ) / 1844 - i) =
      (∏ i ∈ Finset.range n, (203 - (i : ℚ) * 1844)) / 1844 ^ n := by
    rw [show (1844 : ℚ) ^ n = ∏ _i ∈ Finset.range n, (1844 : ℚ) by simp,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
  have hpow : (-(1844 : ℚ) ^ 2) ^ n = (-1) ^ n * ((1844 : ℚ) ^ n) ^ 2 := by
    rw [neg_pow, pow_right_comm]
  have hy : (1844 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hprod, hpow]
  generalize (1844 : ℚ) ^ n = y at hcQ hy ⊢
  generalize (∏ i ∈ Finset.range n, (203 - (i : ℚ) * 1844)) = P at hcQ ⊢
  field_simp
  push_cast
  linear_combination (-(-1) ^ n) * hcQ

end Ising3D
