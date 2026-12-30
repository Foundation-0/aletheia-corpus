import PCurvature.AbelianIntegrals.DivisorMultiplication

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries
open scoped LaurentSeries
variable {K : Type} [Field K] [CharZero K] {g : ℕ}

def wt (α : Fin g →₀ ℕ) : ℕ := ∑ i, α i * (i + 1)

theorem wt_le (α : Fin g →₀ ℕ) : wt α ≤ g * α.degree := by
  rw [Finsupp.degree_eq_sum, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ i.2

theorem wt_single (i : Fin g) (n : ℕ) : wt (.single i n) = n * (i + 1) := by simp [wt, Finsupp.single_apply]

def tw : MvPowerSeries (Fin g) K →+* MvPowerSeries (Fin g) K⸨X⸩ := (rescale fun i : Fin g => HahnSeries.single (-(i + 1 : ℕ) : ℤ) 1).comp up

theorem coeff_tw (b : MvPowerSeries (Fin g) K) (α) : coeff α (tw b) = HahnSeries.single (-wt α : ℤ) (coeff α b) := by
  have (s : Finset (Fin g)) : ∏ i ∈ s, HahnSeries.single (-(i + 1 : ℕ) : ℤ) (1 : K) ^ α i = HahnSeries.single (-(∑ i ∈ s, α i * (i + 1) : ℕ) : ℤ) 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => rw [Finset.prod_cons, ih, Finset.sum_cons, HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]; congr 2; push_cast; ring
  rw [tw, RingHom.comp_apply, coeff_rescale, Finsupp.prod_pow, this, coeff_up, HahnSeries.single_mul_single, add_zero, one_mul, wt]

theorem coeff_co_tw (h : K⸨X⸩) (b : MvPowerSeries (Fin g) K) (k α) : coeff α (co k (C h * tw b)) = h.coeff (k + wt α) * coeff α b := by
  rw [coeff_co, coeff_C_mul, coeff_tw, HahnSeries.coeff_mul_single, sub_neg_eq_add]

theorem ev_pol_X : ev (pol X) = tw (1 - ∑ i, X i : MvPowerSeries (Fin g) K) := by
  rw [ev_pol, map_sub, map_one, map_sum]
  congr 2 with i α : 2
  rw [coeff_tw, xp, coeff_mul_C, coeff_up, coeff_X]
  split_ifs with h <;> simp [h, wt_single]

section
variable {μ : Fin g → MvPowerSeries (Fin g) K} (h : ∀ j, constantCoeff (μ j) = 0)
include h

theorem hasSubst_up : HasSubst fun j => up (μ j) := hasSubst_of_constantCoeff_zero (by simp [constantCoeff_up, h])

theorem subst_co (k) (f : MvPowerSeries (Fin g) K⸨X⸩) : subst μ (co k f) = co k (subst (fun j => up (μ j)) f) := by
  ext e
  rw [coeff_co, coeff_subst (hasSubst_of_constantCoeff_zero h), coeff_subst (hasSubst_up h)]
  refine Eq.trans (finsum_congr fun d => ?_) (map_finsum (HahnSeries.coeff.addMonoidHom k) (coeff_subst_finite (hasSubst_up h) f e)).symm
  simp only [← map_pow, ← map_finsuppProd, coeff_up, smul_eq_mul, HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_mul_single_zero, coeff_co]

theorem subst_ev_pol : subst (fun j => up (μ j)) (ev (pol (X : Fin g → MvPowerSeries (Fin g) K))) = ev (pol μ) := by
  have h2 := hasSubst_up h
  rw [ev_pol, ev_pol, ← coe_substAlgHom h2, map_sub, map_one, map_sum]
  simp only [map_mul, coe_substAlgHom, xp, subst_C, show ∀ i, up (X i : MvPowerSeries (Fin g) K) = X i from map_X _, subst_X h2, subst_mul h2]

theorem subst_integral (w : PowerSeries K) :
    subst μ (integral w (ev (pol (X : Fin g → MvPowerSeries (Fin g) K)))) = integral w (ev (pol μ)) := by
  have h2 := hasSubst_up h
  rw [integral, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h), map_neg, coe_substAlgHom, subst_co h, subst_mul h2, subst_C,
    subst_Log h2 (constantCoeff_ev_pol (by simp)), integral, subst_ev_pol h]

end

variable (K g) in
def geom : MvPowerSeries (Fin g) K := (1 - ∑ i, X i)⁻¹

theorem mul_geom : (1 - ∑ i, X i) * geom K g = 1 := MvPowerSeries.mul_inv_cancel _ (by simp)

variable (K g) in
def newton : MvPowerSeries (Fin g) K := ∑ i : Fin g, (i + 1 : ℕ) • (X i * geom K g)

theorem coeff_X_mul (i : Fin g) (f : MvPowerSeries (Fin g) K) (α) : coeff α (X i * f) = if α i = 0 then 0 else coeff (α - .single i 1) f := by
  simp [X_def, coeff_monomial_mul, Nat.one_le_iff_ne_zero]

theorem coeff_integral (u : PowerSeries K) (α : Fin g →₀ ℕ) :
    coeff α (integral (PowerSeries.derivative u) (ev (pol X))) = PowerSeries.coeff (wt α) u * coeff α (newton K g) := by
  have f1 : constantCoeff (1 - ∑ i, X i : MvPowerSeries (Fin g) K) = 1 := by simp
  have hl : Log (tw (1 - ∑ i, X i : MvPowerSeries (Fin g) K)) = tw (Log (1 - ∑ i, X i)) := by
    simp only [tw, RingHom.comp_apply, rescale_eq_subst]
    rw [← subst_Log (.smul_X _) (by rw [constantCoeff_up, f1]; rfl), up, map_Log _ f1]
  have hd (i) : geom K g = -pderiv i (Log (1 - ∑ i, X i)) := mul_left_cancel₀ (ne_zero_of_one f1) <| by
    rw [mul_geom, mul_neg, mul_pderiv_Log f1]; simp [pderiv_X]
  rw [integral, ev_pol_X, hl, map_neg, coeff_co_tw]
  generalize Log (1 - ∑ i, X i : MvPowerSeries (Fin g) K) = l at hd
  have euler (i) : coeff α (X i * geom K g) = -(α i * coeff α l) := by
    rw [coeff_X_mul]
    split_ifs with h
    · simp [h]
    · rw [hd i, map_neg, coeff_pderiv, tsub_add_cancel_of_le (by simpa [Nat.one_le_iff_ne_zero])]
      simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h), mul_comm]
  have : coeff α (newton K g) = -(wt α * coeff α l) := by
    simp only [newton, map_sum, map_nsmul, euler, wt, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul]; push_cast; ring
  rw [this]
  obtain _ | n := wt α
  · simp [PowerSeries.coeff_coe]
  · rw [show (-1 + (n + 1 : ℕ) : ℤ) = n by omega, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]; push_cast; ring

theorem isIntegral_newton (α) : IsIntegral ℤ (coeff α (newton K g)) := by
  obtain ⟨b, hb⟩ := (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - ∑ i, X i : MvPowerSeries (Fin g) ℤ)).exists_left_inv
  have h : geom K g = map (algebraMap ℤ K) b :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (by simpa using congrArg (map (algebraMap ℤ K)) hb)
  have : newton K g = map (algebraMap ℤ K) (∑ i : Fin g, (i + 1 : ℕ) • (X i * b)) := by simp [newton, h]
  rw [this, coeff_map]
  exact isIntegral_algebraMap

theorem coeff_newton_single (n : ℕ) : coeff (.single 0 n) (newton K (g + 1)) = if n = 0 then 0 else 1 := by
  have step (n : ℕ) : coeff (.single 0 n) (geom K (g + 1)) = 1 := by
    induction n with
    | zero => simp [geom]
    | succ n ih =>
      have := congrArg (coeff (.single 0 (n + 1))) (mul_geom (K := K) (g := g + 1))
      rw [sub_mul, Finset.sum_mul] at this
      simpa [coeff_X_mul, Fin.sum_univ_succ, coeff_one, ih, sub_eq_zero] using this
  simp only [newton, map_sum, map_nsmul, coeff_X_mul, Fin.sum_univ_succ, map_add, ← Finsupp.single_tsub, step]
  simp

end PCurvatureTheory.Abel
