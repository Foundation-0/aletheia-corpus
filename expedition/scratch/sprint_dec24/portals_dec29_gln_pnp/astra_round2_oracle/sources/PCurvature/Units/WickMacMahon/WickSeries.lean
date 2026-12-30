import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.TameSeries.Main
import PCurvature.Units.WickMacMahon.MasterTheorem

namespace PCurvatureTheory.Diag.Wick
open MvPolynomial Finset Action
open scoped Nat
variable {p : ℕ} [Fact p.Prime] [Fact (p ≠ 2)] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem op_monomial (m : ι ⊕ ι →₀ ℕ) (c : ℂ_[p]) : op (monomial m c) =
    c • diffOp ℂ_[p] (Finsupp.equivFunOnFinite.symm fun i => m (.inl i)) (Finsupp.equivFunOnFinite.symm fun i => m (.inr i)) := by
  have : monomial m c = c • basisMonomials _ ℂ_[p] m := by simp [smul_monomial]
  rw [this, map_smul, op, Module.Basis.constr_basis]

theorem geo_monomial : GeoOp fun m : ι ⊕ ι →₀ ℕ => op (monomial m (dworkPi p ^ ∑ i, m (.inr i))⁻¹) := by
  classical
  have : Geo fun z : (ι ⊕ ι →₀ ℕ) × (ι →₀ ℕ) × (ι →₀ ℕ) => if ∀ i, z.2.1 i + z.1 (.inl i) = z.2.2 i + z.1 (.inr i) then
      ∏ i, ((z.1 (.inr i))! : ℂ_[p]) / dworkPi p ^ z.1 (.inr i) * ((z.2.1 i).choose (z.1 (.inr i)) : ℂ_[p]) else 0 :=
    .ite (.all fun i => .eq (by fun_prop) (by fun_prop))
      (.finset_prod _ fun i => .mul (.factorial_div_pow (by fun_prop)) (.choose (by fun_prop) (by fun_prop))) (.const 0)
  refine this.congr fun ⟨m, a, b⟩ => ?_
  have e : monomial a (1 : ℂ_[p]) = basisMonomials _ _ a := by simp
  simp only [op_monomial, LinearMap.smul_apply, diffOp, e, Module.Basis.constr_basis]
  simp only [coeff_smul, coeff_monomial, Finsupp.ext_iff, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.coe_equivFunOnFinite_symm,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, smul_eq_mul, mul_ite, mul_zero]
  by_cases! h : ∀ i, m (.inr i) ≤ a i
  · exact if_congr (forall_congr' fun i => by have := h i; omega) (by ring) rfl
  · obtain ⟨i, hi⟩ := h
    have : ∏ i, ((a i).choose (m (.inr i)) : ℂ_[p]) = 0 := prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
    simp [this]

theorem geo_moment : Geo fun m : κ ⊕ κ →₀ ℕ => (moment m : ℂ_[p]) / dworkPi p ^ ∑ a, m (.inl a) := by
  simp only [moment, Nat.cast_prod, ← prod_pow_eq_pow_sum, ← prod_div_distrib, Nat.cast_ite, ite_div, Nat.cast_zero, zero_div]
  exact .finset_prod _ fun a => .ite (.eq (by fun_prop) (by fun_prop)) (.factorial_div_pow (by fun_prop)) (.const 0)

theorem lin_combo (m : J → ι →₀ ℕ) : Lin fun ν : J → ℕ => ∑ j, ν j • m j :=
  .sum _ fun j => .finsupp fun i => (Lin.apply j).mul_const (m j i)

theorem sum_combo (m : J → ι →₀ ℕ) (ν : J → ℕ) (e : κ → ι) : ∑ a, (∑ j, ν j • m j) (e a) = ∑ j, (∑ a, m j (e a)) * ν j := by
  simp [sum_mul, mul_comm (ν _)]; exact sum_comm

theorem geo_wick (μ : J → κ ⊕ κ →₀ ℕ) (m : J → ι ⊕ ι →₀ ℕ) (r : J → PowerSeries ℂ_[p]) (hr : ∀ j, Tame (ι := Unit) (r j))
    (hμ : ∀ j, ∑ a, μ j (.inl a) = 1) (k : ℕ) :
    GeoOp fun z : ℕ × ℕ => (((k + z.1)! : ℂ_[p])⁻¹ * (z.1 ! : ℂ_[p])⁻¹) • op (PowerSeries.coeff z.2 (wick
      ((∑ j, monomial (μ j) (PowerSeries.C (monomial (m j) (dworkPi p / dworkPi p ^ ∑ i, m j (.inr i))) * (r j).map C)) ^ z.1))) := by
  classical
  have hs : GeoPred p fun z : (ℕ × ℕ) × (J → ℕ) => z.2 ∈ piAntidiag univ z.1.1 :=
    (GeoPred.eq (Lin.sum univ Lin.id.snd.eval) Lin.id.fst.fst).congr (by simp)
  have hc : Geo fun z : (ℕ × ℕ) × (J → ℕ) => (∏ j, dworkPi p ^ z.2 j / ((z.2 j)! : ℂ_[p])) *
      ((moment (∑ j, z.2 j • μ j) : ℂ_[p]) / dworkPi p ^ ∑ a, (∑ j, z.2 j • μ j) (.inl a)) *
      (dworkPi p ^ (k + z.1.1) / ((k + z.1.1)! : ℂ_[p]) / dworkPi p ^ k) * PowerSeries.coeff z.1.2 (∏ j, r j ^ z.2 j) :=
    (((Geo.finset_prod _ fun j => .pow_div_factorial (Lin.id.snd.eval j)).mul (geo_moment.comp ((lin_combo μ).comp Lin.id.snd))).mul
      ((Geo.pow_div_factorial (by fun_prop)).div_const _)).mul
      ((GeoFam.prod univ fun j => (hr j).fam (Lin.id.snd.eval j)).coeff (Lin.id.fst.snd.single ()))
  have := (geo_monomial.comp ((lin_combo m).comp Lin.id.snd)).smul hc
  generalize hF : (fun z : (ℕ × ℕ) × (J → ℕ) => (_ : ℂ_[p]) • op (_ : Symb ℂ_[p] ι)) = F at this
  refine (GeoOp.sum (s := fun z : ℕ × ℕ => piAntidiag univ z.1) (F := fun x y => F (x, y)) hs this).congr fun ⟨n, e⟩ => ?_
  rw [sum_pow_eq_sum_piAntidiag]
  simp only [map_sum, smul_sum, ← nsmul_eq_mul, map_nsmul]
  refine sum_congr rfl fun ν hν => ?_
  obtain rfl : ∑ j, ν j = n := (mem_piAntidiag.1 hν).1
  simp only [monomial_pow, ← monomial_sum_prod, wick_monomial, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, ← nsmul_eq_mul', map_nsmul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm _ (C _), C_mul_monomial]
  simp only [← hF, op_monomial, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, sum_combo, hμ, one_mul]
  congr 1
  simp only [div_pow, prod_div_distrib, ← pow_mul, prod_pow_eq_pow_sum, ← Nat.multinomial_spec univ ν, Nat.cast_mul, Nat.cast_prod, pow_add]
  have := dworkPi_ne_zero p
  have : (Nat.multinomial univ ν : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
  field_simp

end PCurvatureTheory.Diag.Wick
