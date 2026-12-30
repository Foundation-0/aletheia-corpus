import PCurvature.Frobenius.Overconvergent.Iterates

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Frob IsUltrametricDist
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {α : ℂ_[p]} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {T : Sys ℤ_[p] ι}

namespace Value

theorem solves_mul {R : Type} [CommRing R] {S S' : Sys R ι} {E : Matrix ι ι R⟦X⟧} (h : S'.Solves E) (g : Matrix ι ι R⟦X⟧) : S.Solves (g * E) ↔
    ((S'.q : R⟦X⟧) • ((S.q : R⟦X⟧) • g.map (PowerSeries.derivative (R := R)) - S.A.map (fun a : R[X] => (a : R⟦X⟧)) * g) +
      (S.q : R⟦X⟧) • (g * S'.A.map fun a : R[X] => (a : R⟦X⟧))) * E = 0 := by
  rw [Sys.Solves, ← sub_eq_zero, ← S'.isUnit_coe_q.smul_eq_zero, Fund.deriv_mul]
  unfold Sys.Solves at h
  refine Eq.congr_left ?_
  simp only [add_mul, sub_mul, Matrix.smul_mul, mul_assoc, ← h, Matrix.mul_smul, smul_add, smul_sub, smul_smul, mul_comm (S.q : R⟦X⟧)]
  abel

theorem solves_expand {R : Type} [CommRing R] {S : Sys R ι} {Y : Matrix ι ι R⟦X⟧} (h : S.Solves Y) {Q : ℕ} (Q0 : Q ≠ 0) :
    (S.expand Q Q0).Solves (Y.map (PowerSeries.expand Q Q0)) := Sys.solves_iff.2 fun i j => by
  have e := congr(PowerSeries.expand Q Q0 $(Sys.solves_iff.1 h i j))
  have c : ((Q : R[X]) : R⟦X⟧) = Q := map_natCast coeToPowerSeries.ringHom Q
  simp only [map_mul, map_sum] at e
  simp [Sys.expand, Fund.coe_expand _ Q0, Fund.derivative_expand, c, mul_assoc, ← Finset.mul_sum, ← e]
  ring

theorem fund_pull {Q : ℕ} (Q0 : Q ≠ 0) (e : α ^ Q = α) (h h') : (((T.map (algebraMap ℤ_[p] ℂ_[p])).expand Q Q0).shift α h').fund =
    ((T.map (algebraMap ℤ_[p] ℂ_[p])).shift α h).fund.map (powerPull α Q) := by
  have s := Sys.solves_iff.1 ((T.map (algebraMap ℤ_[p] ℂ_[p])).shift α h).solves_fund
  refine (Sys.Solves.eq_fund (Sys.solves_iff.2 fun i j => ?_) (by ext; simp [constantCoeff_powerPull, Sys.constantCoeff_fund_apply])).symm
  generalize Sys.fund (R := ℂ_[p]) (ι := ι) _ = Z at s ⊢
  have s := congr(powerPull α Q $(s i j))
  have a (P) : powerPull α Q (around α P) = around α (expand _ Q P) := by simpa only [e] using powerPull_around α Q P
  have c : ((Q : ℂ_[p][X]) : ℂ_[p]⟦X⟧) = Q := map_natCast coeToPowerSeries.ringHom Q
  simp only [Sys.shift, Sys.map, map_apply, ← around_eq, map_mul, map_sum, a] at s
  simp only [Sys.shift, Sys.map, Sys.expand, map_apply, Matrix.smul_apply, smul_eq_mul, taylor_mul, Polynomial.coe_mul, ← map_expand, ← around_eq, derivative_powerPull,
    mul_assoc, ← Finset.mul_sum, ← s]
  simp [taylor_apply, c]
  ring

theorem coeff_pow_self {u : ℂ_[p]⟦X⟧} (h : u.constantCoeff = 0) (k : ℕ) : (u ^ k).coeff k = u.coeff 1 ^ k := by
  obtain ⟨v, rfl⟩ := PowerSeries.X_dvd_iff.2 h
  simp [mul_pow, PowerSeries.coeff_X_pow_mul']

theorem norm_pull_le {Q k : ℕ} {M : ℝ} {y : ℂ_[p]⟦X⟧} (h : ‖α‖ ≤ 1) (d : p ∣ Q) (k0 : k ≠ 0) (low : ∀ i < k, ‖y.coeff i‖ ≤ 1) (top : ‖y.coeff k‖ ≤ M)
    (i) (l : i ≤ k) : ‖(powerPull α Q y).coeff i‖ ≤ max 1 (M * ‖(p : ℂ_[p])‖) := norm_coeff_powerPull_le fun e => by
  obtain a | a := lt_or_ge e k
  · exact le_max_of_le_left ((norm_mul_le_of_le (low e a) ((normLe_powerMap h Q).pow e i)).trans_eq (mul_one 1))
  obtain b | b := lt_or_ge i e
  · simp [PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (constantCoeff_powerMap α Q)) e) i b]
  obtain ⟨rfl, rfl⟩ : e = k ∧ i = k := by omega
  have c : (powerMap α Q).coeff 1 = Q * α ^ (Q - 1) := by
    have := congr(PowerSeries.coeff 0 $(derivative_powerMap α Q))
    rw [PowerSeries.coeff_derivative] at this; simpa using this
  refine le_max_of_le_right (norm_mul_le_of_le top ?_)
  rw [coeff_pow_self (constantCoeff_powerMap α Q), norm_pow]
  refine (pow_le_of_le_one (norm_nonneg _) (normLe_powerMap h Q 1) k0).trans ?_
  obtain ⟨r, rfl⟩ := d
  rw [c, Nat.cast_mul, norm_mul, norm_mul, norm_pow]
  grw [h, norm_natCast_le_one ℂ_[p] r]; simp

variable (p) in
def integral : Subring ℂ_[p]⟦X⟧ where
  carrier := {y | NormLe 1 y}
  zero_mem' := NormLe.zero zero_le_one
  one_mem' := NormLe.one
  add_mem' := NormLe.add
  mul_mem' := NormLe.mul'
  neg_mem' := NormLe.neg

theorem inv_mem {R : Type} [CommRing R] (S : Subring R) {Z : Matrix ι ι R} (h : ∀ a b, Z a b ∈ S) (u : IsUnit Z) (a b) : Z.det ∈ S ∧ Z.det * Z⁻¹ a b ∈ S := by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.mul_inverse_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 u)]
  obtain ⟨N, rfl⟩ : ∃ N, S.subtype.mapMatrix N = Z := ⟨fun a b => ⟨_, h a b⟩, rfl⟩
  rw [← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨N.det.2, (N.adjugate a b).2⟩

end Value
open Value

def Sys.near (T : Sys ℤ_[p] ι) (h : Inside T.q α) : Sys ℂ_[p] ι :=
  (T.map (algebraMap ℤ_[p] ℂ_[p])).shift α (by simpa [Sys.map] using norm_ne_zero_iff.1 (h.norm.trans_ne one_ne_zero))

namespace Crystal
variable (Φ : Crystal T)

theorem equation_iter (n : ℕ) : ((T.expand (p ^ n) (NeZero.ne _)).q : ℤ_[p]⟦X⟧) •
    ((T.q : ℤ_[p]⟦X⟧) • (Φ.iter n).map (PowerSeries.derivative (R := ℤ_[p])) - T.A.map (fun a : ℤ_[p][X] => (a : ℤ_[p]⟦X⟧)) * Φ.iter n) +
      (T.q : ℤ_[p]⟦X⟧) • (Φ.iter n * (T.expand (p ^ n) (NeZero.ne _)).A.map fun a : ℤ_[p][X] => (a : ℤ_[p]⟦X⟧)) = 0 := by
  refine (IsUnit.mul_left_eq_zero ?_).1 ((solves_mul (solves_expand Φ.solves _) _).1 (Φ.horizontal_iter n ▸ Φ.solves.mul_const _))
  refine IsUnit.map (PowerSeries.expand (R := ℤ_[p]) (p ^ n) (NeZero.ne _)).mapMatrix (x := Φ.Y) ?_
  rw [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, Φ.initial]; simp

theorem horizontal_near (h : Inside T.q α) (e : α ^ p ^ n = α) :
    (Φ.iter n).map (expansion α) * (T.near h).fund.map (powerPull α (p ^ n)) = (T.near h).fund * (Φ.frob n α).map PowerSeries.C := by
  have u : Inside (T.expand (p ^ n) (NeZero.ne _)).q α := ⟨h.le, by simpa [Sys.expand, e] using h.norm⟩
  have m : (T.expand (p ^ n) (NeZero.ne _)).map (algebraMap ℤ_[p] ℂ_[p]) = (T.map (algebraMap ℤ_[p] ℂ_[p])).expand (p ^ n) (NeZero.ne _) := by
    simp only [Sys.map, Sys.expand, map_expand]; congr 1; ext1 i j; simp [map_expand]
  have z : (Sys.near _ u).fund = (T.near h).fund.map (powerPull α (p ^ n)) := by simp only [Sys.near, m]; exact fund_pull _ e _ _
  have x (a b) := h.expands (Φ.overconvergent_iter n a b)
  have c := Expands.coe h.le
  have s : (T.near h).Solves ((Φ.iter n).map (expansion α) * (Sys.near _ u).fund) := by
    refine (solves_mul (Sys.solves_fund _) _).2 (mul_eq_zero_of_left (Matrix.ext fun a b => ?_) _)
    refine Expands.unique (f := (0 : Matrix ι ι ℤ_[p]⟦X⟧) a b) ?_ (.zero h.le)
    rw [← Φ.equation_iter n]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply, map_apply, smul_eq_mul, Sys.near, Sys.shift, Sys.map, ← around_eq]
    exact ((c _).mul (((c _).mul (x a b).derivative).sub (.sum h.le fun k => (c _).mul (x k b)))).add ((c _).mul (.sum h.le fun k => (x a k).mul (c _)))
  rw [← z, s.eq_fund_mul, Matrix.map_mul, Sys.constantCoeff_fund, mul_one, Φ.frob_eq h]
  congr 2; ext a b
  exact h.constantCoeff_expansion (Φ.overconvergent_iter n a b)

include Φ in
theorem normLe_fund (h : Inside T.q α) (n0 : 0 < n) (e : α ^ p ^ n = α) (a b) : NormLe 1 ((T.near h).fund a b) := fun k => by
  have eq := congr($(Φ.horizontal_near h e) * (Φ.frob n α)⁻¹.map PowerSeries.C)
  rw [mul_assoc (T.near h).fund, ← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (Φ.isUnit_frob h n)),
    Matrix.map_one _ (map_zero _) (map_one _), mul_one] at eq
  induction k using Nat.strong_induction_on generalizing a b with | _ k ih
  obtain rfl | k0 := eq_or_ne k 0
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Sys.constantCoeff_fund_apply, one_apply]; split <;> simp
  generalize (T.near h).fund = Z at *
  have : Nonempty ι := ⟨a⟩
  obtain ⟨⟨i, j⟩, top⟩ := Finite.exists_max fun c : ι × ι => ‖(Z c.1 c.2).coeff k‖
  have : ‖(Z i j).coeff k‖ ≤ max 1 (‖(Z i j).coeff k‖ * ‖(p : ℂ_[p])‖) := by
    conv_lhs => rw [← eq]
    simp only [mul_apply, Finset.sum_mul, map_sum, map_apply]
    refine norm_sum_le_of_forall_le_of_nonneg (by simp) fun s _ => norm_sum_le_of_forall_le_of_nonneg (by simp) fun r _ => ?_
    rw [mul_right_comm]
    exact (((h.normLe_expansion (Φ.overconvergent_iter n i r)).mul' (.C (Φ.norm_inv_frob_le h n s j))).coeff_mul_le
      (norm_pull_le h.le (dvd_pow_self p n0.ne') k0 (fun l lt => ih l lt r s) (top (r, s)))).trans_eq (one_mul _)
  exact (top (a, b)).trans ((le_max_iff.1 this).elim id fun l => by nlinarith [norm_p_lt (p := p)])

include Φ in
theorem normLe_inv_fund (h : Inside T.q α) (n0 : 0 < n) (e : α ^ p ^ n = α) (a b) : NormLe 1 ((T.near h).fund⁻¹ a b) := by
  obtain ⟨d, m⟩ := Value.inv_mem (integral p) (Z := (T.near h).fund) (Φ.normLe_fund h n0 e) (Sys.isUnit_fund _) a b
  exact NormLe.cancel (u := (T.near h).fund.det) d (by rw [RingHom.map_det, RingHom.mapMatrix_apply, Sys.constantCoeff_fund, det_one, norm_one]) m

end Crystal
end PCurvatureTheory
