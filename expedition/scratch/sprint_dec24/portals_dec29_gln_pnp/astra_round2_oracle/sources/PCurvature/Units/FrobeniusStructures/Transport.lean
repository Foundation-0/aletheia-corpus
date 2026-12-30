import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.FrobeniusStructures.Overconvergence

namespace PCurvatureTheory.Diag.Lift
open Polynomial Frob Matrix PowerSeries.WithPiTopology
open scoped PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {T : Sys ℤ_[p] ι} {c : ℤ_[p]} {α : ℂ_[p]}

theorem horizontal_frobenius (Φ : Crystal T) (I : Inside T.q α) :
    Hor (conn T (around α X)) (conn T (around α (X ^ p))) (Φ.g.map (expansion α)) := Matrix.ext fun i j => by
  have x (a b) := I.expands (Φ.overconvergent a b)
  have y := Expands.coe I.le
  have e := congr($(Φ.equation_iter 1) i j)
  simp only [show Φ.iter 1 = Φ.g by simp [Crystal.iter], Sys.expand, pow_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_apply,
    map_apply, smul_eq_mul, Matrix.zero_apply] at e
  have z := (e ▸ ((y _).mul (((y _).mul (x i j).derivative).sub (.sum I.le fun k => (y _).mul (x k j)))).add
    ((y _).mul (.sum I.le fun k => (x i k).mul (y _))) : Expands α 0 _).unique (.zero I.le)
  have u := isUnit_around I
  have v := isUnit_around (Q := expand _ p T.q) ⟨I.le, by simpa using I.frob.norm⟩
  simp only [Matrix.sub_apply, mul_apply, conn, of_apply, map_apply, aeval_algHom_apply, aeval_X_left_apply, derivative_around, derivative_X,
    ← comp_eq_aeval, ← expand_eq_comp_X_pow, derivative_X_pow, map_one, one_mul, C_eq_natCast, comp_X]
  generalize (p : ℤ_[p][X]) * X ^ (p - 1) = d at z ⊢
  simp only [map_mul, mul_assoc, mul_left_comm (expansion α (Φ.g i _)), ← Finset.mul_sum] at z ⊢
  have a := Ring.mul_inverse_cancel _ u
  have b := Ring.mul_inverse_cancel _ v
  grind

theorem horizontal_fund (I : Inside T.q α) {n : ℕ} (hn : n ≠ 0) :
    Hor (conn T (.C α + .X ^ n)) 0 ((T.near I).fund.map (PowerSeries.expand n hn)) := Matrix.ext fun i j => by
  have a (P : ℤ_[p][X]) : aeval (.C α + .X ^ n : ℂ_[p]⟦X⟧) P = (around α P).expand n hn := by
    simpa [PowerSeries.expand_C, around] using aeval_algHom_apply ((PowerSeries.expand n hn).restrictScalars ℤ_[p]) (.C α + .X : ℂ_[p]⟦X⟧) P
  have s := congr(PowerSeries.expand n hn $(Sys.solves_iff.1 (T.near I).solves_fund i j))
  generalize (T.near I).fund = Y at s ⊢
  simp only [Sys.near, Sys.shift, Sys.map, map_apply, ← around_eq, map_mul, map_sum] at s
  simp [mul_apply, conn, a, mul_assoc, ← Finset.mul_sum, ← s, Ring.inverse_mul_cancel_left _ _ ((isUnit_around I).map (PowerSeries.expand n hn)),
    Fund.derivative_expand]

theorem det_ne_zero {E : Matrix ι ι ℂ_[p]} (h : ∀ i j, ‖(E - 1) i j‖ ≤ ‖(p : ℂ_[p])‖) : E.det ≠ 0 := fun z => by
  obtain ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have p0 : 0 < ‖(p : ℂ_[p])‖ := by simpa using hp.out.ne_zero
  have := norm_mulVec_le (M := (p : ℂ_[p])⁻¹ • (E - 1)) (fun i j => by rw [Matrix.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ p0]; exact h i j) v
  rw [smul_mulVec, sub_mulVec, e, one_mulVec, zero_sub, norm_smul, norm_neg, norm_inv, mul_le_iff_le_one_left (norm_pos_iff.2 n), inv_le_one₀ p0] at this
  exact this.not_gt norm_p_lt

variable [Fact (p ≠ 2)]

theorem exists_transport (e : algebraMap _ _ c = α) {U V : ℤ_[p][X]} (I : Inside (T.q.comp U) α) (J : Inside (T.q.comp V) α)
    (d : (p : ℤ_[p][X]) ∣ V - U) : ∃ E, Hor (conn T (around α V)) (conn T (around α U)) E ∧ (∀ i j, GeoSeries (E i j)) ∧
      (E.map PowerSeries.constantCoeff).det ≠ 0 := by
  obtain ⟨D, d⟩ := d
  have a (P U : ℤ_[p][X]) : aeval (around α U) P = around α (P.comp U) := by rw [aeval_algHom_apply, comp_eq_aeval]
  have v : around α V = (p : ℂ_[p]⟦X⟧) * around α D + around α U := by rw [sub_eq_iff_eq_add.1 d]; simp
  choose E s n g using fun i j => exists_sum I e D fun n => (higher T.q T.A n i j).comp U
  choose F t _ using fun i j => exists_sum I e D fun n => (higher T.q T.A (n + 1) i j).comp U
  refine ⟨.of E, v ▸ horizontal_taylor T (E₁ := .of fun i j => Ring.inverse (around α (T.q.comp U)) * F i j) (a .. ▸ isUnit_around I)
    (v ▸ a .. ▸ isUnit_around J) (by simpa only [jet, a, of_apply] using s) fun i j => ?_, fun i j => g i j (T.deg * U.natDegree) fun n => ?_,
    det_ne_zero fun i j => ?_⟩
  · refine ((t i j).mul_left _).congr_fun fun n => ?_
    simp only [jet, a]; ring
  · grw [natDegree_comp_le, natDegree_higher_le T.natDegree_q_lt.le fun i j => (T.natDegree_A_lt i j).le, mul_assoc]
  · by_cases h : i = j <;> simpa [higher, one_apply, h] using (n i j).const

theorem hasFrobenius_near (Φ : Crystal T) (e : algebraMap _ _ c = α) (I : Inside T.q α) : HasFrobenius (T.near I).fund := by
  obtain ⟨E, h, g, d⟩ := exists_transport (T := T) e (U := X ^ p) (V := C c + (X - C c) ^ p) ⟨I.le, by simpa [aeval_comp] using I.frob.norm⟩
    ⟨I.le, by simpa [aeval_comp, e, hp.out.ne_zero] using I.norm⟩ (by convert dvd_pow_sub_expand (X - C c) using 1; simp; ring)
  have u : Φ.g.map (expansion α) * Φ.ginv.map (expansion α) = 1 := by
    rw [← I.map_expansion_mul Φ.overconvergent Φ.overconvergent_inverse, Φ.mul_inverse₂]
    exact Matrix.map_one _ I.expansionHom.map_zero I.expansionHom.map_one
  rw [show around α (C c + (X - C c) ^ p) = .C α + .X ^ p by simp [around_C, around_X, e]] at h
  have y : Hor (conn T (around α X)) 0 (T.near I).fund := by simpa [around_X, PowerSeries.expand_one] using horizontal_fund I one_ne_zero
  refine ⟨E * Φ.ginv.map (expansion α), GeoSeries.matrix_mul g fun a b => geoSeries_expansion I e (Φ.overconvergent_inverse a b), ?_, ?_⟩
  · rw [Matrix.map_mul, det_mul]
    exact mul_ne_zero d (det_ne_zero_of_left_inverse (B := (Φ.g.map (expansion α)).map PowerSeries.constantCoeff)
      (by rw [← Matrix.map_mul, u, Matrix.map_one _ (map_zero _) (map_one _)]))
  · refine (((h.mul ((horizontal_frobenius Φ I).inv u)).mul y).unique (horizontal_fund I hp.out.ne_zero)
      (by ext; simp [PowerSeries.constantCoeff_expand, Sys.constantCoeff_fund_apply])).trans ?_
    rw [Matrix.map_mul, Sys.constantCoeff_fund, mul_one]; rfl

end PCurvatureTheory.Diag.Lift
