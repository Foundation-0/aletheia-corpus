import PCurvature.Frobenius.Overconvergent.FixedPoint

noncomputable section
namespace PCurvatureTheory.Crystal
open Polynomial Matrix
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {T : Sys ℤ_[p] ι}

theorem exists_approx (Φ : Crystal T) {n : ℕ} (hn : 0 < n) {α : ℂ_[p]} (hα : α ∈ T.points n) {S : Sys ℂ_[p] ι}
    (hS : T.map (algebraMap ℤ_[p] ℂ_[p]) = S) (h h') :
    let Z := (S.shift α h).fund
    let Z' := ((S.expand (p ^ n) (NeZero.ne _)).shift α h').fund
    let t (a : ℤ_[p][X]) : ℂ_[p]⟦X⟧ := (taylor α (a.map (algebraMap ℤ_[p] ℂ_[p])) : ℂ_[p][X])
    (∀ i j l, ‖(Z i j).coeff l‖ ≤ 1) ∧ (∀ i j l, ‖(Z' i j).coeff l‖ ≤ 1) ∧ IsUnit (Φ.frob n 0) ∧ IsUnit (Φ.frob n α) ∧
    ∃ (P : Matrix ι ι ℤ_[p]) (C : ℕ), P.map (algebraMap ℤ_[p] ℂ_[p]) = Φ.frob n 0 ∧
    ∀ m : ℕ, ∃ k ≤ C * m, ∃ G : Matrix ι ι ℤ_[p][X], ∀ i j, (G i j).natDegree ≤ C * m ∧
      (p : ℤ_[p]⟦X⟧) ^ m ∣ (T.q : ℤ_[p]⟦X⟧) ^ k * PowerSeries.expand (p ^ n) (NeZero.ne _) (Φ.Y i j) -
        (G.map (fun a : ℤ_[p][X] => (a : ℤ_[p]⟦X⟧)) * Φ.Y * P.map (PowerSeries.C (R := ℤ_[p]))) i j ∧
      ∀ l, ‖(t T.q ^ k * (Z' * (Φ.frob n α)⁻¹.map (PowerSeries.C (R := ℂ_[p]))) i j - (G.map t * Z) i j).coeff l‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by
  subst hS
  intro Z Z' t
  have u := Sys.inside hn hα
  have z : Z' = Z.map (Frob.powerPull α (p ^ n)) := Value.fund_pull _ hα.1 h h'
  have l : ∀ i j, Frob.NormLe 1 (Z i j) := Φ.normLe_fund u hn hα.1
  have e : (Φ.iter n).map (Frob.expansion α) * Z' = Z * (Φ.frob n α).map PowerSeries.C := by rw [z]; exact Φ.horizontal_near u hα.1
  clear_value Z Z'
  obtain ⟨C, hC⟩ := Overconvergent.exists_common fun c : ι × ι => Φ.overconvergent_iterInv n c.1 c.2
  refine ⟨l, fun i j => by rw [z]; exact (l i j).pull u.le _, Φ.isUnit_frob (Frob.inside_zero T.unit) n, Φ.isUnit_frob u n,
    Φ.g.map PowerSeries.constantCoeff ^ n, C, by rw [frob_at_zero, Matrix.map_pow]; rfl, fun m => ?_⟩
  obtain ⟨k, hk, G, hG⟩ := hC m
  refine ⟨k, hk, .of fun i j => G (i, j), fun i j => ⟨(hG _).1, ?_, ?_⟩⟩
  · have e := congr((Φ.iterInv n * $(Φ.horizontal_iter n)) i j)
    rw [← mul_assoc, iterInv_mul_iter, one_mul, map_apply] at e
    rw [e, mul_assoc, mul_apply, mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun c _ => by rw [← mul_assoc, ← sub_mul]; exact (hG (i, c)).2.mul_right _
  have e := congr((Φ.iterInv n).map (Frob.expansion α) * $e * (Φ.frob n α)⁻¹.map PowerSeries.C)
  rw [← mul_assoc, ← u.map_expansion_mul (Φ.overconvergent_iterInv n) (Φ.overconvergent_iter n), iterInv_mul_iter,
    Matrix.map_one (Frob.expansion α) u.expansionHom.map_zero u.expansionHom.map_one, one_mul, mul_assoc, mul_assoc, ← Matrix.map_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (Φ.isUnit_frob u n)), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at e
  rw [e, mul_apply, mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Frob.NormLe.sum (by positivity) fun c _ => ?_
  have := (u.expansion_spec (P := T.q ^ k) (Φ.overconvergent_iterInv n i c) (by simpa using (hG (i, c)).2)).mul (l c j)
  simpa only [t, ← Frob.around_eq, map_apply, of_apply, map_pow, sub_mul, mul_assoc, mul_one] using this

end PCurvatureTheory.Crystal
