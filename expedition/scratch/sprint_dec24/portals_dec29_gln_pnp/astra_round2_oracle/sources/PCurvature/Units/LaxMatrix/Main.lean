import PCurvature.Units.LaxMatrix.ProperFractions
import PCurvature.Units.LaxMatrix.CompanionMatrix

namespace PCurvatureTheory.Diag.Shape
open Matrix Finset Polynomial Action
open scoped PowerSeries
variable {p s : ℕ} [Fact p.Prime] (D : Nodes p s)

theorem mul_res {K : Type*} [CommRing K] {B : Matrix (Fin s) (Fin s) K} (h : IsUnit B.det) :
    (scalar _ PowerSeries.X + B.map PowerSeries.C) * res B = 1 ∧ B * (res B).map PowerSeries.constantCoeff = 1 := by
  have e : (PowerSeries.constantCoeff (R := K)).mapMatrix (scalar (Fin s) PowerSeries.X + B.map PowerSeries.C) = B := by
    ext a b
    by_cases h : a = b <;> simp [h]
  have H : (scalar _ PowerSeries.X + B.map PowerSeries.C) * res B = 1 :=
    mul_nonsing_inv _ (PowerSeries.isUnit_iff_constantCoeff.2 (by rwa [RingHom.map_det, e]))
  have := congrArg (PowerSeries.constantCoeff (R := K)).mapMatrix H
  rw [map_mul, e, map_one] at this
  exact ⟨H, this⟩

theorem lead_ne (j) : aeval (D.point j) D.lead ≠ 0 := by
  rw [Nodes.point, aeval_algebraMap_apply_eq_algebraMap_eval]
  exact ((D.unit j).map _).ne_zero

theorem expand_eq {P : ℂ_[p][X]} (h : P.degree < s) (j) : D.expand j P = ∑ i, PowerSeries.C (D.expand i P).constantCoeff * D.basis j i := by
  have inj : Set.InjOn D.point (univ : Finset (Fin s)) := fun i _ j _ h => by_contra fun e =>
    ((D.apart e).map (algebraMap _ ℂ_[p])).ne_zero (by rwa [map_sub, sub_eq_zero])
  conv_lhs => rw [Lagrange.eq_interpolate inj (f := P) (by simpa), Lagrange.interpolate_apply, Nodes.expand, map_sum,
    ← coeToPowerSeries.ringHom_apply, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show P.eval (D.point i) = (D.expand i P).constantCoeff * aeval (D.point i) D.lead by simp [Nodes.expand, lead_ne D i]]
  simp only [Nodes.basis, Nodes.expand, taylor_mul, taylor_C, coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, PowerSeries.C.map_mul, mul_assoc]

theorem exists_fraction {M : Matrix (Fin s) (Fin s) ℂ_[p]} (hM : M.charpoly = D.lead.map (algebraMap _ _)) (π γ) {k : ℕ} (b : Fin k) :
    ∃ G : ℕ → Symb ℂ_[p] (Fin k × Fin s), ∀ j, (lax k π γ (res (scalar _ (D.point j) - M))).charpoly.coeff b =
      ∑ i ∈ range s, PowerSeries.C (G i) * (D.expand j (X ^ i)).map MvPolynomial.C := by
  let c : ℂ_[p] →+* Symb ℂ_[p] (Fin k × Fin s) := MvPolynomial.C
  obtain ⟨G, H⟩ := exists_charpoly (M.map c) ((twist k π).map c) (loweringSymbolMatrix k π γ) (create _ k s) b
  refine ⟨G, fun j => ?_⟩
  let w := PowerSeries.X + PowerSeries.C (c (D.point j))
  have t (P : ℂ_[p][X]) : ((taylor (D.point j) P : ℂ_[p][X]) : ℂ_[p]⟦X⟧).map c = P.eval₂ (PowerSeries.C.comp c) w := by
    induction P using Polynomial.induction_on' <;> simp [*, w]
  have := H PowerSeries.C w ((res (scalar _ (D.point j) - M)).map (PowerSeries.map c)) (by
    have := congrArg (PowerSeries.map c).mapMatrix (mul_res (B := scalar _ (D.point j) - M) (by rw [← eval_charpoly, hM]; simpa using lead_ne D j)).1
    rw [map_mul, map_one] at this
    refine Eq.trans (congrArg (· * _) ?_) this
    ext a b : 1
    by_cases h : a = b <;> simp [h, w, add_sub_assoc])
  rw [charpoly_map, charpoly_map, charpoly_twist, coeff_map, coeff_X_pow, ite_eq_right b.2.ne, map_zero, map_zero, sub_zero, Fintype.card_fin, eval₂_map, ← t, hM] at this
  simp only [Nodes.expand, map_mul, ← mul_assoc, ← sum_mul]
  rw [sum_congr rfl fun i _ => by rw [t, eval₂_X_pow], ← this, mul_right_comm, ← map_mul, PowerSeries.mul_inv_cancel _ (by simpa using lead_ne D j), map_one, one_mul]
  rfl

theorem _root_.PCurvatureTheory.Diag.Action.exists_shape (k : ℕ) (π : ℂ_[p]) : ∃ (γ : Fin s → ℤ_[p]) (B : Fin s → Matrix (Fin s) (Fin s) ℤ_[p]),
    let H (ν : Fin k × Fin s) := ham π (algebraMap _ ℂ_[p] ∘ γ) ((B ν.2).map (algebraMap _ ℂ_[p])) ν.1
    (∀ j, IsUnit (B j).det) ∧ (∀ i j, B i = B j + Matrix.scalar _ (D.c i - D.c j)) ∧ (∀ ν, Raises wt ν (π ^ wt ν) (op (H ν))) ∧
    ∀ j (b : Fin k), -(lax k π (algebraMap _ ℂ_[p] ∘ γ) (res ((B j).map (algebraMap _ ℂ_[p])))).charpoly.coeff b.rev =
      ∑ i, PowerSeries.C (H (b, i)) * (D.basis j i).map MvPolynomial.C := by
  obtain ⟨γ, M, hM, hγ⟩ := exists_matrix D
  have u (j) : IsUnit (scalar (Fin s) (D.c j) - M).det := by rw [← eval_charpoly, hM]; exact D.unit j
  refine ⟨γ, fun j => scalar _ (D.c j) - M, u, fun i j => by rw [map_sub, sub_add_sub_cancel'], fun ⟨b, j⟩ => ?_, fun j b => ?_⟩
  · have := (u j).map (algebraMap ℤ_[p] ℂ_[p])
    rw [RingHom.map_det] at this
    rw [← hγ j]
    exact raises_hamiltonian π (mul_res this).2 b j
  · have e (j) : (scalar (Fin s) (D.c j) - M).map (algebraMap _ ℂ_[p]) = scalar _ (D.point j) - M.map (algebraMap _ _) := by
      simp [Matrix.map_sub, Nodes.point]
    obtain ⟨G, H⟩ := exists_fraction D (M := M.map (algebraMap _ _)) (by rw [charpoly_map, hM]) π (algebraMap _ ℂ_[p] ∘ γ) b.rev
    simp only [ham, e, H, map_neg, neg_mul, sum_neg_distrib, neg_inj, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [expand_eq D (by simpa using hn) j]
    simp only [map_sum, mul_sum, map_mul, PowerSeries.map_C, PowerSeries.constantCoeff_C, mul_assoc]
    rfl

end PCurvatureTheory.Diag.Shape
