import PCurvature.Frobenius.RemovablePoles.DividedCovariantDerivatives
import PCurvature.Frobenius.RemovablePoles.PoleOrder

namespace PCurvatureTheory.Frob
open Polynomial Matrix
open scoped PowerSeries
variable {O ι κ : Type} [CommRing O] [Fintype ι] {p m b : ℕ}

variable (O) in
@[simps] noncomputable def Diff.series : Diff O O⟦X⟧ where
  φ := coeToPowerSeries.ringHom
  d := (PowerSeries.derivative (R := O)).toAddMonoidHom
  d_mul := by simp
  d_φ := PowerSeries.derivative_coe
  dvd j a := natCast_dvd_series.2 fun n => by
    change _ ∣ ((PowerSeries.derivative (R := O))^[j] a).coeff n
    rw [PowerSeries.coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose]; simp [mul_assoc]

namespace Remove

theorem isUnit_expand (hp : 0 < p) (T : Sys O ι) : IsUnit ((expand O p T.q : O[X]) : O⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by simpa [coeff_expand hp] using T.unit)

variable (p) in
noncomputable def cov (T T' : Sys O ι) : Matrix ι ι O⟦X⟧ →+ Matrix ι ι O⟦X⟧ :=
  nabla (Diff.series O).d (T.A.map fun a : O[X] => Ring.inverse (T.q : O⟦X⟧) * a)
    (T'.A.map fun a => (p : O⟦X⟧) * ((X ^ (p - 1) * expand O p a : O[X]) * Ring.inverse ((expand O p T'.q : O[X]) : O⟦X⟧)))

theorem defect_eq (hp : 0 < p) (T T' : Sys O ι) (g : Matrix ι ι O⟦X⟧) (i k : ι) :
    defect p T T' g i k = T.q * (expand O p T'.q : O[X]) * cov p T T' g i k := by
  classical
  have u := Ring.mul_inverse_cancel _ T.isUnit_coe_q
  have w := Ring.mul_inverse_cancel _ (isUnit_expand hp T')
  simp only [defect, cov, nabla_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
    smul_eq_mul, mul_add, mul_sub, Finset.mul_sum]
  refine congrArg₂ _ (congrArg₂ _ ?_ (Finset.sum_congr rfl fun s _ => ?_)) (Finset.sum_congr rfl fun s _ => ?_)
  · simp; ring
  · linear_combination -((expand O p T'.q : O[X]) * T.A i s * g s k : O⟦X⟧) * u
  · push_cast; linear_combination -(p * .X ^ (p - 1) * T.q * g i s * (expand O p (T'.A s k) : O[X]) : O⟦X⟧) * w

variable [DecidableEq ι] [Fintype κ] {T T' : Framed O ι κ m b}

theorem natDegree_expand_le {a : O[X]} (h : a.natDegree ≤ b) : (expand O p a).natDegree ≤ p * b := by
  rw [natDegree_expand, mul_comm]; gcongr

theorem size_inverse (h : Adic O p) (hT : Matched p T T') {n : ℕ} {f : O⟦X⟧} (hf : ∀ i, Size p T.q i (n + (b + 2) * p * i) f) (i : ℕ) :
    Size p T.q i (n + (b + 2) * p * i + p) (Ring.inverse ((expand O p T'.q : O[X]) : O⟦X⟧) * f) := by
  have := h.domain
  obtain ⟨r, e⟩ := hT.q
  have hr : r.natDegree ≤ p * b := by
    rw [← natDegree_C_mul h.irreducible.ne_zero, map_natCast, ← e]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_expand_le T'.degree_q) (natDegree_pow_le_of_le _ T.degree_q))
  replace e := congr((($e : O[X]) : O⟦X⟧))
  push_cast [Size.coe_natCast] at e
  have w := Ring.mul_inverse_cancel _ (isUnit_expand h.prime.pos T'.toSys)
  induction i with
  | zero => exact .trivial
  | succ i ih =>
    refine .of_pow_mul ?_
    convert (hf (i + 1)).sub ((((Size.coe hr).mul ih).pow_mul 1).mono (by linarith [p.zero_le])) using 1
    linear_combination f * w - Ring.inverse ((expand O p T'.q : O[X]) : O⟦X⟧) * f * e

theorem size_iterate (h : Adic O p) (hT : Matched p T T') {n : ℕ} {G : Matrix ι ι O[X]} (hG : ∀ r s, (G r s).natDegree ≤ n) (j : ℕ) (r s : ι) (i : ℕ) :
    Size p T.q i (n + (b + 1) * j + (b + 2) * p * i) ((cov p T.toSys T'.toSys)^[j] (G.map fun a : O[X] => (a : O⟦X⟧)) r s) := by
  induction j generalizing r s i with
  | zero => exact (Size.coe (hG r s)).mono (by omega)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize (cov p T.toSys T'.toSys)^[j] _ = g at ih ⊢
    simp only [cov, nabla_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
    refine .add (.sub ((ih r s i).derivative.mono (by linarith [b.zero_le])) (.sum fun k _ => ?_)) (.sum fun k _ => ?_)
    · refine (Size.mul (.of_pow_mul (n := b) (n' := 1) ?_) (ih k s i)).mono (by linarith)
      rw [pow_one, Ring.mul_inverse_cancel_left _ _ T.isUnit_coe_q]; exact .coe (T.degree_A r k)
    obtain _ | i := i
    · exact .trivial
    have := ((Size.coe (natDegree_mul_le_of_le ((natDegree_X_pow_le (p - 1)).trans (p.sub_le 1))
      (natDegree_expand_le (p := p) (T'.degree_A k s)))).mul (size_inverse h hT (ih r k) i)).pow_mul 1
    exact (this.mono (by linarith [b.zero_le])).congr ⟨0, by ring⟩

end Remove
end PCurvatureTheory.Frob
