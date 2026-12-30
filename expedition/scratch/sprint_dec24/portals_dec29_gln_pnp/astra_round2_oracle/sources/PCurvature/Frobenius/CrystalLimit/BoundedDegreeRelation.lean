import PCurvature.Frobenius.Basic
import Mathlib.RingTheory.PowerSeries.Expand

namespace PCurvatureTheory.Frob.Limit
open Polynomial Matrix
open scoped PowerSeries
variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p B : ℕ}

theorem coeff_contract_mul (hp : p ≠ 0) (f : k[X]) (y : k⟦X⟧) (n : ℕ) :
    ((contract p f : k⟦X⟧) * y).coeff n = ((f : k⟦X⟧) * y.expand p hp).coeff (p * n) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_of_injOn (fun a => (p * a.1, p * a.2)) (fun a _ b _ h => by simpa [hp, Prod.ext_iff] using h)
    (fun a h => by simpa [← mul_add, hp] using h) ?_ fun a _ => by simp [coeff_contract hp, mul_comm a.1]
  rintro ⟨a, b⟩ h h'
  rw [PowerSeries.coeff_expand_of_not_dvd, mul_zero]
  rintro ⟨b, rfl : _ = p * b⟩
  have h : a + p * b = p * n := by simpa using h
  obtain ⟨a, rfl⟩ : p ∣ a := (Nat.dvd_add_left (dvd_mul_right p b)).1 ⟨n, h⟩
  exact h' ⟨(a, b), by simpa [← mul_add, hp] using h, rfl⟩

theorem descent [hp : Fact p.Prime] {Y : Matrix ι ι k⟦X⟧} {G : Matrix ι ι k[X]} {c : Matrix ι ι k} {Q : k⟦X⟧}
    (hG : G.det ≠ 0) (hc : IsUnit c) (deg : ∀ i j, (G i j).natDegree ≤ B * p)
    (e : G.map coeToPowerSeries.ringHom * Y.map (PowerSeries.expand p (NeZero.ne p)) * c.map (PowerSeries.C (R := k)) = Q • Y)
    (base : ∀ h : Matrix ι ι k[X], (∀ i j, (h i j).natDegree ≤ 2 * B + 4) → (h.map coeToPowerSeries.ringHom * Y).trace = 0 → h = 0)
    (h : Matrix ι ι k[X]) (rel : (h.map coeToPowerSeries.ringHom * Y).trace = 0) : h = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ i j, (h i j).natDegree ≤ d :=
    (Finite.exists_le fun a : ι × ι => (h a.1 a.2).natDegree).imp fun _ l i j => l (i, j)
  induction d generalizing h with
  | zero => exact base h (fun i j => (hd i j).trans (Nat.zero_le _)) rel
  | succ d ih =>
  obtain small | large := le_or_gt (d + 1) (2 * B + 4)
  · exact base h (fun i j => (hd i j).trans small) rel
  have p0 := NeZero.ne p
  have hH (i j) : ((c.map C * h * G) i j).natDegree ≤ d + 1 + B * p :=
    natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le_of_le
      (natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (hd _ _)) (deg a j)
  have rel' : ((c.map C * h * G).map coeToPowerSeries.ringHom * Y.map (PowerSeries.expand p p0)).trace = 0 := by
    have : (c.map C).map coeToPowerSeries.ringHom = c.map (PowerSeries.C (R := k)) := by ext1; simp
    rw [Matrix.map_mul, Matrix.map_mul, this, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, e, Matrix.mul_smul, trace_smul, rel, smul_zero]
  suffices c.map C * h * G = 0 by
    have : G.det • (c.map C * h) = 0 := by simpa [mul_assoc _ G, mul_adjugate] using congr($this * G.adjugate)
    exact (hc.map (C (R := k)).mapMatrix).mul_right_eq_zero.1 (Matrix.ext fun i j => by simpa [hG] using congr($this i j))
  generalize c.map C * h * G = H at hH rel'
  ext i j n
  obtain ⟨r, hr, s, hs⟩ : ∃ r ≤ p, ∃ s, s * p = n + r :=
    ⟨p - n % p, by omega, n / p + 1, by have := Nat.div_add_mod' n p; have := Nat.mod_lt n hp.out.pos; rw [add_mul]; omega⟩
  have := ih (H.map fun f => contract p (X ^ r * f)) (PowerSeries.ext fun a => by
    simpa [trace, mul_apply, coeff_contract_mul p0 _ _ a, Finset.mul_sum, mul_assoc]
      using congrArg (fun y : k⟦X⟧ => PowerSeries.coeff (p * a) ((.X : k⟦X⟧) ^ r * y)) rel')
    fun i j => natDegree_le_iff_coeff_eq_zero.2 fun a l => by
      rw [map_apply, coeff_contract p0]
      refine coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le (natDegree_X_pow_le r) (hH i j)).trans_lt ?_)
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show B + 1 ≤ a by omega)
      nlinarith [Nat.mul_le_mul_left a hp.out.two_le]
  simpa [coeff_contract p0, hs, coeff_X_pow_mul] using congr(($this i j).coeff s)

end PCurvatureTheory.Frob.Limit
