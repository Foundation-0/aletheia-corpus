import PCurvature.Units.SymbolFiltration.DeterminantBound

namespace PCurvatureTheory.Diag
open MvPolynomial Micro
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {k s : ℕ} {D : Nodes p s} {l : Fin k × Fin s → ℂ_[p]} {j : Fin s}
  {Y a : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin s) ℂ_[p])⟦X⟧}

namespace Micro

theorem basis_zero (i) : PowerSeries.constantCoeff (D.basis j i) = if i = j then 1 else 0 := by
  have inj : D.point.Injective := fun i j e => by_contra fun n =>
    ((D.apart n).map (algebraMap ℤ_[p] ℂ_[p])).ne_zero (by rwa [map_sub, sub_eq_zero])
  have u : Polynomial.aeval (D.point j) D.lead ≠ 0 := by
    rw [Nodes.point, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]; exact ((D.unit j).map _).ne_zero
  simp only [Nodes.basis, Nodes.expand, map_mul, PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero]
  split_ifs with e
  · simp [e, u, Lagrange.eval_basis_self inj.injOn]
  · simp [Lagrange.eval_basis_of_ne e]

theorem low_par (b : Fin k) (i : Fin s) : Low wt (2 * b.1 + 2) (X (b, i) : MvPolynomial _ ℂ_[p]) := low_le (low_X _) (by simp [wt, mul_add])

variable (D l j) in
theorem low_system (b : Fin k) (n) : Low wt (2 * b.1 + 2) (PowerSeries.coeff n
    (∑ i, PowerSeries.C (centred l (b, i)) * (D.basis j i).map (algebraMap ℂ_[p] (MvPolynomial (Fin k × Fin s) ℂ_[p])))) := by
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  exact low_sum fun i _ => low_mul (low_add (low_par b i) (low_C _ (by omega))) (low_C _ le_rfl) (by omega)

theorem wronskian {R : Type*} [CommRing R] {H : Fin (k + 1) → R⟦X⟧} {Y} (h : IsFund (companion H) Y) (x) :
    (∀ z, Y z x = PowerSeries.derivative^[z] (Y 0 x)) ∧
      PowerSeries.derivative^[k + 1] (Y 0 x) = ∑ b, H b * PowerSeries.derivative^[b.rev] (Y 0 x) := by
  have d (z) : PowerSeries.derivative (Y z x) = ∑ b, companion H z b * Y b x := congr($h.deriv z x)
  have e (z) : Y z x = PowerSeries.derivative^[z] (Y 0 x) := by
    induction z using Fin.induction with
    | zero => rfl
    | succ z ih =>
      rw [Fin.val_succ, Function.iterate_succ_apply', ← Fin.val_castSucc, ← ih, d, Fintype.sum_eq_single z.succ]
      · simp [companion, z.2.ne]
      · intro b hb; simp [companion, z.2.ne, show b.1 ≠ z + 1 from Fin.val_ne_of_ne hb]
  refine ⟨e, ?_⟩
  rw [Function.iterate_succ_apply', show PowerSeries.derivative^[k] (Y 0 x) = _ from (e (.last k)).symm, d, ← Equiv.sum_comp Fin.revPerm]
  simp only [← e]
  simp [companion]

end Micro

theorem low_fund (hY : IsFund (D.system (centred l) j) Y) (x y) : ∃ C : ℤ, ∀ n : ℕ,
    Low wt (2 * n + C) (PowerSeries.coeff n (Y x y)) ∧ Low wt (2 * n + C) (PowerSeries.coeff n (Y⁻¹ x y)) := by
  have A := low_companion (low_system D l j)
  refine ⟨2 * k, fun n => ⟨low_le (low_coeff hY (2 * ·.1) A n x y) (by omega),
    low_le (low_coeff (fund_dual hY) (-2 * ·.1) (fun n x y => ?_) n y x) (by omega)⟩⟩
  rw [Matrix.neg_apply, map_neg]
  exact low_neg (low_le (A n y x) (by omega))

theorem low_pair (hY : IsFund (D.system (centred l) j) Y) (ha : ∀ x y, Slow wt (a x y))
    (K : MvPolynomial (Fin k) (MvPolynomial (Fin k × Fin s) ℂ_[p])) (b : Fin k) : ∃ c : ℤ, ∀ m : ℕ,
    Low wt ((2 * wt (b, j) - 1) * m + c) (pair (a * Y) (K * (ell (MvPolynomial (Fin k × Fin s) ℂ_[p]) b - C (X (b, j))) ^ m)) := by
  obtain _ | k := k
  · exact b.elim0
  have B := bd_solutions (y := Y 0) (fun b => low_par b j) (fun b i => ?_)
    (fun x n => low_le (low_coeff hY (2 * ·.1) (low_companion (low_system D l j)) n 0 x) (by simp)) fun x => (wronskian hY x).2
  · obtain ⟨c, B⟩ := bd_mul B ha
    obtain ⟨d, F⟩ := exists_fil (w := wt) (h := fun b => X (b, j)) K
    rw [show Y = .of fun (z : Fin (k + 1)) x => PowerSeries.derivative^[z] (Y 0 x) from Matrix.ext fun z x => (wronskian hY x).1 z]
    refine ⟨d + c, fun m => add_assoc _ d c ▸ B m _ _ ?_⟩
    induction m with
    | zero => simpa using F
    | succ m ih => rw [pow_succ, ← mul_assoc]; exact ih.eqn b m.lt_succ_self (by simp only [wt]; push_cast; linarith)
  · obtain _ | i := i
    · simp only [map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
      simpa [basis_zero, centred, apply_ite C] using low_C (w := wt) (l (b, j)) (d := 2 * b.1 + 1) (by omega)
    · rw [map_sub, PowerSeries.coeff_succ_C, sub_zero]; exact low_le (low_system D l j b _) (by omega)

end PCurvatureTheory.Diag
