import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.RootExpansion

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm.AlgebraAtPrime (teichmullerScale)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem coLinearWitt_coeff_zero_mem (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) : (coLinearWitt p K r m g₀ θ v).coeff 0 ∈ weightedDegreeLE p (depOne r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (uni p (depOne r m) K l).coeff 0 ∈ weightedDegreeLE p (depOne r m) K 1 (1 / p ^ m) := fun l => by
    simpa using AbcNumberFields.BinaryForm.AlgebraAtPrime.WittDegree.uni_coeff_mem (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (uni p (depOne r m) K Letter.denom).coeff 0 -
      C ((θ u).coeff 0) * (uni p (depOne r m) K Letter.numer).coeff 0 ∈ weightedDegreeLE p (depOne r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using dLe_mul (AbcNumberFields.BinaryForm.AlgebraAtPrime.WittDegree.C_mem_dLe ((θ u).coeff 0)) (hu _))
  have hprod := AbcNumberFields.BinaryForm.AlgebraAtPrime.EvalDegree.prod_pow_mem_dLe (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprod
  rw [← WittVector.constantCoeff_apply]
  simp only [coLinearWitt, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine AbcNumberFields.BinaryForm.AlgebraAtPrime.WittDegree.dLe_mono ?_
    (dLe_mul (AbcNumberFields.BinaryForm.AlgebraAtPrime.WittDegree.C_mem_dLe (g₀.coeff 0)) hprod)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpm.le

theorem rootExpansion (hP : PointSplit) (hH : HighPart) : RootExpansion := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hPw hN hDk hΛ hΓ hx0 hx1 hwdeg
  set y := coLinearWitt p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (O K (depOne r m)) :=
    ![WittVector.teichmuller p c * uni p (depOne r m) K Letter.numer,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * uni p (depOne r m) K Letter.numer) + Y * w] with hx
  set e : Pt p (Fin 2) (O K (depOne r m)) := ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] with he
  have exists_pow_mul_mem₂ : c ^ N₀ * ev K _ (pointAB p K r m) P = ev K _ (x + e) P := by
    rw [← teichmullerScale p K (constDepth 2 (m + 1)) _ (pointAB p K r m) c N₀ P hPw]
    refine congrArg (fun f => f P) (ev_congr (K := K) (dep := constDepth 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * pointAB p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, pointAB, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, pointAB, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show constDepth 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpow : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hhigh := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (AbcNumberFields.BinaryForm.AlgebraAtPrime.RootExpansion.mem_dLe_of_isWeightedHomogeneous hPw hN) hDk hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hwdeg
  have hcdeg : c ^ (p ^ m * D - N₀) ∈ weightedDegreeLE p (depOne r m) K 1 ((m + 1) * q * D) := by
    have h1 := dLe_pow (dLe_pow (coLinearWitt_coeff_zero_mem r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine AbcNumberFields.BinaryForm.AlgebraAtPrime.WittDegree.dLe_mono ?_ h1
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hE' : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpm]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hE' (by positivity)
  have hmul := AbcNumberFields.BinaryForm.AlgebraAtPrime.RootExpansion.mul_mem_mul_dLe hcdeg hhigh
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpow, mul_assoc (c ^ (p ^ m * D - N₀)), exists_pow_mul_mem₂, ← mul_sub]
  exact hmul

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
