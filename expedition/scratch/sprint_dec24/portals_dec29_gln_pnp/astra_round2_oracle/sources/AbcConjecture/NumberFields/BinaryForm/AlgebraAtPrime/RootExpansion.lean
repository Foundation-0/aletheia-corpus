module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TeichmullerScaling
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.PointNearRoot
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.WittDegree
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.EvaluationDegree
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorHighPart

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace RootExpansion

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mem_dLe_of_isWeightedHomogeneous {m N₀ D : ℕ} {P : O K (constDepth 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (levelWeight p (constDepth 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ weightedDegreeLE p _ K 1 D := by
  refine mem_dLe.2 fun a ha => ?_
  have hw : Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [levelWeight, smul_eq_mul]
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [EvalDegree.deg_constDepth]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hpm]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem coLinearWitt_coeff_zero_mem (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    (coLinearWitt p K r m g₀ θ v).coeff 0 ∈ weightedDegreeLE p (depOne r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (uni p (depOne r m) K l).coeff 0 ∈ weightedDegreeLE p (depOne r m) K 1 (1 / p ^ m) := fun l => by
    simpa using WittDegree.uni_coeff_mem (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (uni p (depOne r m) K Letter.denom).coeff 0 -
      C ((θ u).coeff 0) * (uni p (depOne r m) K Letter.numer).coeff 0 ∈ weightedDegreeLE p (depOne r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _) (by simpa using dLe_mul (WittDegree.C_mem_dLe ((θ u).coeff 0)) (hu _))
  have hprod := EvalDegree.prod_pow_mem_dLe (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprod
  rw [← WittVector.constantCoeff_apply]
  simp only [coLinearWitt, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine WittDegree.dLe_mono ?_ (dLe_mul (WittDegree.C_mem_dLe (g₀.coeff 0)) hprod)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpm.le

theorem mul_mem_mul_dLe {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (O K dep)} {A B : ℝ}
    {s t : O K dep} (hs : s ∈ weightedDegreeLE p dep K ω B) (ht : t ∈ I * weightedDegreeLE p dep K ω A) :
    s * t ∈ I * weightedDegreeLE p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact dLe_mul hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end RootExpansion

open RootExpansion in
theorem rootExpansion : RootExpansion := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hP hN hDk hΛ hΓ hx0 hx1 hwdeg
  set y := coLinearWitt p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (O K (depOne r m)) :=
    ![WittVector.teichmuller p c * uni p (depOne r m) K Letter.numer,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * uni p (depOne r m) K Letter.numer) + Y * w] with hx
  set e : Pt p (Fin 2) (O K (depOne r m)) := ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] with he
  have exists_pow_mul_mem₂ : c ^ N₀ * ev K _ (pointAB p K r m) P = ev K _ (x + e) P := by
    rw [← teichmullerScale p K (constDepth 2 (m + 1)) _ (pointAB p K r m) c N₀ P hP]
    congr 1
    apply ev_congr
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, pointAB, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := pointSplit p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, pointAB, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show constDepth 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpow : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hhigh := highPart p K r m k ρ j₀ c' P x w D Λ Γ (mem_dLe_of_isWeightedHomogeneous hP hN) hDk hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hwdeg
  have hcdeg : c ^ (p ^ m * D - N₀) ∈ weightedDegreeLE p (depOne r m) K 1 ((m + 1) * q * D) := by
    have h1 := dLe_pow (dLe_pow (coLinearWitt_coeff_zero_mem r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine WittDegree.dLe_mono ?_ h1
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hE' : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpm]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hE' (by positivity)
  have hmul := mul_mem_mul_dLe hcdeg hhigh
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpow, mul_assoc (c ^ (p ^ m * D - N₀)), exists_pow_mul_mem₂, ← mul_sub]
  exact hmul

end AbcNumberFields.BinaryForm.AlgebraAtPrime
