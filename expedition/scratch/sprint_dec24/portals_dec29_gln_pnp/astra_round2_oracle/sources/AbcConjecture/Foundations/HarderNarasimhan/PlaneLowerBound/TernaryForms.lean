module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.Moments
public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.Lengths

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneLowerBound
open HCone Hadamard HarderNarasimhan PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {n : ℕ}

abbrev TernaryPolynomial (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def lin (l : Fin 3 → K) : TernaryPolynomial K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def linMon (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, lin (g r) ^ m r
def mon (K : Type) [Field K] (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, MvPolynomial.X r ^ m r
def ternaryCoeffMatrix {ι : Type} (f : ι → TernaryPolynomial K) (n : ℕ) : Matrix (Mon n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem ternarySymPowerMatrix_eq (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : ternarySymPowerMatrix g n = ternaryCoeffMatrix (fun m : Mon n => linMon g m.1) n :=
  rfl

theorem sum_mon (m : Mon n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem mon_eq (m : Fin 3 → ℕ) : mon K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [mon]

theorem isHomogeneous_lin (l : Fin 3 → K) : (lin l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem isHomogeneous_lin_pow (l : Fin 3 → K) (j : ℕ) : (lin l ^ j).IsHomogeneous j := by
  simpa using (isHomogeneous_lin l).pow j

theorem isHomogeneous_linMon (g : Matrix (Fin 3) (Fin 3) K) (m : Mon n) : (linMon g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => lin (g r) ^ m.1 r) m.1
    fun r _ => isHomogeneous_lin_pow (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem eq_sum_mon {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    F = ∑ m : Mon n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • mon K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mon_eq, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : Mon n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem sum_mon_mul_coeff (T : TernaryPolynomial K →ₗ[K] K) {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    ∑ m : Mon n, T (mon K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [eq_sum_mon hF]
  simp [mul_comm]

theorem aeval_mon {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (mon K m) = ∏ r, f r ^ m r := by
  simp [mon]

theorem aeval_lin_lin (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => lin (γ r)) (lin l) = lin (Matrix.vecMul l γ) := by
  simp only [lin, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem ternarySymPowerMatrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : ternarySymPowerMatrix (g * γ) n = ternarySymPowerMatrix γ n * ternarySymPowerMatrix g n := by
  ext m m'
  have h := sum_mon_mul_coeff ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => lin (γ r)).toLinearMap) (isHomogeneous_linMon g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_mon, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [linMon, map_prod, _root_.map_pow, aeval_lin_lin]
  rfl

theorem ternarySymPowerMatrix_one (n : ℕ) : ternarySymPowerMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : linMon (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = mon K m'.1 := by
    simp [linMon, mon, lin, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [ternarySymPowerMatrix_eq, ternaryCoeffMatrix, this, mon_eq, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem ker_ternarySymPowerMatrix {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    comap (ternarySymPowerMatrix g n) (⊥ : M.Sub (Mon n)) = ⊥ :=
  ker_eq_bot (s := ternarySymPowerMatrix g⁻¹ n) (by rw [← ternarySymPowerMatrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, ternarySymPowerMatrix_one])

theorem sum_Mon (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : Mon n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := sum_mon m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := sum_mon m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_Mon (n : ℕ) : (Fintype.card (Mon n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sum_Mon (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, sum_range_cast]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem length_top_sub_length_lineCond {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R)
    (hn : 2 * R ≤ n + 1) :
    lg (⊤ : M.Sub (Mon n)) - lg (lineCond g z R n) = (n + 1) * firstBinomialMoment z R - secondBinomialMoment z R := by
  have h := moments hz hn
  rw [← sum_Mon fun j => M.mass - lg (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [lineCond, BundleJets.length_map_of_ker_eq_bot (ker_ternarySymPowerMatrix hg n), length_directSumSub, length_top_eq]
  simpa using h

end PlaneLowerBound
end AbcFoundations.JetTheory
