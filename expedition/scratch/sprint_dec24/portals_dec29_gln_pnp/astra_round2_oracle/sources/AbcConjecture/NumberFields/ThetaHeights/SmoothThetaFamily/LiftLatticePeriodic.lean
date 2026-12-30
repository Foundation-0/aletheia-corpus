module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma latticePoint_natCast_mul (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    latticePoint τ (fun j => (N : ℤ) * p j) (fun j => (N : ℤ) * q j) =
      (N : ℂ) • latticePoint τ p q := by
  ext j
  simp only [latticePoint, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma thetaVector_add_lattice (hQ : ThetaQuasiPeriodic) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    ∃ e : ℂ, e ≠ 0 ∧
      thetaFunctionVector N τ (z + (N : ℂ) • latticePoint τ p q) = e • thetaFunctionVector N τ z := by
  set P : Fin g → ℂ := fun j => (((N : ℤ) * p j : ℤ) : ℂ) with hP
  refine ⟨exp (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)), exp_ne_zero _, ?_⟩
  funext c
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [thetaFunctionVector, Pi.smul_apply, smul_eq_mul]
  rw [← latticePoint_natCast_mul, hQ g N τ z _ _ c hτ]
  congr 1
  have h1 : P ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      P ⬝ᵥ z + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [hP, dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ (fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [h1, h2]
  rw [show -(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I *
        (P ⬝ᵥ z + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ)) +
        2 * Real.pi * I * ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) =
      (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)) +
        (((∑ j, ((c.1 j : ℕ) : ℤ) * q j) - ∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * I) by push_cast; ring]
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma intValued_eq {f : (Fin g → ℂ) → ℝ} (hf : Continuous f) (n : (Fin g → ℂ) → ℤ)
    (hn : ∀ z, f z = n z) (a b : Fin g → ℂ) : n a = n b := by
  have key : ∀ a b, n a ≤ n b → n a = n b := by
    intro a b hab
    by_contra hne
    have hlt : n a < n b := lt_of_le_of_ne hab hne
    have hlt' : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast hlt
    obtain ⟨w, hw⟩ := intermediate_value_univ a b hf
      (show (n a : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f b) by
        rw [hn, hn]; constructor <;> linarith)
    rw [hn] at hw
    have h1 : n a < n w := by exact_mod_cast (show (n a : ℝ) < n w by linarith)
    have h2 : n w < n a + 1 := by exact_mod_cast (show (n w : ℝ) < n a + 1 by linarith)
    omega
  rcases le_total (n a) (n b) with h | h
  · exact key a b h
  · exact (key b a h).symm

private lemma im_smul_latticePoint (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) : (((N : ℂ) • latticePoint τ p q) j).im = N * ∑ k, (τ j k).im * p k := by
  simp [latticePoint, mulVec, dotProduct, Complex.im_sum]

private lemma re_smul_latticePoint (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) :
    (((N : ℂ) • latticePoint τ p q) j).re = N * (∑ k, (τ j k).re * p k + q j) := by
  simp [latticePoint, mulVec, dotProduct, Complex.re_sum]

private lemma inv_im_smul_latticePoint (N : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsUnit (τ.map Complex.im).det) (p q : Fin g → ℤ) :
    ((τ.map Complex.im)⁻¹ *ᵥ fun k => (((N : ℂ) • latticePoint τ p q) k).im) =
      fun j => (N : ℝ) * p j := by
  have h : (fun k => (((N : ℂ) • latticePoint τ p q) k).im) =
      τ.map Complex.im *ᵥ fun j => (N : ℝ) * p j := by
    funext k
    rw [im_smul_latticePoint]
    simp only [mulVec, dotProduct, map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, mulVec_mulVec, nonsing_inv_mul _ hτ, one_mulVec]

theorem liftPeriodicOf_holds : LiftPeriodicOf := by
  intro hQ hInj g N τ τ' F hN hτ hτ' hF hprop p q
  have hN0 : N ≠ 0 := by omega
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  set shift : Fin g → ℂ := (N : ℂ) • latticePoint τ p q with hshift
  set d : (Fin g → ℂ) → Fin g → ℂ := fun z => F (z + shift) - F z with hd
  have hdc : Continuous d := (hF.comp (continuous_id.add continuous_const)).sub hF
  have hlat : ∀ z, ∃ pq : (Fin g → ℤ) × (Fin g → ℤ),
      d z = (N : ℂ) • latticePoint τ' pq.1 pq.2 := by
    intro z
    obtain ⟨κ₁, hκ₁, h₁⟩ := hprop z
    obtain ⟨κ₂, hκ₂, h₂⟩ := hprop (z + shift)
    obtain ⟨e, he, h₃⟩ := thetaVector_add_lattice hQ hN0 hτ.1 z p q
    have hP : ThetaProportional N τ' τ' (F z) (F (z + shift)) := by
      refine ⟨κ₂ * e / κ₁, div_ne_zero (mul_ne_zero hκ₂ he) hκ₁, ?_⟩
      rw [h₂, h₁, h₃, smul_smul, smul_smul]
      congr 1
      field_simp
    obtain ⟨p', q', h⟩ := hInj g N τ' (F z) (F (z + shift)) hN hτ' hP
    exact ⟨(p', q'), by simp only [hd, h]; abel⟩
  choose pq hpq using hlat
  have hunit : IsUnit (τ'.map Complex.im).det :=
    isUnit_iff_ne_zero.mpr (hτ'.2.det_pos).ne'
  have hp : ∀ z, (pq z).1 = (pq 0).1 := by
    intro z
    funext j
    refine intValued_eq (f := fun w => ((τ'.map Complex.im)⁻¹ *ᵥ fun k => (d w k).im) j / N)
      ?_ (fun w => (pq w).1 j) ?_ z 0
    · simp only [mulVec, dotProduct]
      exact (continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_im.comp ((continuous_apply k).comp hdc))).div_const _
    · intro w
      rw [hpq w, inv_im_smul_latticePoint N hunit]
      field_simp
  have hq : ∀ z, (pq z).2 = (pq 0).2 := by
    intro z
    funext j
    refine intValued_eq
      (f := fun w => (d w j).re / N - ∑ k, (τ' j k).re * ((pq 0).1 k : ℝ))
      ?_ (fun w => (pq w).2 j) ?_ z 0
    · exact ((Complex.continuous_re.comp ((continuous_apply j).comp hdc)).div_const _).sub
        continuous_const
    · intro w
      rw [hpq w, re_smul_latticePoint, hp w]
      field_simp
      ring
  refine ⟨d 0, fun z => ?_⟩
  have hz : d z = d 0 := by
    rw [hpq z, hpq 0, hp z, hq z]
  rw [← hz]
  simp only [hd]
  abel

end AbcNumberFields.ThetaHeights
