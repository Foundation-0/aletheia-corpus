module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

private lemma eval_smul_of_isHomogeneous {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma latticePoint_mul {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    latticePoint τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • latticePoint τ p q := by
  unfold latticePoint
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma torsionPoint_eq_mul {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    torsionPoint τ m p q =
      torsionPoint τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold torsionPoint
  rw [latticePoint_mul, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem torsionValuesGiveImageTwoOf_holds : TorsionValuesGiveImageTwoOf := by
  intro hD hV hC g
  obtain ⟨k, hk, hcut⟩ := hC g
  obtain ⟨m, hm, hdense⟩ := hD g 2 k two_pos (dvd_refl 2) hk
  refine ⟨m, hm, fun M hM hmM τ τ' hτ hτ' hprop z => ?_⟩
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := hcut τ' hτ' (thetaFunctionVector 2 τ z) hy fun G hG hvan => by
    refine hdense τ G hτ hG (fun p q => ?_) z
    rw [torsionPoint_eq_mul τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := hprop (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := hvan (torsionPoint τ' (m * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, eval_smul_of_isHomogeneous hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

end AbcNumberFields.ThetaHeights
