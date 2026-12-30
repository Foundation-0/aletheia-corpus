module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

private def thetaTerm {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma thetaFunction_eq_tsum {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Characteristic g N) :
    thetaFunction N τ z c = ∑' n, thetaTerm N τ z c n :=
  rfl

private lemma dotProduct_mulVec_comm_of_isSymm {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma thetaTerm_add_latticePoint {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : Characteristic g N)
    (n : Fin g → ℤ) :
    thetaTerm N τ (z + latticePoint τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        thetaTerm N τ z c (n + p) := by
  set pC : Fin g → ℂ := fun j => (p j : ℂ)
  set qC : Fin g → ℂ := fun j => (q j : ℂ)
  set nC : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = nC + α := rfl
  have hv : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = nC + α + pC := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, nC, α, pC]
    ring
  have hz : (fun j => (z + latticePoint τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ pC + qC := by
    funext j
    simp only [latticePoint, Pi.add_apply, w, pC, qC]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = nC ⬝ᵥ qC := by
    simp [dotProduct, nC, qC]
  simp only [thetaTerm]
  rw [hu, hv, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_comm_of_isSymm hτ pC nC, dotProduct_mulVec_comm_of_isSymm hτ pC α]
  ring

end AbcNumberFields.ThetaHeights

public section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

theorem thetaQuasiPeriodic_holds : ThetaQuasiPeriodic := by
  intro g N τ z p q c hτ
  simp only [thetaFunction_eq_tsum, thetaTerm_add_latticePoint hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (thetaTerm N τ z c)

end AbcNumberFields.ThetaHeights

end
