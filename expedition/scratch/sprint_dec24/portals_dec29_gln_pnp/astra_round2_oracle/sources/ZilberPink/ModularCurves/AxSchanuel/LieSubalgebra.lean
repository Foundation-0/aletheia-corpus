import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.DerivationLieAlgebra

open MvPolynomial

noncomputable section

theorem der_X {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    ZilberPinkModularCurves.I.der ξ (X k) = ZilberPinkModularCurves.I.vecPoly (ξ k) k := by
  simp [ZilberPinkModularCurves.I.der, mkDerivation_X]

theorem der_vecPoly {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    ZilberPinkModularCurves.I.der ξ (ZilberPinkModularCurves.I.vecPoly p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * ZilberPinkModularCurves.I.vecPoly (ξ k) k := by
  simp only [ZilberPinkModularCurves.I.vecPoly, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, der_X, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem der_add {σ : Type} (ξ ξ' : σ → Fin 3 → ℚ) :
    ZilberPinkModularCurves.I.der (ξ + ξ') = ZilberPinkModularCurves.I.der ξ + ZilberPinkModularCurves.I.der ξ' := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, der_X, ZilberPinkModularCurves.I.vecPoly, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem der_smul {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    ZilberPinkModularCurves.I.der (q • ξ) = (q : ℂ) • ZilberPinkModularCurves.I.der ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, der_X, ZilberPinkModularCurves.I.vecPoly, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem der_zero {σ : Type} : ZilberPinkModularCurves.I.der (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [der_X, ZilberPinkModularCurves.I.vecPoly]

theorem Iα_zero {n : ℕ} (α0 : ZilberPinkModularCurves.Piece n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ ZilberPinkModularCurves.I.Iα α0 S0 :=
  fun u _ => by simp

theorem Iα_add {n : ℕ} {α0 : ZilberPinkModularCurves.Piece n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ ZilberPinkModularCurves.I.Iα α0 S0) (h' : Q' ∈ ZilberPinkModularCurves.I.Iα α0 S0) : Q + Q' ∈ ZilberPinkModularCurves.I.Iα α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem Iα_sub {n : ℕ} {α0 : ZilberPinkModularCurves.Piece n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ ZilberPinkModularCurves.I.Iα α0 S0) (h' : Q' ∈ ZilberPinkModularCurves.I.Iα α0 S0) : Q - Q' ∈ ZilberPinkModularCurves.I.Iα α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem Iα_smul {n : ℕ} {α0 : ZilberPinkModularCurves.Piece n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ ZilberPinkModularCurves.I.Iα α0 S0) : c • Q ∈ ZilberPinkModularCurves.I.Iα α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end ZilberPinkModularCurves.I.DerivationLieAlgebra

namespace ZilberPinkModularCurves.I

open MvPolynomial

theorem derivationBracket_holds : ZilberPinkModularCurves.I.I3a := by
  intro σ ξ ξ'
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [DerivationLieAlgebra.der_X]
  simp only [DerivationLieAlgebra.der_vecPoly]
  simp only [ZilberPinkModularCurves.I.brT, ZilberPinkModularCurves.I.br, ZilberPinkModularCurves.I.vecPoly,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem lieSubalgebra_holds : ZilberPinkModularCurves.I.I3b := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [DerivationLieAlgebra.der_zero]
    exact DerivationLieAlgebra.Iα_zero α0 S0
  · intro ξ hξ ξ' hξ' Q hQ
    rw [DerivationLieAlgebra.der_add, Derivation.add_apply]
    exact DerivationLieAlgebra.Iα_add (hξ Q hQ) (hξ' Q hQ)
  · intro q ξ hξ Q hQ
    rw [DerivationLieAlgebra.der_smul, Derivation.smul_apply]
    exact DerivationLieAlgebra.Iα_smul _ (hξ Q hQ)
  · intro ξ hξ ξ' hξ' Q hQ
    rw [ZilberPinkModularCurves.I.derivationBracket_holds, Derivation.commutator_apply]
    exact DerivationLieAlgebra.Iα_sub (hξ _ (hξ' Q hQ)) (hξ' _ (hξ Q hQ))

end ZilberPinkModularCurves.I
