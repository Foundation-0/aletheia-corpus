import Ising.Shared.Isotropic.Coupling.NoAlgebraicRelation
import Ising.Shared.Isotropic.Coupling.AlgebraicBridge

/-!
# The 3D Ising pressure is transcendental over `ℂ(K, tanh K)` (Theorem D4; C14, C15)
-/

open scoped Topology

namespace Ising3D

/-- **C14** (Theorem D4, as titled): `ψ` is transcendental over `ℂ(K, tanh K)`: no nonzero
polynomial `P` has `P(K, tanh K, ψ(K)) = 0` for all small `K > 0`. -/
theorem isoPressure_transcendental (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    ¬ ∀ᶠ K : ℝ in 𝓝[>] 0,
      MvPolynomial.eval ![(K : ℂ), (Real.tanh K : ℂ), (isoPressure K : ℂ)] P = 0 :=
  fun h ↦ aeval_artanh_X_pressure_ne_zero P hP (formal_relation_of_isoPressure_relation P h)

/-- **C15** (Theorem D4, "in particular"): `ψ` is not algebraic over `ℂ(K)`. -/
theorem isoPressure_not_algebraic (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) :
    ¬ ∀ᶠ K : ℝ in 𝓝[>] 0, MvPolynomial.eval ![(K : ℂ), (isoPressure K : ℂ)] P = 0 := by
  intro h
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 3) := by decide
  have hP' : MvPolynomial.rename (![0, 2] : Fin 2 → Fin 3) P ≠ 0 := fun hh ↦
    hP (MvPolynomial.rename_injective _ hinj (hh.trans (map_zero _).symm))
  refine isoPressure_transcendental _ hP' (h.mono fun K hK ↦ ?_)
  have hv : (![(K : ℂ), (Real.tanh K : ℂ), (isoPressure K : ℂ)] ∘ (![0, 2] : Fin 2 → Fin 3)) =
      ![(K : ℂ), (isoPressure K : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.eval_rename, hv]
  exact hK

end Ising3D
