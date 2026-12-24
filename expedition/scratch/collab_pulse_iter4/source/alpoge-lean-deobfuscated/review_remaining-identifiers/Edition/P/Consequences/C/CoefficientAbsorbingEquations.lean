/- Reading edition
Replaces non-unit coefficients of polynomial equations by new coordinates, proving the
resulting equations stay homogeneous, are satisfied by the embedding, and force the
original equations on normalized points.
-/

module
public import P.Consequences.U.UnitCoordinateEmbedding
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev NonunitCoeffIndex (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def indexedCoeff (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : NonunitCoeffIndex σ) : F := (σ s.1).coeff s.2

def coefficientSlot (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (NonunitCoeffIndex σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def liftedEquation (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (NonunitCoeffIndex σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, coefficientSlot σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem isHomogeneous_stageSlot {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : Homogeneous2 σ) :
    Homogeneous2 (liftedEquation k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [liftedEquation, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hSumAlpha : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (leadingCoefficientSpace _ r (l, coefficientSlot σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (leadingCoefficientSpace _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [hSumAlpha] using this

theorem aeval_embedding_stageSlot [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (extendedCoordinates2 z (indexedCoeff σ)) (liftedEquation k σ p) = z p.1 * aeval z (σ p.2) := by
  have hWitness : ∀ α ∈ (σ p.2).support, extendedCoeffFactor (indexedCoeff σ) (coefficientSlot σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [coefficientSlot, h1, extendedCoeffFactor]
    · simp [coefficientSlot, hα, h1, extendedCoeffFactor, indexedCoeff]
  have hnone : extendedCoeffFactor (indexedCoeff σ) (none : ExtendedCoeffIndex (NonunitCoeffIndex σ)) = 1 := rfl
  simp only [liftedEquation, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [extendedCoordinates2, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hWitness α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem aeval_eq_zero_of_stageSlot {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (NonunitCoeffIndex σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (leadingCoefficientSpace _ r (o, none)) = 1)
    (hc : ∀ s, x (leadingCoefficientSpace _ r (o, some (s, 0))) = algebraMap F K (indexedCoeff σ s))
    (hx : ∀ i, aeval x (liftedEquation k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (leadingCoefficientSpace _ r (l, none))) (σ i) = 0 := by
  have hWitness : ∀ α ∈ (σ i).support, x (leadingCoefficientSpace _ r (o, coefficientSlot σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [coefficientSlot, h1, ho]
    · simp [coefficientSlot, hα, h1, hc, indexedCoeff]
  have h := hx i
  simp only [liftedEquation, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [hWitness α hα]

end ArithmeticResults.LogCotangent2.heightBoundTransfer
