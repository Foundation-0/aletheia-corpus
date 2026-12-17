/- Reading edition
Defines an algebra homomorphism evaluating the coordinate subalgebra through a basis
representation, proving compatibility with products, constants, basis elements and Taylor
power series whose constant term recovers the value.
-/

module

public import P.Consequences.B.BasisCoordinateSubalgebra
public import P.Consequences.F.FormalTaylorSeriesHomomorphism

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace IntegralBasisEvaluation

open Polynomial BasisCoordinateAlgebra

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem restrictCoordinates_mul (f g : coordinateSubalgebra Y) : polynomialCoordinates Y (f * g) =
    productCoordinates 𝓑 (polynomialCoordinates Y f) (polynomialCoordinates Y g) :=
  polynomial_coordinates_eq_of_basis_eval Y (by rw [← basis_eval_mul_basis_eval, weightedGeneratorSum_restrictCoordinates,
      weightedGeneratorSum_restrictCoordinates]; rfl)

theorem restrict_coordinates_add (f g : coordinateSubalgebra Y) : polynomialCoordinates Y (f + g) =
    polynomialCoordinates Y f + polynomialCoordinates Y g :=
  polynomial_coordinates_eq_of_basis_eval Y (by rw [weightedGeneratorSum_add, weightedGeneratorSum_restrictCoordinates,
      weightedGeneratorSum_restrictCoordinates]; rfl)

theorem restrictCoordinates_algebraMap (c : P.L) :
    polynomialCoordinates Y (algebraMap P.L (coordinateSubalgebra Y) c) = fun l => if l = 0 then C c else 0 :=
  polynomial_coordinates_eq_of_basis_eval Y (by rw [weightedGeneratorSum_const]; rfl)

def evaluationHom : coordinateSubalgebra Y →ₐ[P.L] A where
  toFun f := weightedGeneratorSum 𝓑 φ (polynomialCoordinates Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (coordinateSubalgebra Y)), restrictCoordinates_algebraMap, weightedGeneratorSum_const, map_one]
  map_mul' f g := by rw [restrictCoordinates_mul, basis_eval_mul_basis_eval]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (coordinateSubalgebra Y)), restrictCoordinates_algebraMap, weightedGeneratorSum_const, map_zero]
  map_add' f g := by rw [restrict_coordinates_add, weightedGeneratorSum_add]
  commutes' c := by rw [restrictCoordinates_algebraMap, weightedGeneratorSum_const]

theorem evalPolynomialOverMv_mk (a : Fin (𝓑.m + 1) → P.L[X]) (h : weightedGeneratorSum 𝓑 Y.y a ∈ coordinateSubalgebra Y) :
    evaluationHom Y φ ⟨_, h⟩ = weightedGeneratorSum 𝓑 φ a := by
  change weightedGeneratorSum 𝓑 φ (polynomialCoordinates Y ⟨_, h⟩) = _
  rw [polynomial_coordinates_eq_of_basis_eval Y rfl]

theorem evalPolynomialOverMv_basis (l : Fin (𝓑.m + 1)) : evaluationHom Y φ ⟨_, basis_mem_coordinateSubalgebra Y l⟩ = φ (𝓑.ω l) := by
  have h : weightedGeneratorSum 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [weightedGeneratorSum, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : weightedGeneratorSum 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [weightedGeneratorSum, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← evalPolynomialOverMv_mk Y φ _ (h ▸ basis_mem_coordinateSubalgebra Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem evalPolynomialOverMv_poly (q : P.L[X]) : evaluationHom Y φ ⟨_, aeval_mem Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← weightedGeneratorSum_single 𝓑 φ q, ← evalPolynomialOverMv_mk Y φ _ ((weightedGeneratorSum_single 𝓑 Y.y q).symm ▸ aeval_mem Y q)]
  congr 1
  exact Subtype.ext (weightedGeneratorSum_single 𝓑 Y.y q).symm

theorem evalPolynomialOverMv_comp {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : coordinateSubalgebra Y) :
    ψ (evaluationHom Y φ f) = evaluationHom Y φ' f := by
  change ψ (weightedGeneratorSum 𝓑 φ _) = weightedGeneratorSum 𝓑 φ' _
  simp only [weightedGeneratorSum, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def coordinateEvaluation (p : 𝓑.Index2 ⊕ ι) : coordinateSubalgebra Y →ₐ[P.L] P.L := evaluationHom Y (P.x p)

def taylorEvaluationHom (p : 𝓑.Index2 ⊕ ι) : coordinateSubalgebra Y →ₐ[P.L] PowerSeries P.L :=
    evaluationHom Y (TaylorSeriesHom.taylorSeriesHom 𝓑.D (P.x p))

theorem constantCoeff_taylor_eq_value (p : 𝓑.Index2 ⊕ ι) (f : coordinateSubalgebra Y) :
    PowerSeries.constantCoeff (taylorEvaluationHom Y p f) = coordinateEvaluation Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact evalPolynomialOverMv_comp Y (TaylorSeriesHom.taylorSeriesHom 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [TaylorSeriesHom.taylorRingHom_apply2, TaylorSeriesHom.taylorSeries2]) f

end IntegralBasisEvaluation
end ArithmeticResults.Curves2
