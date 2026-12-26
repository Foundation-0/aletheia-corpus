/- Reading edition
Shows that an algebraic complex number fixed by a local Frobenius lies, for all
sufficiently large primes, in the image of the p-adic field and in the valuation ring,
then derives a factorization statement.
-/

import P.PureShimura.P.PAdicTorusApproximationByIsogenies
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.B.BoundedDataInstancesForMatrices
import P.SpecialPoints.M.MatrixInverseBoundedness
import P.SpecialPoints.P.PadicLiftsOfBoundedAlgebraicNumbers
import P.PureShimura.L.LevelStructureCongruenceBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K Polynomial IsLocalRing
open L (harm)
open Lie (isAutomorphismMatrix)
open Transfer4 (queryKey WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open E (toPadicSquareMatrix)
variable {p n l : ℕ} [Fact p.Prime]
theorem algebraic_in_padic_valuation_ring {a : ℂ} (h : IsAlgebraic ℚ a) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition a) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 9 (algebraic_mem_valuationRing_of_large_prime h) fun R => PureShimuraBounds2.QuantitativeReduction.CoordPolynomial.local_integrality_holds R a
variable {H : WeightedLieData n l}
variable {D : Datum2}
theorem coprime_power_factorization_holds (rel : FiniteGrowthAlgebra.chevalleyRelationsStatement) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) (exists_decomp4 : FiniteGrowthAlgebra.iwasawaDecompStatement) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : CoprimePowerFactorizationBound := fun D C g s => by
  have hGrowthBound := (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1
  obtain ⟨σ, u₀, al, e₀, hSmulClosed⟩ := g.model_bound_of_growth_and_coordinates
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, exists_decomp4⟩ := exists_decomp4 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, hQEntriesAlgebraic⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : SquareMatrix D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := PureShimuraBounds2.QuantitativeReduction.inverse_bounded_of_mul_eq_one i₀
  choose c approachInst hc using fun x : Fin D.n × Fin D.n => (algebraic_in_padic_valuation_ring (al x.1 x.2)).ex
  choose c' approachInst hc' using fun x : Fin D.n × Fin D.n => (algebraic_in_padic_valuation_ring (hQEntriesAlgebraic x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := exists_padic_embedding e.toLoc
  have hSigmaFixesQ : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toDominatesLogIterates.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P hMulBound6 BinaryPolynomial2 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q hPowLe14 IsGoodPrime using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ hSigmaFixesQ i j)
  obtain ⟨P, hMulBound6⟩ : ∃ P, ι.mapMatrix P = e.toDominatesLogIterates.P₀ := ⟨P, Matrix.ext hMulBound6⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext hPowLe14⟩
  rw [← hMulBound6] at e₀ hSmulClosed i₀ BinaryPolynomial2
  have hMapMatrixInjective : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := hMapMatrixInjective (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toDominatesLogIterates.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => hMapMatrixInjective (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), ad_map_ringHom, ad_map_ringHom, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have hMapPhi : ∀ β, ι.mapMatrix (φ β) = ratMatrixToComplex β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → FiniteGrowthAlgebra.withinBounds c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.hMemIff14 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (fact_prime.coprime_iff_not_dvd.2 (mt fact_prime.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have hTopCondition : ∀ c, c < p → FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (hTopCondition c₁ (by omega))
  obtain ⟨-, hTopRelation, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, hKMem, hDeltaRelation⟩ := ((aut _ (hTopCondition c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (admissible_mul_inv h)).map φ)).mul (.of_mul_eq_one _ i₁), homogeneous_conj_transfer i₁ e₁ (isHom_intMatrixToReal _ h.2.1.1)⟩).exists
  obtain ⟨k', hKPrimeMem, hKPrimeRelation⟩ := (r2 k (r1 ▸ hKMem)).2.2
  obtain ⟨u, u1, t, t1, k₀, hBaseKMem, rfl⟩ := (exists_decomp4 ⊤ _ _ (ok c₃ (by omega)) k' hKPrimeMem).2
  obtain ⟨k₁, hNewKMem, hNewKRelation⟩ := (hTopRelation k₀ hBaseKMem).2.2
  obtain ⟨b, hBMem, hBSpec⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← hBSpec, mul_smul, hDeltaRelation, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← hNewKRelation, ← mul_assoc (u * t),
      ← mul_assoc k, hKPrimeRelation, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem hBMem (intCast_mem _ _)) (hTopRelation k₁ hNewKMem).2.1
  obtain ⟨v, v1, v2⟩ := intertwine_unipotent_of_section i₁ e₁ (unipotentRadical_le_expGroup σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := torus_element_diagonal_padic t1
  obtain ⟨β, hBetaMem, w, dg, hBetaRelation⟩ := exists_isogeny_diagonal_scaling e σ i₀ e₀ hSmulClosed ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fact_prime.ne_zero
  have hMappedTauNonzero : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 fact_prime.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonal_mem_matrix_ring fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toDominatesLogIterates.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (hBetaRelation i) ((e.hMemIff14 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have hMapPMem : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomial2
  have hMapQMem : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := IsGoodPrime
  have m₃ := mul_mem (mul_mem (mul_mem hMapPMem m₁) m₂) hMapQMem
  rw [map_mul, map_mul, map_mul, map_mul, curve_valuation_ratio_cases (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [hMapPhi, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (hMappedTauNonzero i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, hGammaMem, x1⟩ := exists_isogeny_approx_integral approximate_nilpotent_ad_exp hGrowthBound h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.hMemIff14 _).1 (m₃ i j))
  obtain ⟨⟨j, hJSpec⟩, y2⟩ := mul_mem hGammaMem hBetaMem
  obtain ⟨d', hDSpec, hDRelation⟩ := isogeny_coprime_degree_of_integral (p := p) (isogeny_trans h hJSpec) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, hDSpec, hDRelation, admissible_inv hJSpec, eqv_of_congr three_pos (by rw [← padic_inv_eq_of_admissible hJSpec, adelic_map_one]; exact (levelSet_inv_mem h3 y2).2.1),
    by rw [mul_assoc, admissible_mul_inv hJSpec, mul_one]⟩
end PureShimura2.LatticeModel.B
