/- Reading edition
Gives a bounded constant making rings with invertible factorial satisfy all goodness and
invertibility conditions, and uses it with a bounded fiber model to derive an estimates
statement.
-/

import P.PureShimura.C.ChevalleyIntegralModelsAndEstimates
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.U.UniformFactorialBoundAssembly
import P.PureShimura.C.ChartLiftingAndCosetStatements
import P.PureShimura.E.ExplicitPrimeThresholdBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing
variable {Λ : AuxVar2 l} {ν μ : Fin l → ℤ}
theorem Std.exists_full_good_ring_bound (σ : Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → IsGoodRing H R ∧ AdmissibleRing H R ∧ ControlAssignment H R ∧ MatchedBasicDescends H R :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 1 σ.dominanceTransferBound fun _ => PureShimuraBounds2.QuantitativeReduction.weightedLie_bound_of_step σ.dominanceTransferBound (PureShimuraBounds2.FiniteGrowthAlgebra.exists_uniform_factorial_bound σ)
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : FrobeniusLiftDatum p φ)
include w
end
theorem estimates_of_bounded_fibers_model (fiberWitnesses : LatticeModel.boundedFiberWitnesses) : FrobeniusChartsAndTransfer.FiniteCosetRepresentatives2 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.exists_full_good_ring_bound
  refine (FrobeniusLiftNormalForm.exists_explicit_prime_threshold fiberWitnesses s c).imp_of_const fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := frobeniusLiftDatum_of_loc fiberWitnesses e
  have γ := (hc e.W (w.scaleParameter (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 hUnitRel => ?_, exists_finite_coset_reps ⟨fun x x' => ∃ g : SquareMatrix e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      FrobeniusChartsAndTransfer.diagScale p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z hOneLeZ2 y dvd_of_hat_eq_zero using fun a b => w.exists_lt_pow_dvd_sub (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.frobeniusOnValuationRing a b - g a b)
    obtain ⟨g', -, -, hgSpec⟩ := γ.G_le_units g1
    have hNuBound : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.standard_statement.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * FrobeniusChartsAndTransfer.diagScale p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [FrobeniusChartsAndTransfer.diagScale, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, hInvSpec⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (FrobeniusChartsAndTransfer.diagScale p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.upper_companion.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (hNuBound k)).1, fun k => (abs_le.1 (hNuBound k)).2⟩, fun a b => ⟨z a b, hOneLeZ2 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [hInvSpec, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', hgSpec, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (dvd_of_hat_eq_zero a b)))
  exact co e.W (.id _) e.frobeniusOnValuationRing N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (hUnitRel a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)
end PureShimura2.FiniteGrowthAlgebra
