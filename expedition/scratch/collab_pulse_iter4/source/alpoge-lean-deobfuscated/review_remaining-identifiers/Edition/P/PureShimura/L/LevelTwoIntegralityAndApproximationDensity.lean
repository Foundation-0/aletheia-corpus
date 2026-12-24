/- Reading edition
States and proves level-two integrality of graded automorphisms with invertibility and
bounded lattice properties, and states density of chart approximations under bounded
transported elements, assembled from supplied hypotheses.
-/

import P.PureShimura.B.BoundedLatticeElementsAndChartApproximation
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.L.LargePrimeQuantifierCombinators
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 MvPowerSeries
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : WeightedLieData n l} {μ ν : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {g u x : SquareMatrix n A}
end
def integralAutomorphismLevelTwo : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e _ => (∀ g ∈ FiniteGrowthAlgebra.G e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) (⊤ : Subring e.W), isAutomorphismMatrix e.H.L g) ∧
  (∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, ∃ g' ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, g * g' = 1) ∧ ∀ N, ∀ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, Upper p e.H ⊤ (2 * N) x ∧ isWeightTriangular e.H e.μ x
theorem integral_automorphism_level_two_holds (w : boundedFiberWitnesses) (rel : FiniteGrowthAlgebra.chevalleyRelationsStatement) : integralAutomorphismLevelTwo := fun s => (rel _ _ s.H s.hH.1).imp_of_const fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (isUnit_of_p_dvd_sub_unit (exists_rat_point_near w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨upper_mul (diagScale_bounded (abs_weight_dot_le_one2 e.toTaggedSlotIndex) q) (upper_zero_of_automorphism (diagEntryForm (r g m.1).1)), isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (lowerTriangular_of_mem_G m.1)⟩⟩
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {α β : SquareMatrix D.n ℚ} {d k M N : ℕ}
def approximationDensityStatement : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 22)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {L _ U _} I => U.Db → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ levelCongruenceSet D p 3, U.Lower2 {z | ∃ x' g, isAutomorphismMatrix e.H.L g ∧ approxChartWitness N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem approximation_density_holds (w : boundedFiberWitnesses) (base15 : integralAutomorphismLevelTwo) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (preserves_of_rel : EqualizerImageLower) (inducedMap : GroupStructureAndHeckeTori) : approximationDensityStatement := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc base15) <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <| forAllLargePrimesEnv_mp preserves_of_rel <| forAllLargePrimesEnv_mp inducedMap <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ inducedMap _ preserves_of_rel _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ base15 N M c a m U φ I l nb hIndexCondition _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := base15.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, hFamilySpec⟩ := e.approxData.fin M c
  obtain ⟨κ, hKappaSpec, hKappaBound⟩ := weightLevelSet (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (mem_ideal_of_weightedHomogeneous hIndexCondition (preserves_of_rel _ E₀ mem_roots_map_of_eval_eq_zero M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × SquareMatrix D.n (ZMod (3 * M)) => {z | ∃ x' g, isAutomorphismMatrix e.H.L g ∧
    approxChartWitness N i.1.1 (κ i.2) (z.comp I.x) x' (g * (diagScale p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, hKappaSpec i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, hUSpec, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := mem_roots_map_of_eval_eq_zero
  obtain ⟨τ, s, hs, ⟨h, hTauSpec, hTypeBound, hTypeCondition, hTypeCondition2⟩, v⟩ := f.ty2 N ν hν
  have k := isogeny_trans (isogeny_trans hTypeBound (pow_height_and_renaming f.del.1 f.del.2 N).1) (admissible_inv hb)
  obtain ⟨d', β', hDPrime, hb', hGraphRelation⟩ := (inducedMap.2.2.1 _ (mem_gen_of_admissible k)).2
  rw [padic_inv_eq_of_admissible hb', ← adelic_map_mul] at hGraphRelation
  replace hb' := admissible_inv hb'
  generalize β'⁻¹ = β' at hb' hGraphRelation
  have hCancelBeta : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, admissible_inv_mul hb, mul_one]
  have ha : IsBoundedIsogeny D D (p ^ (2 * N)) _ := height_of_coprime2 (hDPrime.mul_left cd) (by convert isogeny_trans hb' k using 1; ring) hGraphRelation
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at hCancelBeta ha hGraphRelation
  obtain ⟨a', m', hAPrime, E', u'⟩ := hFamilySpec _ (e.rowSchedule _ _ _ ha (inChart_of_onChart u))
  obtain ⟨i, hi⟩ := hKappaBound α ha hGraphRelation
  obtain ⟨x, ε₀, -, e2, -, hEstimate, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (iota_injective2 e.toLoc)) (left_cancel_of_onChart u (show netParams e ε₀ * E = netParams e ε * E by
    simpa only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one] using congrArg (fun x : EnvironmentMatrix e => x * ratMatrixToComplex β⁻¹) (hEstimate.trans hUSpec.symm)))
  obtain ⟨x', ε', rfl, f2, -, hEstimatePrime, -⟩ := r M c a' (f1 m') β' hAPrime E' ⟨d', hDPrime, hb'⟩ (translate_translate_basepoint_eq hTauSpec hCancelBeta ▸ u')
  have b := bounded_mul4 (diagEntryForm (base15.1 _ m₀.1)) (map_ringHom2 (diagEntryForm I.fr.1.1) z)
  obtain ⟨g, g2, hConjRelation⟩ := conj (exists_rat_point_near w _).2.1 (diagScale_bounded (abs_weight_dot_le_one2 e.toTaggedSlotIndex) hν) (bounded_mul4 (diagEntryForm e2) (nonsing_inv b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (bounded_det2 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact AuxiliaryHypothesis.mul_apply_mem (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (bounded_mul4 (nonsing_inv (diagEntryForm f2)) (bounded_mul4 (diagEntryForm (base15.1 s (Submonoid.mem_sup_left hs.1))) (diagEntryForm g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left hDPrime, mul_one β ▸ isogeny_trans hb (admissible_one2 hb'.1), one_mul β' ▸ isogeny_trans (admissible_one2 hb.1) hb', rfl, hTauSpec, hTypeBound, hTypeCondition, hTypeCondition2, hCancelBeta⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (diagScale p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * diagScale p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (bounded_det2 b), mul_assoc s, ← mul_assoc (diagScale _ _ _ _ _ _), ← hConjRelation]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := exists_diagonal_of_mem_torus ht
  obtain ⟨s, rfl⟩ := exists_diagonal_of_mem_torus hs.1
  have cm : diagonal t * netParams e (diagonal s * diagScale p e.H e.μ N ν e.W) = netParams e (diagonal s * diagScale p e.H e.μ N ν e.W) * diagonal t := by
    rw [diagScale, diagonal_mul_diagonal, show netParams e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : netParams e ε'⁻¹ * netParams e ε' = 1 := by
    rw [← complexify_mul2, nonsing_inv_mul _ (isUnit_det2 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = netParams e _ * E
  rw [← mul_one α, ← admissible_mul_inv hb, ← mul_assoc, hCancelBeta, ← Matrix.one_mul E', ← i, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), hEstimatePrime, Matrix.mul_assoc _ (netParams e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, complexify_mul2 _ F, ← Matrix.mul_assoc _ _ (netParams e F), cm, Matrix.mul_assoc _ _ (netParams e F), ← hUSpec, complexify_mul2 ε'⁻¹, complexify_mul2 _ ε₀]
  simp only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one])
end PureShimura2.FrobeniusChartsAndTransfer.centralizerSet
