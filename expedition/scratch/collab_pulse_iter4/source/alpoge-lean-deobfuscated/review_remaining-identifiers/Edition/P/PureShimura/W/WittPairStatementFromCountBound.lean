/- Reading edition
Derives a large-prime statement from a counting hypothesis on fibers, using normalized
inputs for large primes and a monotonicity step to transfer the conclusion.
-/

import P.PureShimura.D.DerivationLiftsAndAdjointRelations
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.L.LargePrimeNormalizationBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex PreservesIntegralityOnKernel BoxTagIndex SchemeClass)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N k : ℕ} {a a' : LevelStructure2 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (SquareMatrix D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : SquareMatrix e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : SquareMatrix e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem witt_pair_statement_of_count_bound (output : boundedFiberWitnesses) : AnnihilatingPolynomialExists := fun D 𝒞 g _ => (normalized_inputs_for_large_primes g.hH.1).imp_of_const fun c h => ⟨h.1, by
  rintro p _ e rfl l M hMProp a m a' m' N κ
  have := (e.approxData.phi _ a m).1
  have := a.torsion_bound_of_projection_inputs
  have := hermitianDomain2 a.eq_one_of_pow_eq_one_of_reduction
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, congruentModAwayFromP (3 * M) (auxWidth p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.approxData.tg M hMProp a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := doubleCoverPoly ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.eq_one_of_pow_eq_one_of_reduction.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_factor_of_pow_smul_eq (k := k) t
  obtain ⟨z, -, hZOrth, hTopGram, rfl⟩ := (T.periodPoints2 _ _ c').2 ⟨α, (weightLevelSet (three_mul_pos_of_coprime hMProp) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : IsCompatibleSpecialization2 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp hZOrth.symm, congrArg e.w.V.subtype.comp hTopGram.symm, c2.symm, (Nat.cast_ne_zero.2 fact_prime.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact det_unit_and_eq_inv_mul_vec o' t1 t⟩
  have v := @eq_zero_of_closure e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, IsCompatibleSpecialization2 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := exists_sqZeroDerivationHom_compatibleSpecialization T ((h.2 p _ fact_prime l (Witness.coe_add_le_add2 e.toTaggedSlotIndex)).2 _ _ a.torsion_bound_of_projection_inputs (Ideal.mem_span_singleton_self _)) m m'
      (AuxiliaryHypothesis.mvPowerSeries (output.2 p e.toLoc).2.1) f fl (ofDerivation (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((dualNumberHom_snd s _ (ofDerivation (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
