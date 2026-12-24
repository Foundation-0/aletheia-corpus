/- Reading edition
Proves, with an explicit exponent quadratic in the squared dimension, that the
endomorphism algebra is a field spanned by integral matrices whose action on period
vectors grows polynomially in the height parameter.
-/

import P.PureShimura.B.BoundedGeneratorsViaLevelSeparation
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.N.NumericalDomainAndReductionBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Module NumberField PureShimura2.L PureShimura2.E.Estimates31
open W (isIrreducibleDatum boundedIntegralGeneratorData)
open Transfer4 (queryKey)
theorem endomorphism_field_integral_span_bound : SubdataAndModularForms.BoundedGeneratorAlgebraField := fun n => ⟨(1 + (2 * (n * n) + 2) * (n * n)) * 2, fun D X hn s hX => by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (adCentralizer D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (adCentralizer_mul_comm D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := exists_scalar_mul s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : boundedIntegralGeneratorData D = adCentralizer D.L ℚ := Set.ext fun _ => mem_centralizer_iff3.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* SquareMatrix D.n ℚ), ∀ ω, ω ∈ adCentralizer D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨adCentralizer D.L ℚ, f.toField, (adCentralizer D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ adCentralizer D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have hIntegral : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have hMapBasis : z (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (killingMatrix2 D.L ℤ).det ≠ 0 := fun q => killing_det_ne_zero (R := ℚ) D.mem (by rw [← hMapBasis, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((killingMatrix2 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (killingMatrix2 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := exists_integral_trace_representative ρ (hIntegral (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff3.1 (m x), mul_assoc, mem_centralizer_iff3.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff3.1 (m ξ), mul_assoc, ← ad_mulVec_of_mem (m ξ), ← killing_eq_trace_ad_mul, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(killingMatrix2 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (killingMatrix2 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have hNatAbsLe := Int.natAbs_le_of_dvd_ne_zero (discr_dvd_of_dual_integrality _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ hIntegral A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at hNatAbsLe
  obtain ⟨b, hb⟩ := PadicLevelBounds.HasBoundedProjectiveCoords.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (adCentralizer D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ adCentralizer D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (queryKey '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((killingMatrix2 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ adCentralizer D.L ℝ := r ▸ ratCastMatrix_mem_adCentralizer (m _)
  obtain ⟨P, P', d, u, q, w⟩ := exists_simultaneous_diagonalization4 (Q := D.twistedKillingForm y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * T := matrix_ext_of_dot_mul_vec fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killingForm_centralizer_symm c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (mem_centralizer_iff3.1 c y) 2).smul_right (2 : ℝ))
    rw [Datum2.twistedKillingForm, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [SubdataAndModularForms.hPolar, SubdataAndModularForms.hPolar, q, w, pow_mul]
  refine quadratic_bound u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := eigenvalue_eq_complex_embedding ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast nat_pow_bound rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) hNatAbsLe)⟩
end PureShimura2.BinaryField
