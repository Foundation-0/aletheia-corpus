/- Reading edition
Realizes the centralizer algebra as a totally real number field with degree and
discriminant bounds, and shows that level-divisible-by-three congruence elements commute
with every centralizer element.
-/

import P.PureShimura.T.TotallyRealEndomorphismFields
import P.PureShimura.I.IntegralAdjointCastsAndCommutation
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences
import P.PureShimura.F.FixedFormForcesIdentityEndomorphism
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.T.TracesDiscriminantsAndEigenvalueEmbeddings
import P.PureShimura.M.MatrixRepresentationsOfNumberFields

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Complex Module Polynomial NumberField PureShimura2.L PureShimura2.E.Estimates31 PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open W (isIrreducibleDatum boundedIntegralGeneratorData)
variable {D : Datum2}

theorem kerFixedField (s : isIrreducibleDatum D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* SquareMatrix D.n ℚ),
    Set.range ρ = boundedIntegralGeneratorData D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (killingMatrix2 D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (killingMatrix2 D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : SquareMatrix D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((killingMatrix2 D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (adCentralizer D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (adCentralizer_mul_comm D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := exists_scalar_mul s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : boundedIntegralGeneratorData D = adCentralizer D.L ℚ := Set.ext fun _ => mem_centralizer_iff3.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* SquareMatrix D.n ℚ), ∀ ω, ω ∈ adCentralizer D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨adCentralizer D.L ℚ, f.toField, (adCentralizer D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ adCentralizer D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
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
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, hNatAbsLe, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (realMatrix (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := eigenvalue_real_of_self_adjoint_posDef (hodgeMetric_posDef2 D.mem) (transpose_mul_hodgeMetric_comm (ratCastMatrix_mem_adCentralizer (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : Vec2 D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => hControl5 (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open LinearGroup.IntegralAdjointCasts in
theorem congruence_commutes_with_centralizer {M : ℕ} {γ : IntGL D.n} (d : 3 ∣ M) (h : γ ∈ D.level2 M) : ∀ ω ∈ boundedIntegralGeneratorData D, ω * SubdataAndModularForms.queryKey γ = SubdataAndModularForms.queryKey γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from BinaryField.ad_map_ringHom (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((canonical_heights_holds3 D M).1 γ).1 h
  have k : ∀ z, ConsistentWithZero (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := eq_of_consistent LinearGroup.hCombined3 (hodgeMetric_posDef2 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => LinearGroup.congr_refl2) (fun _ _ => γ.mul_inv ▸ LinearGroup.congr_refl2) (LinearGroup.sameValueAt_of_dvd d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨transpose_hodge_commute (commute_ad_real_of_int c) _, _, fun x => by
      rw [mul_assoc, L.harm.inv2 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end PureShimura2.BinaryField
