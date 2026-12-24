/- Reading edition
Combines several abstract hypotheses on decompositions, lifting, approximations,
derivation bases and Frobenius uniqueness into a single target statement, whose meaning
depends on the undefined predicates involved.
-/

import P.PureShimura.I.IntegralGroupElementsAndLifting
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LevelThreeGaloisConstantExistence
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : LocalAlgebraicChart n m R} {U J : degreeFactor2 p W m}
theorem assemble_core_statement (h : FiniteGrowthAlgebra.automorphismDecompStatement) (h' : FiniteGrowthAlgebra.langLemmaStatement) (ex : liftExists4) (el : liftingProperty) (quarterMin : AdmissibleExtension) (cl : InitialStructureAndFrobeniusCriterion) (e1 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (fb : FrobeniusStructureUnique) : LevelStructureDeepening :=
    fun n l H s => by
  obtain ⟨c, c0, κ, ignoreExtra⟩ := exists_level_three_constant h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U hSigma hU I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, padic_congr_zero⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, map_one9 σ⟩, padic_congr_zero⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U hSigma hU).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], TorsionApproximation p T → IsGoodRing H T := fun P => (κ.std_properties _ (factorial_isUnit_of_lt_prime hp hc (base_scale_input P))).1
  obtain ⟨u, idealUnit, -, hUnitMem⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := exists_frobenius_lift_all_levels ex el hp hc κ ignoreExtra U.pad I.ok.1.pad.2 idealUnit (hu u hUnitMem) k
  let V : degreeFactor2 p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ comp9 U.intervalProjection2 b.intervalProjection2⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V hSigma
  obtain ⟨η, hEta, hη⟩ := exists_idempotent_detecting hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, hLocalMap, hLocalControl, ub⟩ := loc η
  have hm' : harm U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have hCompEq : I'.c.φ.comp π = π.comp ψ := frobenius_commutes_of_etaleModP el hp b.pad b.intervalProjection2 J.pad b.ignoreExtra I'.ok.1.pad.2 b.stabilizer_proj_eq_of_cond_indep φ'
  have hMappedG : isFiberwiseGroupValued H (g.map π) := ⟨isAutomorphism_map b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := map_frobenius2 hCompEq b.eq
  obtain ⟨I₁, x₁, e₁⟩ := exists_liftingInputData_mul_left e3 hSigma (γ J.pad) w I' (map_ringHom2 (map_ringHom2 idealUnit i) π) (by rw [G', hUnitMem, Matrix.map_mul, pScaling_map]; rfl)
    (map_ringHom2 b.aut π) hMappedG sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (finite_of_finite_mod_p π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f hSupported hMem ⟨v, hVector, hValuation, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := hLocalMap y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π hEta).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := hLocalControl (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U hSigma).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := exists_algClosed_ker_eq Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.mulVec_surjective F f z
    have := map_eq_zero_of_mem z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := bounded_det2 (map_ringHom2 (supported_top_iff_automorph.2 hSupported.1) φ)
    have hConstraint := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ isWeightTriangular_mul (inv10 (isWeightTriangular_map hMem φ) d)
      (cm ▸ isWeightTriangular_mul (isWeightTriangular_mul weight_diagonal_lowerTriangular (lowerTriangular_of_automorphism hVector)) hMem))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (uniformization_map3 f₀ y hConstraint)
    have hPointData := map16 I.fr.1 y
    have de := bounded_det2 (supported_top_iff_automorph.2 hPointData.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', isFiberwiseGroupValued H θ' ∧ isWeightTriangular H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, mul23 hSupported (inv5 (γ P) hPointData),
      isWeightTriangular_mul hMem (inv10 (isWeightTriangular_map I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : Intertwining2 φ (hCofWeight p H μ A * u.map y) (hCofWeight p H μ A * v) θ := eq_of_mul_right_eq de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← map_map_comm_of_intertwine hConstraint.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, hUnitMem, Matrix.map_mul, Matrix.map_mul, pScaling_map, mul_assoc (θ.map φ)])
    have hTheta : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) θ := ⟨i'.1, subfamily_of_twisted_relation w P (map_ringHom2 idealUnit y) hVector f' c₁⟩
    rw [Intertwining2, ← mul_assoc, ← weight_diagonal_commute (map_ringHom2 hTheta φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, hGram⟩, hUnique⟩ := b.un A φ y θ P l hConstraint.symm hTheta padic_congr_zero (by
      rw [← pScaling_mul_left_cancel P.1 c₁]; simpa only [one_mul] using mul22 hValuation (padic_congr_refl (g := θ)))
    obtain ⟨t, rfl, hTranslation⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := exists_algClosed_ker_eq M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (natCast_mem_maximal P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (map_eq_of_congr_succ_char_p hGram p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact mul22 hGram padic_congr_refl⟩, fun t' ⟨hPointEq, y2⟩ => hTranslation _ (hUnique _ ⟨hPointEq, ?_⟩)⟩
    rw [ev, hPointEq] at y2
    exact padic_congr_cancel_unit_right de y2
  · obtain ⟨f, hf, t⟩ := eq_zero_of_zsmul_eq_zero el quarterMin hc κ hSigma σ ((e3 p W m U hSigma).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (map_ringHom2 b.aut π) hMappedG sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact mul22 t padic_congr_refl⟩
end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
