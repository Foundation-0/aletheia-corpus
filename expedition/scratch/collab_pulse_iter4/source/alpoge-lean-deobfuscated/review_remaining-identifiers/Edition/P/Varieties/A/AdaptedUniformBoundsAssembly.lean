/- Reading edition
Combines monotonicity of number-field bounds in the constant and height with
specialization bounds, height estimates, and generic point descent to prove uniform bounds
polynomial in M and the discriminant.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SpreadingOutProjectiveRelations
import P.Varieties.U.UniversalHomogeneousFamilySpecialization
import P.Varieties.C.CoefficientSpecializationAndReduction
set_option autoImplicit false

namespace ProjectiveVarieties2.B
open MvPolynomial NumberField SmoothHypersurfaces2 SmoothHypersurfaces2.ValuationCoefficientBounds

theorem PolySystem.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → Poly2 N K} (l : c ≤ c') (l' : H ≤ H') :
    BoundedHeightModel2 n c H G → BoundedHeightModel2 n c' H' G := fun ⟨L, R, hOneLeITwo, hAlphaLe, hOneLeSecondConst, hScaledSecondLe, hCubicBoundLe, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, hOneLeITwo, hAlphaLe, hOneLeSecondConst, hScaledSecondLe, hCubicBoundLe, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => CoefficientSpecialization.size_mono41 l' (h α)⟩

theorem PolySystem.coeffEval_map {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → Poly2 N A) (P) : coeffEval2 (quarterMin f G) P = f (coeffEval2 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [coeffEval2, quarterMin, coeff_map] : coeffEval2 (quarterMin f G) = f.comp (coeffEval2 G)) P

theorem adapted_uniform_bounds_of_inputs : ImportedFoundations → IntegralityCertificatesExist → IntegralLogTensorExpansion → SpecializedRatioHeightBound → GenericPointBaseChange → GeneralTypeDescendsFromSpecialization → SpecializationNumberFieldBounds → AdaptedUniformBounds := by
  intro o expTwoPiI fb exceptionRate hGlConj gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, hPeriodPair⟩ := UniversalCoefficientFamily.exists_universal_homogeneous_family (Fin N) (Fin q) d
  obtain ⟨e⟩ := expTwoPiI N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hEquiv : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), hasIntegralModel (N - (n + 1)) O (eval2 G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (coeffEval2 G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (eval2 G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [eval2, quarterMin, coeff_map]; rfl) (exists_congr fun l => by rw [eval2, PolySystem.coeffEval_map]; rfl)
  obtain ⟨c, hc⟩ := o.exists_finite_prime_cover ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → IsGeneralTypeSystem n d (eval2 G y) →
    (E.IsAdapted M fun O => hasIntegralModel (N - (n + 1)) O (eval2 G y)) → BoundedHeightModel2 n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (eval2 G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact PolySystem.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases hBasis21 : IsGeneralTypeSystem n d (eval2 G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) hBasis21⟩
    obtain ⟨fa, R, _, _, x, g1, g2, hComp, hArithInv⟩ := hBasis21
    obtain ⟨pt, -, -, up⟩ := hGlConj N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, hjSpec⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, hPiNeZero, hTauSpec, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 hComp hArithInv hjSpec
    obtain ⟨u₀, w, u0, hw⟩ := AffineChartSpecialization.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', hUnitNe, h1⟩ := exceptionRate K ι e.t p m y (fun l => coeffEval2 G (e.φ l)) τ π top ind hPiNeZero (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ hasIntegralModel (N - (n + 1)) O (eval2 G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (coeffEval2 G (e.φ l))) = 1 :=
        and_congr_right fun h => (hEquiv K O y).trans (and_iff_right fun _ _ => mem_hom_iff_intertwines v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j hComp hjSpec).1 (hjSpec.2.2.trans g2) hTauSpec
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, hcPos, h3⟩ := exists_exp_log_poly_bound a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 hUnitNe) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, hHeight⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine PolySystem.up hcPos hHeight (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => CoefficientSpecialization.size_mono41 (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((hEquiv F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.sizeHeightComparison F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := hPeriodPair K G' p.1.1
  exact hc K y hr M M0 p go

end ProjectiveVarieties2.B
