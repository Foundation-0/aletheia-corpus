/- Reading edition
Derives the étale lifting statement under localization from several auxiliary hypotheses,
giving the valuation-separation conclusion with an explicit exponent depending on the
complexity bound.
-/

import P.SpecialSubvarieties.R.RowScheduleBoundStatements
import P.PureShimura.G.GaloisLocalExpansionAssembly
import P.PureShimura.E.ExplicitTowerBoundEstimates

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.R
open Matrix Complex MvPolynomial PureShimura2 PureShimura2.H PureShimura2.Datum2 NumberField
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 IsSpanQuotient upper_companion)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair IsEquivariantSheetCover SubFamily)
open MixedShimura2.Special2 (coordinateRatio ht LaurentPoly isInertConjugate)
open Classical in
def ValuationTowerBound : Prop := ForAllLevels fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (embed2 (C.θ 3) c₀ p)) →
  PureShimuraBounds2.ScaleAtLeast65536 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → PureShimuraBounds2.EffectiveResidueSeparation.residueSeparationBound C ζ m₀ X → (∀ ψ ∈ Ψ, PureShimuraBounds2.EffectiveResidueSeparation.Condition t (N * ψ) X) →
  ∀ a m (I : BoundedIndexData C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : Place2),
    IsAdaptedTower Ψ N e a t → I.c₀ = c₀ → ¬ I.t → FieldInequalityAt I ζ x (fun i => y i) → GrowthBounds.E 9 X ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    isValuationSeparated I ζ m₀ (GrowthBounds.E 9 X) P x y 𝒬
end MixedShimura3.R
namespace PureShimura2.H.LocalExpansionGalois.BoundedDatumAssembly
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H.HeightBoundedAlgebraics PureShimura2.H.SpecializationSeparation PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness
open Siegel2.F (embed2)
open GrowthBounds (E)
open PureShimuraBounds2.EffectiveResidueSeparation (Condition)

open Classical in
theorem etale_lifts_under_localization_holds (theta_values_galois_transform : GaloisConjugationStatement) (hm : SlotPermutationRigidity) (pairModel_property : KummerInertiaRootGeneration) (pu : DifferenceCoefficientValuationBound) (key_lemma_holds : PureShimura2.N.InertiaAutomorphismRoot) : MixedShimura3.R.ValuationTowerBound := by
  intro D C ζ hz m₀ n N e M B K _ _ _ j Ψ t b c₀ p hp hPBound e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = psiWithZero
  intro hb hB lt fr hψ
  have h0 : Ψ ⊆ psiWithZero := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  have h2 : ∀ ψ ∈ psiWithZero, Condition t (N * ψ) B := fun ψ h => ((@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ h)).elim
    (fun h => by rw [h, mul_zero]; exact PureShimuraBounds2.EffectiveResidueSeparation.integral_zero2 hB) (hψ _)
  have h3 : psiWithZero.card ≤ B := hΨ ▸ (@Finset.card_insert_le _ _ (_) _).trans (by omega)
  have cr : Fintype.card (Fin (C.r 3)) ≤ B := by rw [Fintype.card_fin]; omega
  obtain ⟨q, hq, eq⟩ := PureShimuraBounds2.EffectiveResidueSeparation.exists_common_annihilator_family hB (T := t) (a := fun c => N * b (some c)) cr fun c => h2 _ (hb _).1
  obtain ⟨W, slotLabels, hPowerLower, exponentialParameterOffset, v0, v1, v2, v3, hInitialBound, hValBound, v6, hLastSpec⟩ := exists_E_bounds_le_E_nine hB (N := N) (M := M) (n := n) (by omega) (by omega) (by omega)
  generalize E 1 B = c1 at hq v1
  have x1 := (PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) e).mul .id2
  have hMulId := x1.mul .id2
  have hSumConst := (hMulId.add .id2).add (PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) (c1 + N * M + 1))
  have hOneLeZ2 := (hSumConst.mem_roots_map_of_eval_eq_zero.mem_roots_map_of_eval_eq_zero.add (PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) 1)).add (((((PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) (n ^ n)).mul hSumConst).pow
    (Fintype.card (Fin (C.r 3)))).mul hSumConst).pow 2)
  have hConstMulId := (PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) m₀).mul .id2
  have h4 := ((((PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) (N * M)).add (PureShimuraBounds2.EffectiveResidueSeparation.Place2.id2.pow B)).add (x1.add (hMulId.mul hMulId))).add
    ((hConstMulId.mul hConstMulId).mul (((hOneLeZ2.mul hOneLeZ2).mul (hOneLeZ2.mul hOneLeZ2)).add ((hOneLeZ2.add (PureShimuraBounds2.EffectiveResidueSeparation.Place2.const (X := W) 1)).mul hOneLeZ2)))).ex exponentialParameterOffset
  rw [hInitialBound] at h4
  generalize E 9 B = inertia_of_inputs at hValBound hLastSpec
  refine fun a m I s s' x k _ y P 𝒬 tow hI ht' loc hLocal z0 r1 r2 hWAux hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl hPl => ?_⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  obtain ⟨𝓔, g1, g2⟩ := cut2 hB j psiWithZero ht.1 (fun r => h0 (tow.2.1 r)) h3 hPBound (by omega) h2
  rw [v6] at g1
  replace h4 := h4 (P + Y) (by omega)
  obtain ⟨L, _, _, _, i, J, T, hT, hEmbeddingSpec, mon, tr⟩ := chart2 ht j fun r => e * Nat.card Λ.G * a (t r)
  have hMNeZero : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ hMNeZero
  have ju : ∀ o, J (i (b o) / M) = zetaThetaCoord C ζ I.c₀ p o := fun o => by
    rw [map_div₀, hEmbeddingSpec, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := exists_bounded_poly_lift Λ hp p0 J fun c => ju (some c)
  have hGroupCardLe : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have hScaledCardMulLe : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e hGroupCardLe) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, hRSpec, hRBound⟩ := exists_finset_bounding_root_diffs hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (small_mono31 hq' (by omega)) (small_mono31 hq (by omega)) (mul_pos hPBound M0) (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((diagonalEqualizer.coord3 _).pow _).mul (diagonalEqualizer.coord3 _)).mono (by have := hScaledCardMulLe (ha _ (tow.2.1 r)).le; omega) (by simpa using one_le_two_pow_real _),
        mul_mem (pow_mem (var_mem_adjoin T _) _) (var_mem_adjoin T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show intPolyEval (fun r => i (t r)) = i.comp (intPolyEval t) from RingHom.ext fun f => (map_aeval8 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 hRSpec hRBound
  generalize hDataZ : scaledRootBound (scaledRootBound Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at hRBound
  have S : HasLocalProductExpansion Λ I.c₀ p Ψ t N e M ((N * M) ^ scaledRootBound Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (hRBound _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (intPolyEval T) (((N * M) ^ scaledRootBound Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (hRBound _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, hQAux, hQBound⟩ := exists_poly_with_bounded_lead_coeff hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos hPBound M0) _).ne')
      (sub_ne_zero.2 h)) (boundedAlgebraic_mono this.1 (by omega)) ((indexWeight_le_orbit_card hT this.2).trans (by omega))
    exact ⟨N', hQAux, hQBound, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 neg_one_zpow_mul_self3 using key
  obtain ⟨NF, hNormalForm, f1, f2⟩ := fr l Y Λ hPl p hp _ p0
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos hPBound M0) hNormalForm) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 (mul_le_of_factor_bounds2 (mul_le_of_factor_bounds2 Nat.lt_two_pow_self.le (le_two_pow_of_le_of_exponent_le f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) B)))
      (mul_le_of_factor_bounds2 (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e hGroupCardLe)) (factorial_le_two_pow_sq3 (hScaledCardMulLe le_rfl))))
      (le_two_pow_of_le_of_exponent_le (prod_le_two_pow_card_mul n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v hV2 => ⟨0, fun valuationIndex O h _ nd hO => ?_⟩⟩
  obtain ⟨coeff2, hCoeffSpec, π, j', hJProp, hEmbeddingAux, hScaleLe, hAddBound, hLiftSpec⟩ := hQ valuationIndex h
  rw [← hO] at coeff2 hCoeffSpec hScaleLe hAddBound hLiftSpec
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy hEvalZeroTransfer
  replace hEvalZeroTransfer : ∀ f, productCoeff f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    hEvalZeroTransfer f a ((map_aeval8 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := flattenMatrix hO nd
  have hRightDivisor := isUnit_of_dvd2 (dvd_mul_right _ _) u
  have ub := isUnit_of_dvd2 (dvd_mul_right _ _) hRightDivisor
  have hLeftDivisor := isUnit_of_dvd2 (dvd_mul_left _ _) hRightDivisor
  have hFurtherDivisor := isUnit_of_dvd2 (dvd_mul_right _ _) ub
  have hOneLeZ2 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have hValPowTransfer : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow] at h; exact h
  have hRelationsVanish : ∀ f : MvPolynomial psiWithZero ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    g2 F G.j _ fun f hf => (aeval_rename _ _ _).symm.trans (hEvalZeroTransfer (rename (fun ψ : psiWithZero => s ψ) f)
      (PureShimuraBounds2.EffectiveResidueSeparation.rename_bound _ (permutation_expansion_mono (g1 f hf).1 (by omega))) ((aeval_rename _ _ _).trans (r1 f (g1 f hf).2)))
  clear g1 g2
  have hXiAtB : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using hEvalZeroTransfer _ (permutation_expansion_mono (coeffBound_sub (permutation_expansion_mono (poly_bound_X (s (b o))) (Nat.le_add_left 1 M)) (boundedPoly_mul
        (natConst_polyBounded (n := M) Nat.lt_two_pow_self.le) (poly_bound_X (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have hXiAtT : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using hEvalZeroTransfer _ ((((HasPermutationExpansion.X (s (t r))).mono (by omega) le_rfl).sub2 ((((HasPermutationExpansion.X I.z).pow (a (t r))).mul
        (HasPermutationExpansion.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using twice_last_radius_le_twice_total (a := 1) (b := P) (by omega))) (by simp [hWAux])
  have hVMem : ∀ z, V z ∈ integralHull fun o => i (b o) / M := fun z => map_mem_integralHull_of_gens (.id L)
    (fun c => var_mem_integral_hull (fun o => i (b o) / M) (some c)) (mem_integral_hull_iff_integral.2 ⟨q', hq'.1, (hV z).2⟩)
  have hXiZNeZero : ξ I.z ≠ 0 := fun h => hOneLeZ2 ((hy _).symm.trans (by rw [h, val_zero2]))
  obtain ⟨φ, g, hPhiSpec, g1, g2, hPhiComp, hGComp⟩ := S.point2 tr h0 (fun o => ⟨(hb o).1, hu o⟩) hVMem G ok hXiZNeZero hRelationsVanish hXiAtB hXiAtT
  obtain ⟨q'', V', hq'', hV'⟩ := exists_bounded_poly_lift Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.hMax2 theta_values_galois_transform pairModel_property pu key_lemma_holds loc hV2 lp hOneLeZ2 coeff2 (fun ψ h => ⟨(hCoeffSpec ψ h).1.le, hValPowTransfer (hCoeffSpec ψ h).2⟩) ((Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).1 hScaleLe)
    (fun z h c => (Siegel2.ValuationGaloisDescent.comap_valuation_le_iff14 O _ _ _).1 (hAddBound ⟨z, h⟩ ((Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).2 c))) (hValPowTransfer hLiftSpec)
    (Nat.not_dvd_of_pos_of_lt hJProp (by omega)) f2 ?_ (isUnit_of_dvd2 (dvd_mul_right _ _) hLeftDivisor) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g hPhiSpec g1 g2 hPhiComp hGComp
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, hFurtherDivisor, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, isUnit_of_dvd2 (dvd_mul_right _ _) hFurtherDivisor, isUnit_of_dvd2 (dvd_mul_left _ _) hLeftDivisor, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := neg_one_zpow_mul_self3 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ isUnit_of_dvd2 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact map_mem_integralHull_of_gens (.id F) (fun c => var_mem_integral_hull ξ _) (mem_integral_hull_iff_integral.2 ⟨q'', hq''.1, (hV' z).2⟩)
end PureShimura2.H.LocalExpansionGalois.BoundedDatumAssembly
