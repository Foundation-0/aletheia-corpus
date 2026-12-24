/- Reading edition
Proves that a factorial a! with a ≤ b is at most 2^(b·b). This is used to control the
sizes of moduli in an assembly step.
-/

import P.PureShimura.L.LocalExpansionGaloisControl
import P.Siegel.V.ValuationGaloisDescent
import P.Siegel.P.PolynomialBoundedFunctionsAndValuations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LocalExpansionGalois
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H.HeightBoundedAlgebraics PureShimura2.H.SpecializationSeparation PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness
open Siegel2.F (embed2)

theorem factorial_le_two_pow_sq3 {a b : ℕ} (h : a ≤ b) : a.factorial ≤ 2 ^ (b * b) := (Nat.factorial_le h).trans
  ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

open Classical in
theorem jacobson_etale_lifts_localize : ValuationSeparationAssembly := by
  intro model hm free _ hPairModel pu hPuCondition D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp hActiveSlot hThetaTranslateBounds e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = psiWithZero
  intro hb
  have h0 : Ψ ⊆ psiWithZero := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ integralHull t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := exists_poly_eval_eq_zero (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, hKerGenerated⟩ := IsNoetherian.noetherian (RingHom.ker (intPolyEval (Subtype.val : psiWithZero → K)))
  choose sz hSz2 using exists_productCoeff_bound (τ := psiWithZero)
  obtain ⟨freeBound, fr⟩ := free D C ζ hz m₀
  have x1 := (Height3.encodedChartWitness.const e).mul Height3.encodedChartWitness.id2
  have hEMulSq := x1.mul Height3.encodedChartWitness.id2
  have hQuadraticSum := (hEMulSq.add Height3.encodedChartWitness.id2).add (Height3.encodedChartWitness.const (c1 + N * M + 1))
  have hOneLeZ2 := ((polyGrowth_combinedBound (polyGrowth_combinedBound hQuadraticSum)).add (Height3.encodedChartWitness.const 1)).add (pow_const3 2 ((pow_const3 (Fintype.card (Fin (C.r 3)))
    ((Height3.encodedChartWitness.const (n ^ n)).mul hQuadraticSum)).mul hQuadraticSum))
  have hMZeroMul := (Height3.encodedChartWitness.const m₀).mul Height3.encodedChartWitness.id2
  obtain ⟨degreeBound, h4⟩ := (((Height3.encodedChartWitness.const (N * M)).add (pow_const3 freeBound Height3.encodedChartWitness.id2)).add (x1.add (hEMulSq.mul hEMulSq))).add
    ((hMZeroMul.mul hMZeroMul).mul (((hOneLeZ2.mul hOneLeZ2).mul (hOneLeZ2.mul hOneLeZ2)).add ((hOneLeZ2.add (Height3.encodedChartWitness.const 1)).mul hOneLeZ2)))
  refine ⟨degreeBound + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y U N₀ P v 𝒬 w tow hI ht' loc hLocalCondition z0 ad pr r1 r2 hAuxCondition hQ =>
    ⟨fun p h => ?_, fun l Y Λ lp Pl hLambdaCondition => ?_⟩⟩
  · obtain ⟨a, b, c, -, π, i, i0, -, d, -, f⟩ := hQ p h
    exact ⟨a, b, c, f ▸ pow_lt_one₀ zero_le' d i0.ne'⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, 0, one_pos, Nat.one_le_two_pow, fun p h => (ha fun ψ b => ((hQ p h).2.2.2.1 ψ b).1).elim⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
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
    (small_mono31 hq' (by omega)) (small_mono31 hq (by omega)) (mul_pos hThetaTranslateBounds M0) (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (by omega)) (fun r => by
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
    obtain ⟨Q, μ, N', a1, a2, a3, hQAux, hQBound⟩ := exists_poly_with_bounded_lead_coeff hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos hThetaTranslateBounds M0) _).ne')
      (sub_ne_zero.2 h)) (boundedAlgebraic_mono this.1 (by omega)) ((indexWeight_le_orbit_card hT this.2).trans (by omega))
    exact ⟨N', hQAux, hQBound, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 neg_one_zpow_mul_self3 using key
  obtain ⟨NF, hNFCondition, f1, f2⟩ := fr l Y Λ hLambdaCondition
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z, 0,
    mul_pos (mul_pos (mul_pos (mul_pos hThetaTranslateBounds M0) hNFCondition) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 (mul_le_of_factor_bounds2 (mul_le_of_factor_bounds2 Nat.lt_two_pow_self.le (le_two_pow_of_le_of_exponent_le f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) freeBound)))
      (mul_le_of_factor_bounds2 (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e hGroupCardLe)) (factorial_le_two_pow_sq3 (hScaledCardMulLe le_rfl))))
      (le_two_pow_of_le_of_exponent_le (prod_le_two_pow_card_mul n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun p' h nd O hO => ?_⟩
  obtain ⟨pp, hWidthBound, hPointBound, weightData, π, j', hIndexCondition, hIndexBound, hScaleLe, hAddBound, liftedWeight⟩ := hQ p' h
  rw [← hO] at hWidthBound hPointBound weightData hScaleLe hAddBound liftedWeight
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy hEvalZeroTransfer
  replace hEvalZeroTransfer : ∀ f, productCoeff f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    hEvalZeroTransfer f a ((map_aeval8 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.valuation_natCast_eq_one6 O (map_natCast (algebraMap k ℂ) p' ▸ (Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).1 hWidthBound) pp nd
  have hRightDivisor := isUnit_of_dvd2 (dvd_mul_right _ _) u
  have ub := isUnit_of_dvd2 (dvd_mul_right _ _) hRightDivisor
  have hLeftDivisor := isUnit_of_dvd2 (dvd_mul_left _ _) hRightDivisor
  have hFurtherDivisor := isUnit_of_dvd2 (dvd_mul_right _ _) ub
  have hOneLeZ2 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have hValPowTransfer : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow] at h; exact h
  have hRelationsVanish : ∀ f : MvPolynomial psiWithZero ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (intPolyEval fun ψ : psiWithZero => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (hEvalZeroTransfer (rename (fun ψ : psiWithZero => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : psiWithZero => s ψ) t f ▸ permutation_expansion_mono (hSz2 f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (hKerGenerated.le (Ideal.subset_span hf))))))
      (hKerGenerated.ge hf))
  have hXiAtB : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using hEvalZeroTransfer _ (permutation_expansion_mono (coeffBound_sub (permutation_expansion_mono (poly_bound_X (s (b o))) (Nat.le_add_left 1 M)) (boundedPoly_mul
        (natConst_polyBounded (n := M) Nat.lt_two_pow_self.le) (poly_bound_X (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have hXiAtT : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using hEvalZeroTransfer _ ((((HasPermutationExpansion.X (s (t r))).mono (by omega) le_rfl).sub2 ((((HasPermutationExpansion.X I.z).pow (a (t r))).mul
        (HasPermutationExpansion.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using twice_last_radius_le_twice_total (a := 1) (b := P) (by omega))) (by simp [hAuxCondition])
  have hVMem : ∀ z, V z ∈ integralHull fun o => i (b o) / M := fun z => map_mem_integralHull_of_gens (.id L)
    (fun c => var_mem_integral_hull (fun o => i (b o) / M) (some c)) (mem_integral_hull_iff_integral.2 ⟨q', hq'.1, (hV z).2⟩)
  have hXiZNeZero : ξ I.z ≠ 0 := fun h => hOneLeZ2 ((hy _).symm.trans (by rw [h, val_zero2]))
  obtain ⟨φ, g, hPhiSpec, g1, g2, hPhiComp, hGComp⟩ := S.point2 tr h0 (fun o => ⟨(hb o).1, hu o⟩) hVMem G ok hXiZNeZero hRelationsVanish hXiAtB hXiAtT
  obtain ⟨q'', V', hq'', hV'⟩ := exists_bounded_poly_lift Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.mul_supported model hPairModel pu hPuCondition hActiveSlot loc ad pr lp hOneLeZ2 hPointBound (fun ψ h => ⟨(weightData ψ h).1.le, hValPowTransfer (weightData ψ h).2⟩) ((Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).1 hScaleLe)
    (fun z h c => (Siegel2.ValuationGaloisDescent.comap_valuation_le_iff14 O _ _ _).1 (hAddBound ⟨z, h⟩ ((Siegel2.ValuationGaloisDescent.valuation_comap_lt_one_iff O _ _).2 c))) (hValPowTransfer liftedWeight)
    (Nat.not_dvd_of_pos_of_lt hIndexCondition (by omega)) (fun O => f2 p hp _ O p0) ?_ (isUnit_of_dvd2 (dvd_mul_right _ _) hLeftDivisor) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g hPhiSpec g1 g2 hPhiComp hGComp
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, hFurtherDivisor, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, isUnit_of_dvd2 (dvd_mul_right _ _) hFurtherDivisor, isUnit_of_dvd2 (dvd_mul_left _ _) hLeftDivisor, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := neg_one_zpow_mul_self3 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ isUnit_of_dvd2 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact map_mem_integralHull_of_gens (.id F) (fun c => var_mem_integral_hull ξ _) (mem_integral_hull_iff_integral.2 ⟨q'', hq''.1, (hV' z).2⟩)

end PureShimura2.H.LocalExpansionGalois
