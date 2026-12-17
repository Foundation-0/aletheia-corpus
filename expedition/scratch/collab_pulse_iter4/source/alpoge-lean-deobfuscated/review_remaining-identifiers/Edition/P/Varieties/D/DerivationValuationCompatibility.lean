/- Reading edition
Combines integral reduction of prime ideals and residue-field lifting of zeros to show
that suitable derivations at a generic point are compatible with the chosen valuation
ring.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.D.DerivationVectorIntegrality
import P.Varieties.D.DerivationsAndJacobianDeterminants
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.I.ImportedModelStructuralLemmas
import P.Varieties.C.CompleteIntersectionAfterClearing
import P.Varieties.H.HomogeneousIdealChartsAndCones

set_option autoImplicit false
namespace ProjectiveVarieties2.D
open MvPolynomial hiding funext
open IsLocalRing ProjectiveVarieties2.B ProjectiveVarieties2.B.AuxInequalities DerivationHeights.Frame2.J
theorem derivations_compatible_with_valuation : GeometricHypotheses → primeReductionContent → SmoothOrbitRelationClosed → derivationsPreserveValuation := by
  intro o hPrimeReduction pr N n d a b K _ _ O I m hScaleChain R _ _ x V y D hThetaProd ⟨hV, v3, hRatioLe⟩ homogeneousCoefficients_comp_equiv
  obtain ⟨-, -, hKey, e₀, cn⟩ := hPrimeReduction N n d a b K O I m hScaleChain
  have nN : n + 1 ≤ N := ((o.additionLawsExistIff N n O _).2 hScaleChain).2.2 inferInstance
  have hMapComapEq : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have hSaturated : hom_isSaturated I = I := le_antisymm (W.primeEmbedding2.isPrime_and_saturated m).2 (TangentIdeal.le_saturation2 I)
  obtain ⟨ψ, hψ, hEvalTwo⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have hHomogComp : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (HomogeneousIdealCharts.map_homogeneousComponent2 O.subtype k f ▸ ((o.additionLawsExistIff N n K I).1 d a b m).2.1 _ h k)
  have hHomogEvalZero : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (hEvalTwo x f).symm.trans ((hThetaProd.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => hKey l (TangentIdeal.le_saturation2 _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((hThetaProd.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have hMemO : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.ChartIdealSaturation.canonical_of_frames hScaleChain.smooth
  simp only [hEvalTwo] at v3 hRatioLe
  generalize I.comap (map O.subtype) = J at v3 hRatioLe hMapComapEq hHomogComp hHomogEvalZero can cn
  have hResidue : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, On2 J (φ.comp (residue O)) w → ∀ f ∈ specialSaturation J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((TangentIdeal.on_saturation_iff _ φ w).2 ((TangentIdeal.on_map_iff _ J φ w).2 h)).2 _ q)
  generalize specialSaturation J = P at v3 hRatioLe cn hResidue
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hXNeZero : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, hZEq, hZSmul⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have hZDiag : ∀ l, z l l = 1 := fun l => (hZEq l l).trans (div_self (x0 l))
  have hEvalDehom : ∀ l (f : Poly2 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← hZSmul, HomogeneousIdealCharts.eval2_smul_of_isHomogeneous2 ψ _ _ h, inv_pow, div_eq_inv_mul]
  have hChartEvalZero : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [hEvalDehom l _ _ h, hHomogEvalZero f q k h, zero_div]
  have hEvalMemV : ∀ l (f : Poly2 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [hEvalDehom l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : Poly2 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (hEvalMemV l f k h).1).eq_of_not_lt (mt (hEvalMemV l f k h).2.1 a)
  have hZMemV : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (hEvalMemV l (X j) 1 (isHomogeneous_X _ j)).1
  have hPsiMemV : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (hEvalMemV (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hNormalize : ∀ l (w : R), ∃ (c : K) (f g : Poly2 N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, hfSpec11, hgSpec15, hDegLe56, hSpec, e⟩ := hRatioLe w
    exact ⟨c, f, g, v1 l f s hfSpec11 hDegLe56, v1 l g s hgSpec15 hSpec, by
      rw [hEvalDehom l f s hfSpec11, hEvalDehom l g s hgSpec15, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have chart2 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → Poly2 N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (jacobianMinor F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (jacobianMinor F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := AuxInequalities.hundred_le_lam U x0
    simp only [← hZEq] at hl
    obtain ⟨φ, w, -, b, e⟩ := exists_restriction_to_valuationSubring ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (hZDiag l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : Poly2 N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := HomogeneousIdealCharts.all hHomogComp (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (valuation_eq_one_iff7.1 (un f s r t)).1 (hChartEvalZero l₀ f q s r)
    obtain ⟨l, hxlNe⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := HomogeneousIdealCharts.chart2 o.patchData o.gen _ hHomogComp can x' l hxlNe on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have hzEq : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, hZEq, hZEq, hZEq, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (hResidue k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [hzEq]
      exact mul_mem (valuation_eq_one_iff7.1 u1).2.2 (hl j)
    · rw [hzEq, HomogeneousIdealCharts.eval2_smul_of_isHomogeneous2 ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have hChart : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → Poly2 N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (jacobianMinor F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (map_log_jacobian_det D u) ≤ V.valuation (map_log_jacobian_det D fun k => z l (S k)) := fun l S F κ hFZero a r u hu => AuxInequalities.bound D fun i => by
    have k := derivative_vector_mem_of_unit_jacobian D ψ hPsiMemV (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (hZMemV l) F κ hFZero a
      (M := Submodule.span V (Set.range fun k => AuxInequalities.derivVector2 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, hZDiag, show AuxInequalities.derivVector2 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, hfSpec11, hgSpec15, e⟩ := hNormalize l (u i)
    have hcMem : c ∈ O := hMemO c (HomogeneousIdealCharts.mem_of_mul_unit_mem (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, hfSpec11, hgSpec15, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, hcMem⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, hcMem⟩]
    exact derivVector_div_mem D (a := ⟨_, mul_mem (hPsiMemV _) (valuation_eq_one_iff7.1 hfSpec11).2.1⟩) (b := ⟨_, (valuation_eq_one_iff7.1 hgSpec15).2.1⟩) (valuation_eq_one_iff7.1 hgSpec15).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, hFZeroSpec, f₀, -, -, u₀, r₀⟩ := chart2 V hPsiMemV
  have c₀ := hChart l₀ S₀ F₀ hFZeroSpec (fun j => hChartEvalZero _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := HomogeneousIdealCharts.exists_integral_nonzero_jacobian2 (V := V) D (fun w => by
    obtain ⟨c, f, g, hfSpec11, hgSpec15, e⟩ := hNormalize l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, hfSpec11, hgSpec15, div_one]) homogeneousCoefficients_comp_equiv.dual
  have hNonzero := nz u0 (c₀ u hu)
  refine ⟨_, hNonzero, c₀, fun M g taggedIndex_const_one_transfer le U hU => ?_⟩
  have hPsiMemU : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, hHalf, hU2, hMemRange, r⟩ := chart2 U hPsiMemU
  refine ⟨fun k => z l (S k), fun k => hHalf _, ?_⟩
  rw [one_mul]
  have hFrames : UniformBounds2.TranscendenceBasisWithDualDerivations (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ GenericPointBounds.emptySumUnitProdFinEquiv n) := by
    have := GenericPointBounds.homogeneousCoefficients_comp_equiv (GenericPointBounds.emptySumUnitProdFinEquiv n) homogeneousCoefficients_comp_equiv
    rwa [show y ∘ GenericPointBounds.emptySumUnitProdFinEquiv n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (jacobianMinor F id κ)) = 1 →
      W.valuation g ≤ W.valuation (map_log_jacobian_det D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← hZSmul] at e
    simp only [hZEq] at b ⊢
    exact (o.baseExport N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨hXNeZero, fun j => hHomogEvalZero _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (hThetaProd.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) hFrames
      (GenericPointBounds.taggedIndex_const_one_transfer (GenericPointBounds.emptySumUnitProdFinEquiv n) taggedIndex_const_one_transfer) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, hDeltaSpec⟩ := valuation_eq_one_iff7.1 hU2
  have le' := hChart l S F κ (fun j => hChartEvalZero _ _ (f1 j).1 _ (f1 j).2) hMemRange r _ fun k => hZMemV l₀ (S₀ k)
  have hNonzeroLe := nz hNonzero le'
  have hPowBound := (valuation_le_pow_iff_div_mem hNonzeroLe M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := HomogeneousIdealCharts.exists_homogeneous_generators_saturation_map O.subtype hHomogComp
  have hQuarter : IsGenericPoint4 (quarterMin O.subtype G) x := ⟨hXNeZero, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg hom_isSaturated hMapComapEq).trans hSaturated)) f).trans (hThetaProd.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := JacobianTools.rescaleUnit (top_le_iff.1 (hThetaProd.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have hSmooth : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.directionsData N _ d₁ K R _ (quarterMin O.subtype G) x l (fun j => (g1 j).2.map _)
    (HomogeneousIdealCharts.isLocalCompleteIntersection_of_isCanonical o.gen o.saturation6 (fun j => (g1 j).2.map _) (HomogeneousIdealCharts.isCanonical_map2 _ can g2) hQuarter) hQuarter (x0 l)
  have hLocalSmooth := o.baseData4 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have hZMemAdjoin : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (hZEq l j).symm⟩
  have hEvalMem : eval₂ ψ (z l) (jacobianMinor F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) hZMemAdjoin
  obtain ⟨s, hs⟩ := norm2 _ hEvalMem δ0 fun W a b => (valuation_le_pow_iff_div_mem hNonzeroLe M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (hZMemAdjoin j)) (valuation_eq_one_iff7.2 ⟨δ0, a _ hEvalMem, b⟩))
  have sV := mul_mem (pow_mem (valuation_eq_one_iff7.1 hMemRange).2.1 s) hPowBound
  rw [valuation_le_pow_iff_div_mem hNonzeroLe M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem hDeltaSpec s) ?_
  rw [← funext (hZEq l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, hfSpec, e⟩ := hProductBound3 (algebraMap K R) (hZDiag l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, hZDiag, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have hMulHomogeneous := (isHomogeneous_X_pow l e₀).mul hfSpec
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV hMulHomogeneous ⊢
  have hVanish : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← hZSmul, aeval_def, HomogeneousIdealCharts.eval2_smul_of_isHomogeneous2 _ _ _ h, ← aeval_def, (hThetaProd.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [hVanish f' q hMulHomogeneous]
    exact zero_mem _
  obtain ⟨c, f₁, hfSpec11, hgSpec15, hDegLe56⟩ := cn f' _ (Nat.le_add_right _ _) hMulHomogeneous q
  have e2 := hVanish _ hDegLe56 (hMulHomogeneous.sub ((hfSpec11.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, hEvalTwo, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (hMemO c (HomogeneousIdealCharts.mem_of_mul_unit_mem (v1 l f₁ _ hfSpec11 hgSpec15) sV))) (eval₂_mem (fun _ _ => hPsiMemU _) hHalf)
end ProjectiveVarieties2.D
