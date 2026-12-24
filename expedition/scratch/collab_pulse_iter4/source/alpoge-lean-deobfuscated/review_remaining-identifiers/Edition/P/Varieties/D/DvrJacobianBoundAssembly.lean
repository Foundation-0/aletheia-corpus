/- Reading edition
Derives the Jacobian bound over discrete valuation rings from the imported foundations and
a valuation criterion for derivative determinants.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.D.DerivationVectorIntegrality
import P.Varieties.D.DerivationsAndJacobianDeterminants
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.M.ModelIdealReductionAtUniformizer

set_option autoImplicit false
namespace ProjectiveVarieties2.B
open MvPolynomial hiding funext
open AuxInequalities DerivationHeights.Frame2.J
theorem dvr_jacobian_bound_of_criterion : ImportedFoundations → chartIntegralityStatement → DvrJacobianBound := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m scaleChain thetaPowerProducts V y D ⟨hV, un, v3, hRatioPowBound⟩ homogeneousCoefficients_comp_equiv
  obtain ⟨c, -, hc⟩ := o.orderInput
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m scaleChain q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m scaleChain q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.additionLawsExistIff N n O _).2 scaleChain).2.2 inferInstance
  have hMapComapEq : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, hSatProp, hSatRest⟩ := ProjectiveVarieties2.W.ModelReduction.isPrime_saturated_of_isModel o.sat m
  obtain ⟨ψ, hψ, hAevalEq⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have hEvalGZero2 : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (hAevalEq _).symm.trans ((thetaPowerProducts.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [hAevalEq] at v3 hRatioPowBound
  generalize I.comap (map O.subtype) = J at scaleChain v3 hRatioPowBound st hMapComapEq
  subst st
  have can : DeterminantChartData n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := scaleChain.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => hSatRest l ((thetaPowerProducts.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hXNeZero : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, hZEq, hZSmul⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have hZDiag : ∀ l, z l l = 1 := fun l => (hZEq l l).trans (div_self (x0 l))
  have hEvalHomog : ∀ l (f : Poly2 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← hZSmul, JacobianTools.eval2_smul_of_isHomogeneous2 ψ h, inv_pow, div_eq_inv_mul]
  have hEvalZGZero : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [hEvalHomog l _ _ (hd j), hEvalGZero2, zero_div]
  have hEvalSatZero : ∀ l, ∀ f ∈ hom_isSaturated (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((hZDiag l).symm.trans (congrFun h l)), hEvalZGZero l⟩)).2
  have hEvalPiDvd : ∀ l, ∀ f ∈ hom_isSaturated (hom_isSaturated (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, hEvalSatZero l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, hZDiag, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize hom_isSaturated (hom_isSaturated (gen G) ⊔ Ideal.span {C π}) = P at v3 hRatioPowBound hEvalPiDvd
  have hEvalMemV : ∀ l (f : Poly2 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [hEvalHomog l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : Poly2 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (hEvalMemV l f k h).1).eq_of_not_lt (mt (hEvalMemV l f k h).2.1 a)
  have hZMemV : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (hEvalMemV l (X j) 1 (isHomogeneous_X _ j)).1
  have hPsiMemV : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (hEvalMemV (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have hChartExists : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (jacobianMinor G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := AuxInequalities.hundred_le_lam U x0
    simp only [← hZEq] at hl
    obtain ⟨φ, w, -, b, e⟩ := exists_restriction_to_valuationSubring ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.patchData N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (hZDiag l))) fun j => Subtype.ext ((e _).trans (hEvalZGZero l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have hChartOfMinor : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), jacobianMinor G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (map_log_jacobian_det D u) ≤ V.valuation (map_log_jacobian_det D fun k => z l (S k)) := fun l S ι κ a r u hu => AuxInequalities.bound D fun i => by
    have k := derivative_vector_mem_of_unit_jacobian D ψ hPsiMemV (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (hZMemV l) (fun i => G (ι i)) κ (fun i => hEvalZGZero l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => AuxInequalities.derivVector2 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, hZDiag, show AuxInequalities.derivVector2 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, hScaledNOneLe, hTagCapacity, hIndexCardLe, e⟩ := hRatioPowBound _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← hEvalHomog l f s hScaledNOneLe, ← hEvalHomog l g s hTagCapacity]
    exact derivVector_div_mem D (a := ⟨_, (hEvalMemV l f s hScaledNOneLe).1⟩) (b := ⟨_, (hEvalMemV l g s hTagCapacity).1⟩) (valuation_eq_one_iff7.1 (v1 l g s hTagCapacity hIndexCardLe)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, kappaBase, -, u₀, r₀⟩ := hChartExists V hPsiMemV
  have c₀ := hChartOfMinor l₀ S₀ ι₀ kappaBase (fun h => ((hEvalMemV l₀ _ _ (hm ι₀ kappaBase)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := exists_integral_nonzero_jacobian2 D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) homogeneousCoefficients_comp_equiv.dual
  have hNonzero := nz u0 (c₀ u hu)
  refine ⟨_, hNonzero, c₀, fun M g taggedIndex_const_one_transfer le U hU => ?_⟩
  have hPsiMemU : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, hZMemU, hMinorProp, r⟩ := hChartExists U hPsiMemU
  refine ⟨fun k => z l (S k), fun k => hZMemU _, ?_⟩
  rw [one_mul]
  have hFrames : UniformBounds2.TranscendenceBasisWithDualDerivations (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ GenericPointBounds.emptySumUnitProdFinEquiv n) := by
    have := GenericPointBounds.homogeneousCoefficients_comp_equiv (GenericPointBounds.emptySumUnitProdFinEquiv n) homogeneousCoefficients_comp_equiv
    rwa [show y ∘ GenericPointBounds.emptySumUnitProdFinEquiv n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (jacobianMinor G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (map_log_jacobian_det D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← hZSmul] at e
    simp only [hZEq] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨hXNeZero, hEvalGZero2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (thetaPowerProducts.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) hFrames
      (GenericPointBounds.taggedIndex_const_one_transfer (GenericPointBounds.emptySumUnitProdFinEquiv n) taggedIndex_const_one_transfer) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (algebraMap_mem_of_inv_uniformizer_mem ir hU i) hZMemU hMinorProp
  have hEvalMemU : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => hPsiMemU _) hZMemU
  obtain ⟨δ0, -, hDeltaBound⟩ := valuation_eq_one_iff7.1 hMinorProp
  have le' := hChartOfMinor l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := hEvalPiDvd l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (jacobianMinor G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (hEvalMemU t) hDeltaBound)) r _ fun k => hZMemV l₀ (S₀ k)
  have hNonzeroLe := nz hNonzero le'
  have hPowBound := (valuation_le_pow_iff_div_mem hNonzeroLe M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨hGenMap, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have hSatGenEq : hom_isSaturated (gen (quarterMin O.subtype G)) = I := by
    rw [hGenMap]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans hMapComapEq.le)).trans hSatProp.le) (hMapComapEq.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := JacobianTools.rescaleUnit (top_le_iff.1 (thetaPowerProducts.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have hSmoothAdjoin : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.directionsData N _ d' K R _ (quarterMin O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨hXNeZero, fun f k h => (SetLike.ext_iff.1 hSatGenEq f).trans (thetaPowerProducts.1 f k h)⟩ (x0 l)
  have hLocalSmooth := o.baseData4 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have hZMemAdjoin : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (hZEq l j).symm⟩
  have hEvalMemAdjoin : eval₂ ψ (z l) (jacobianMinor G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) hZMemAdjoin
  obtain ⟨s, hs⟩ := norm2 _ hEvalMemAdjoin δ0 fun W a b => (valuation_le_pow_iff_div_mem hNonzeroLe M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (hZMemAdjoin j)) (valuation_eq_one_iff7.2 ⟨δ0, a _ hEvalMemAdjoin, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (hZEq l j)⟩) hs
  obtain ⟨t, ht⟩ := AuxInequalities.mem_of_pow_mul_mem (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (hEvalMemV l _ _ (hm ι κ)).1 s) hPowBound) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := hProductBound3 ψ (hZDiag l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := hEvalPiDvd l f ((hEvalMemV l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [valuation_le_pow_iff_div_mem hNonzeroLe M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem hDeltaBound s) (hEvalMemU t)
end ProjectiveVarieties2.B
