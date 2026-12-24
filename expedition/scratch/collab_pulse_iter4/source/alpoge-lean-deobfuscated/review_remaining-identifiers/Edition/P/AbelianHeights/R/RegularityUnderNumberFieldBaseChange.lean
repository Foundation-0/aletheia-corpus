/- Reading edition
Descend everywhere regularity from the extension over ℚ̄ to compositum models
above a sufficiently large finite extension of the number field. Use generic
coordinates and domination of valuation rings to pull membership back.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.C.CompositumAlgebraicIndependence
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual

open NumberField IsDedekindDomain Neron2 IntermediateField

namespace RegularBaseChange

section AuxiliaryLemmas16

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  {b : L →+* L'} {g : ℕ} {x : Fin g → K}

theorem algebra_map_mem_adjoin_of_mem_adjoin (hK : IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) {c : K}
    (hc : c ∈ adjoin L (Set.range x)) : algebraMap K K' c ∈ adjoin L' (Set.range (algebraMap K K' ∘ x)) := by
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap L' K').comp b).toAlgebra
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let liftHom : K →ₐ[L] K' := { algebraMap K K' with commutes' := fun l => RingHom.congr_fun hK.1 l }
  have h1 : liftHom c ∈ (adjoin L (Set.range x)).map liftHom := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (liftHom '' Set.range x) ≤ (adjoin L' (Set.range (algebraMap K K' ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
  exact h2 h1

theorem finite_dimensional_adjoin_base_change2 (hK : IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin L' (Set.range (algebraMap K K' ∘ x))) K' := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin L' (Set.range (algebraMap K K' ∘ x))
  let e := Module.finBasis K₀ K
  let f : K₀ →+* M := ((algebraMap K K').comp (algebraMap K₀ K)).codRestrict M fun c => algebra_map_mem_adjoin_of_mem_adjoin hK c.2
  have hint : ∀ i, IsIntegral M (algebraMap K K' (e i)) := fun i =>
    IsIntegral.map_of_comp_eq f (algebraMap K K') (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (e i))
  let N := adjoin M (Set.range (algebraMap K K' ∘ e))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap L' K' q, M.algebraMap_mem q⟩
    · rw [← e.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (e.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem generic_coords_baseChange (hK : IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (hx : IsFiniteTranscendenceBasis2 L x) :
    IsFiniteTranscendenceBasis2 L' (algebraMap K K' ∘ x) := by
  letI : Algebra L L' := b.toAlgebra
  exact ⟨chartBaseChangeStable.compositum_preserves_alg_indep L K L' K' x hK hx.1, finite_dimensional_adjoin_base_change2 hK hx.2⟩

end AuxiliaryLemmas16

theorem qbar_isAlgebraic_over {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L AlgebraicNumbers3) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L AlgebraicNumbers3 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ AlgebraicNumbers3) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

theorem mem_of_map_mem_dominating {K' F : Type} [Field K'] [Field F] (ψ : K' →+* F) (O : ValuationSubring K')
    (B : ValuationSubring F) (hB : O.toLocalSubring.map ψ ≤ B.toLocalSubring) {y : K'} (hy : ψ y ∈ B) : y ∈ O := by
  by_contra hNotMem64
  have hy0 : y ≠ 0 := fun h => hNotMem64 (h ▸ O.zero_mem)
  have hinv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left hNotMem64
  obtain ⟨hle, hloc⟩ := hB
  have hInvMem : ψ y⁻¹ ∈ (O.toLocalSubring.map ψ).toSubring := by
    rw [LocalSubring.map_toSubring]
    exact ⟨y⁻¹, hinv, rfl⟩
  let z : (O.toLocalSubring.map ψ).toSubring := ⟨ψ y⁻¹, hInvMem⟩
  have hunit : IsUnit (Subring.inclusion hle z) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ψ y, hy⟩, Subtype.ext ?_⟩
    change ψ y⁻¹ * ψ y = 1
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
  haveI := hloc
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (isUnit_of_map_unit (Subring.inclusion hle) z hunit)
  obtain ⟨o, ho, hoEq2⟩ := Subring.mem_map.1 (show (w : F) ∈ O.toLocalSubring.toSubring.map ψ from w.2)
  have h1 : ψ (y⁻¹ * o) = ψ 1 := by
    rw [map_mul, hoEq2, map_one]
    exact congrArg Subtype.val hw
  have h2 := ψ.injective h1
  rw [inv_mul_eq_one₀ hy0] at h2
  exact hNotMem64 (h2 ▸ ho)

end RegularBaseChange

open RegularBaseChange in
public theorem baseChange_regular_spec : baseChangeRegularStep := by
  intro _ hStep hAL hSL hFiber L K F _ _ _ _ _ _ a ψ hClosed g m hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, hComp⟩ := hFiber L K F a ψ hClosed
  obtain ⟨L₁, hL₁, hcSubset, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : IsFiniteTranscendenceBasis2 L (fun j => (m.coord j : K)) := ((hAL L K g).1 m).1
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hK' => ?_⟩
  obtain ⟨a', ha'⟩ := (hSL L₁ (algebraMap L₁ AlgebraicNumbers3)).2.2.2 L' b
  have hab : a'.comp (b.comp a₁) = a := by rw [← RingHom.comp_assoc, ha']; rfl
  obtain ⟨ψ', hPsiSpec, hPsiAux, hrange⟩ := (hComp L' (b.comp a₁) a' hab).2 K' hK'
  have hcMem : c ∈ L₁ := hcSubset (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hc' : a' (b ⟨c, hcMem⟩) = c := RingHom.congr_fun ha' ⟨c, hcMem⟩
  have hPsiEq : ψ' (algebraMap L' K' (b ⟨c, hcMem⟩)) = algebraMap AlgebraicNumbers3 F c := by
    rw [← RingHom.comp_apply, hPsiSpec.1, RingHom.comp_apply, hc']
  have hPsiAlgebraMap : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, hPsiAux]
  have hFieldRange : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S hSMem z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicNumbers3 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, hSMem, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨b ⟨q, hq⟩, RingHom.congr_fun ha' ⟨q, hq⟩⟩, rfl⟩
  refine ⟨b ⟨c, hcMem⟩, fun O' hOSub _ => ?_, (map_ne_zero b).2 fun h => hc0 (congrArg Subtype.val h)⟩
  let valSubring : ValuationSubring K' := { O'.toSubring with mem_or_inv_mem' := hOSub.1 }
  obtain ⟨B, hB⟩ := (valSubring.toLocalSubring.map ψ').exists_le_valuationSubring
  obtain ⟨S, hSMem, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (hFieldRange S hSMem z hz)
    exact ⟨y, mem_of_map_mem_dominating ψ' valSubring B hB (hSB _ hz), rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S hSMem
  choose A' hA' hAMap using fun j => hpre _ (hmem j).1
  choose f' hf' hDerivEq2 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨n, A', f', fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hStep L' K' AlgebraicNumbers3 F a' ψ' g (n + 1)
    (Fin.cons (algebraMap L' K' (b ⟨c, hcMem⟩) * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') hPsiSpec.1).2 (qbar_isAlgebraic_over a')
    ⟨_, generic_coords_baseChange hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [tripleForm, neg_smul, neg_neg] at hsum
    rw [ImportedTopFormModel.formIn2, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, hPsiEq, hPsiAlgebraMap, hAMap]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => hPsiAlgebraMap _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (hDerivEq2 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [tripleForm, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end ArithmeticCore.AbelianHeights2.Dual
