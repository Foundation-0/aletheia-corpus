/- Reading edition
Combines coordinate subspace bases, ideal and stabilizer estimates, weighted counting and
Weierstrass uniformization properties to derive the multiplicity bound on the lattice
index.
-/

import Mathlib
import P.AdditionalResults.W.WeierstrassUniformizationAndIsogenies
import P.AdditionalResults.M.MultiplicityEstimateReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z

noncomputable section

def coordinateRestrictionEquiv (J : Finset (Fin 4)) : coordinateSubspace J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem coordinate_subspace_finrank (J : Finset (Fin 4)) : Module.finrank ℂ (coordinateSubspace J) = J.card := by
  rw [(coordinateRestrictionEquiv J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem exists_adapted_coordinate_basis (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ coordinateSubspace J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ coordinateSubspace J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (coordinateSubspace J) := P.comap (coordinateSubspace J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let bP := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (bP.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← coordinate_subspace_finrank J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : coordinateSubspace J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (coordinateSubspace J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : coordinateSubspace J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (bP ⟨j, hj⟩).2
    exact hmem

end

end CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

namespace CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z

theorem map_proj_le_coordinate_subspace {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinateSubspace J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ coordinateSubspace J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (coordinateSubspace J) V h w).2

theorem proj_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinateSubspace J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ coordinateSubspace J :=
  (Submodule.projectionOnto (coordinateSubspace J) V h w).2

theorem curve_ideal_le_half_period_kernel (hInputB : AlgebraicFunctionArith) {l : ℂ} (Λ : PeriodData l) :
    curveIdeal Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.halfPeriodWeierstrassValues) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact hInputB l Λ _ (half_periods_avoid_lattices Λ) b hb

end CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

theorem assemble_multiplicity_degree_bound : CyclicIsogenyBounds.PeriodMethod.Z.MultiplicityDegreeBoundReduction := by
  intro hInputA hInputB hInputC hInputD hInputE hGen7 hMainStep2 hIter4 hZFiveLe hZPowSix hinj hHeightAddLe hSmallDist l Λ D T hT F hF hHomogenize hEvalZero hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, hcSpec⟩ :=
    hInputA (fun r => vanishingIdeal5 Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.halfPeriodWeierstrassValues))
      (RingHom.ker_isPrime _)
      (fun r _ => derivative_ideal_mono Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (curve_ideal_le_half_period_kernel hInputB Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (hEvalZero κ (hκ.trans_lt hT)))
  have hIdealLe : vanishingIdeal5 Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (derivative_ideal_mono Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have hBaseLe : curveIdeal Λ ≤ p := le_sup_left.trans hIdealLe
  have hFMem : embedXVariables F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have hNonzero : (scaledOrbitSet Λ p).Nonempty :=
    ⟨fun i => Λ.periodVector i / 2, half_periods_avoid_lattices Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine hZPowSix l Λ D (Stab Λ p) (hInputC l Λ p F hF hFMem hNonzero) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := hGen7 l Λ p hp J Γ
  obtain ⟨u, huProp, huBound, hUAux10, hUSpec8⟩ := exists_adapted_coordinate_basis J _ (map_proj_le_coordinate_subspace h Λ.periodGraphPlane)
  have hGammaConst : ∀ γ ∈ Γ, γ ∈ coordinateSubspace J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact proj_mem h la
  refine hZFiveLe hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (specializedTranslationPolynomials Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl huProp hUAux10 huBound
    hGammaConst hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (hInputD l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 hHomogenize) ?_
  intro γ hγ
  rw [hInputE hHeightAddLe l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u hHomogenize hUAux10 hGammaConst hgen γ hγ]
  exact ⟨fun f hf => hMainStep2 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp hUSpec8 hΓ γ hγ f hf,
    fun k => hIter4 hSmallDist hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp hBaseLe hIdealLe he hcSpec
      hNonzero rfl hUAux10 huBound hΓ hgen γ hγ k⟩

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.U

theorem off_lattice_of_uniformization_ne_zero (L : PeriodPair) (c z : ℂ) (h : uniformizationPoint2 L c (shiftedWeierstrassCurve L c) z ≠ 0) :
    z ∉ L.lattice ∧ (shiftedWeierstrassCurve L c).toAffine.Nonsingular (hxPowPos L c z) (weierstrassY2 L z) := by
  by_contra hc
  apply h
  simp only [uniformizationPoint2, dif_neg hc]

end CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.PeriodMethod.MultiplicityAssembly WeierstrassCurve.Affine

theorem injectivity_for_multiplicity (h : WeierstrassPairInjectiveModLattice2) : CyclicIsogenyBounds.PeriodMethod.Z.WeierstrassPairInjectiveModLattice := h

theorem curve_lift_of_weierstrass_surjective (h : WeierstrassPSurjectivity) : CyclicIsogenyBounds.PeriodMethod.Z.WeierstrassPairSurjectivity := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem addition_of_uniformization_properties (h : MatrixInvDetDerivative) : CyclicIsogenyBounds.PeriodMethod.Z.WeierstrassPAdditionFormula := by
  intro L a b ha hb hab hNonzero
  obtain ⟨hPairProp, hZeroIff, -⟩ := h L 0
  have key := hPairProp a b
  have Ha := off_lattice_of_uniformization_ne_zero L 0 a (fun h0 => ha ((hZeroIff a).mp h0))
  have hBNe := off_lattice_of_uniformization_ne_zero L 0 b (fun h0 => hb ((hZeroIff b).mp h0))
  have Hab := off_lattice_of_uniformization_ne_zero L 0 (a + b) (fun h0 => hab ((hZeroIff (a + b)).mp h0))
  have hx : hxPowPos L 0 a ≠ hxPowPos L 0 b := by simpa [hxPowPos] using hNonzero
  simp only [uniformizationPoint2, dif_pos Ha, dif_pos hBNe, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have hSlope := key.1
  rw [slope_of_X_ne hx] at hSlope
  simp only [addX, hxPowPos, weierstrassY2, shiftedWeierstrassCurve] at hSlope
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr hNonzero
  simp only [zero_div, sub_zero, zero_mul, add_zero] at hSlope
  rw [hSlope]
  field_simp
  ring

end CyclicIsogenyBounds.PeriodMethod
