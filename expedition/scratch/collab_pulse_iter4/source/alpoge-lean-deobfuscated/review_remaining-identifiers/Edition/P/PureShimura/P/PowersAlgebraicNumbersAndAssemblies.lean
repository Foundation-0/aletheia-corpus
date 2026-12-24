/- Reading edition
Proves stability of basis changes, fixed points and nondegeneracy under matrix powers,
computes a trace in terms of the Killing form, shows algebraic numbers are countable and
algebraically closed, and assembles major reductions.
-/

import P.PureShimura.R.RoutingSymmetryAndKillingCasts
import P.PureShimura.A.AnalyticCurvesInClosedSubsets
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)

variable {D : Datum2} {y : Vec2 D.n ℝ}

theorem basis_change_pow {α : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D α) (m : ℕ) : D.EquivariantBasisChanges D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : SquareMatrix D.n ℚ).map _ = 1 from realMatrix_one, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨harm.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from ratMatrixToReal_mul α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem fixed_point_pow {α : SquareMatrix D.n ℚ} (h : realMatrix α *ᵥ y = y) (m : ℕ) : realMatrix (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, realMatrix_one, one_mulVec]
  | succ m ih => rw [pow_succ', ratMatrixToReal_mul, ← mulVec_mulVec, ih, h]

theorem nondegenerate_pow {T : GaloisCorrespondence2 D} {σ u} {α β : SquareMatrix D.n ℚ} (h : Uniform2 T T σ u u α β) (m : ℕ) : Uniform2 T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, realMatrix_one, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', ratMatrixToReal_mul, ratMatrixToReal_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem trace_ad_pm_eq_killing (y : Vec2 D.n ℝ) (a : Vec2 D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (bounded_generated_field_properties D y (countable_algebraicClosure_rat a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) := Matrix.ext fun i j => by
    simp [ad, permutationTags, countable_algebraicClosure_rat, Matrix.sum_apply]
  have e2 : ((bounded_generated_field_properties D y (countable_algebraicClosure_rat a) : ℝ) : ℂ) = (ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) * D.complexAdjoint y).trace := by
    rw [complexAdjoint, trace_mul_comm, ← killing_eq_trace_ad_mul]
    simp [bounded_generated_field_properties, permutationTags, killingMatrix2, mulVec, dotProduct]
  have e3 : (ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) * D.complexAdjoint y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', killingMatrix2 D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (killing_det_ne_zero (R := ℂ) D.mem).isUnit⟩
    have a1 := ad_transpose_killing (L := D.L) (permutationTags (countable_algebraicClosure_rat a))
    have a2 := ad_transpose_killing (L := D.L) (permutationTags y)
    rw [complexAdjoint, sq]
    generalize ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) = A, ad D.L ℂ (permutationTags y) = Y, killingMatrix2 D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, e3, sub_zero]
  rfl

theorem reduction_chain_assembly (m0 : FrobeniusNorm) (hIgnore : Transfer4) (pc : hasSizeBound) (hk : ProjectiveHeightLaws) (el : SpecialPointFixingAutomorphism) (ta : GaloisEquivarianceOfCharpoly) : GeneralFrobAndReductionSpec := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (correspondenceOfDatum C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, hMulLeftLe⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (hIgnore D u u' w).2.2.1 a _ (hMulLeftLe ▸ (hIgnore D u u' w).2.2.2 α β Q b2)
  obtain rfl := (((hIgnore D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : SquareMatrix D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have hMapSmul : ∀ (c : ℚ) (A : SquareMatrix D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, hMapSmul, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (basis_change_pow a1 k) (basis_change_pow b1 k) (fixed_point_pow a2 k) (fixed_point_pow first_index_card_le_two_pow_T.symm k) m (nondegenerate_pow hNormPowBound2 k)]
  have := key Q
  rwa [← hMulLeftLe, c2, trace_ad_pm_eq_killing, trace_ad_pm_eq_killing, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem mapsIntegerSteps_of_congr {u v : ℕ → SquareMatrix D.n ℤ} {U U' : RationalSubspace D.n} (c : IsModularlyIntertwined u U U') (h : ∀ N, 0 < N → ∃ γ : IntGL D.n,
    U'.map (castMap2 γ).mulVecLin ≤ U' ∧ sameValueAt N (v N) (γ.1 * u N)) : IsModularlyIntertwined v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, e3⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (e3 j).mul_left _

theorem main_descent_assembly : GaloisTransportReduction := by
  intro pairInput hStep hTenStep hBlock5 frameworkInput c2 m0 k c1 heightBoundOffdiag hBoundAux S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.GaloisCompatibleData σ y y' u → finrank ℚ (D.partner y') ≤ finrank ℚ (D.partner y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.partner y) ≤ finrank ℚ (D.partner y') → IsModularlyIntertwined u (D.partner y) (D.partner y')) := fun σ y y' u m => by
    have A := admissible_minimal_subspace (C.wf _ _ _ _ m).1
    obtain ⟨U, le, hUSpec, e⟩ := (hTenStep D _ y).1 (compatible_of_admissible A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (frameworkInput D).2.2 _ y A⟩
    have x1 : D.partner x ≤ D.partner y := sInf_le (((hBlock5 D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', hUMem, a1, a2, a3, hMulLeftLe⟩ := heightBoundOffdiag D (correspondenceOfDatum C) σ y y' u U (c1 D C) m hUSpec
    obtain ⟨x', hx', v, mv, hVEq⟩ := hMulLeftLe x hx
    obtain ⟨v', w, hVMem, -⟩ := (m0 D (correspondenceOfDatum C) σ x x' v mv).1
    obtain ⟨hFirstBound, b1⟩ := hBoundAux D C σ x x' v mv cm
    have b2 := (hBoundAux D C _ x' x v' hVMem hFirstBound).2
    have first_index_card_le_two_pow_T : IsModularlyIntertwined v U U' := mapsIntegerSteps_of_congr a1 fun N hN => (hVEq N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 hUMem h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.TorsionMatrixCompatibility U y → x ∈ D.subspaceSlice U y → y ∈ D.subspaceSlice (U ⊔ D.partner x) x := fun n h =>
      ⟨n.1, realSpan_le_realSpan_iff.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.partner y = U ⊔ D.partner x := le_antisymm (sInf_le (((hBlock5 D _ x).1 ((hBlock5 D U x).2 ((hStep D U y hUSpec.1).1 x hx).1).1).1 y
      (up hUSpec.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (hStep D U' y' hUMem.1).1 x' hx'
    obtain ⟨V, d2⟩ := (hBlock5 D U' x').2 n'
    have V' := ((hBlock5 D _ x').1 V).1 y' (up hUMem.1 hx')
    have l' : D.partner y' ≤ U' ⊔ D.partner x' := sInf_le V'.2
    have r := (k D v' v (can_route_symm w) _ _ ((k D v' v (can_route_symm w) _ _ ((k D v v' w _ _ first_index_card_le_two_pow_T).2.2.2.2 a2.le).1).2.1 _ _ b2).2).1
    have hNormPowBound2 := ((k D v v' w _ _ first_index_card_le_two_pow_T).2.1 _ _ b1).2
    rw [← e1] at r hNormPowBound2
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((hBlock5 D _ y').1 V').2.1
      have hStepApplied := ((hStep D _ x' (compatible_of_admissible V)).1 y' (up hUMem.1 hx')).2
      have hXPrimeProp := ((frameworkInput D).2.1 x' hx'.1).1 hFirstBound
      have hPeriodLeSd : D.hFinMod U y ≤ D.sd y := ((hStep D U y hUSpec.1).2.1 _ (compatible_of_admissible A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at hNormPowBound2
      refine mapsIntegerSteps_of_congr hNormPowBound2 fun N hN => ?_
      obtain ⟨γ, g1, g2, hGammaProp⟩ := hVEq N hN
      obtain ⟨z, hz, hzSpec⟩ := g2.ge (PrimeFiltrationFamily.mem_own_lie_domain V'.1)
      have hLevelProp := (lie_domain_transport_by_isomorphism2 D D _ _ y' ((canonical_heights_holds3 D 3).2 _ (((canonical_heights_holds3 D 3).1 _).1 (inv_mem g1)).1) hUMem.1).2.2.2.1
      rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, show act2 γ⁻¹ y' = z by rw [← hzSpec, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]] at hLevelProp
      refine ⟨γ⁻¹, hLevelProp.ge.trans (sInf_le ⟨(admissible_minimal_subspace V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (realSpan_le_realSpan_iff.2 (le_sup_left.trans e2.ge) hz.2) (admissible_minimal_subspace V'.1).2.2
      · have := sameValueAt_mul γ⁻¹.1 hGammaProp i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (correspondenceOfDatum C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨b1, b2, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm b2, a3 b1, fun U t => heightBoundOffdiag D (correspondenceOfDatum C) σ y y' u U (c1 D C) m t⟩

theorem mem_algebraicNumbers_iff {x : ℂ} : x ∈ Siegel2.F.AlgNumbers ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem isAlgebraic_of_over_closure {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem mem_of_isAlgebraic2 {x : ℂ} (h : IsAlgebraic Siegel2.F.AlgNumbers x) : x ∈ Siegel2.F.AlgNumbers := mem_algebraicNumbers_iff.2 (isAlgebraic_of_over_closure h)
theorem countable_algebraic_numbers2 : Countable Siegel2.F.AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicNumbers_iff.1).to_subtype

theorem transcendence_assembly : SchemeSpecializationReduction := by
  intro idealUnit hLower lv hBlock5 hPrecondition frameworkInput fd t0 ho re al powAct S D
  replace powAct := powAct S D
  generalize S.C D = C at powAct ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hOrbitSubset : ∀ U y, orbitSet (D.level2 3) (D.subspaceSlice U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact PrimeFiltrationFamily.arithmetic_action_mem_domain (((lv D 3).1 γ).1 a).1 b.1
  have hGaloisConj : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', Siegel2.F.GaloisRelated D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (powAct σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, mem_realSpan_top⟩, Set.Subset.antisymm
    (fun x h => PrimeFiltrationFamily.subset_arithmetic_saturation _ _ ⟨h, mem_realSpan_top⟩) (hOrbitSubset _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (hGaloisConj σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (compatible_of_admissible a)).1, (hLower _ _ D.X (C.θ 3)).2 Siegel2.F.AlgNumbers _ {x ∈ D.subspaceSlice U y | D.IsSpecialPoint x}
      (fun x h => PrimeFiltrationFamily.subset_arithmetic_saturation _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => mem_of_isAlgebraic2 ((idealUnit _ countable_algebraic_numbers2).2.1 _
        (((frameworkInput D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := hGaloisConj σ (s _ (mem_algebraicNumbers_iff.2 hζ)) x h.1.1
      exact ⟨x', ((frameworkInput D).2.1 x' c.2.1).2 (e.trans (((frameworkInput D).2.1 x h.1.1).1 h.2)),
        (ratio_eq_of_proportional2 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.subspaceSlice U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.holomorphic i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.subspaceSlice U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => PrimeFiltrationFamily.lie_domain_eq_of_admissible h.2 ▸ (frameworkInput D).2.2 U x (((hBlock5 D U y).1 a).1 x h)
      intro p hp
      have hX := hOrbitSubset U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (negStep.mem_of_closed_of_orthogonal (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => orbitSet (D.level2 3) (D.subspaceSlice U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := PrimeFiltrationFamily.translateWitt lv hPrecondition u (compatible_of_admissible a)
    refine ⟨_, Set.mem_biUnion hP ⟨PrimeFiltrationFamily.projection_level_map_aut u d, _, r, n⟩, ?_⟩
    rw [PrimeFiltrationFamily.lie_domain_eq_of_admissible (x := act2 γ y) (y := 0) (by rw [sub_zero]; exact PrimeFiltrationFamily.arithmetic_action_mem_mapped_span a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (PrimeFiltrationFamily.arithmeticAction_mul_apply _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right]⟩

end PureShimura2.LinearGroup.CoordinateAgreement
