/- Reading edition
Bounds normalized logarithmic heights of polynomial evaluations and roots, then compares
theta coordinate heights at levels M and 3 when 3 divides M.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.T.ThetaPairSetClosedness
import P.PureShimura.U.UltralimitAlgebraicRelations
import P.MixedShimura.I.InertConjugatePlaceBounds
import P.MixedShimura.N.NormalizedHeightsOfChartCoordinates
import P.MixedShimura.N.NormalizedHeightSubfields
import P.Siegel.S.SiegelGermCountingReduction

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.RelationInput
open Filter MvPolynomial Height PureShimura2 PureShimura2.Z.logT PureShimura2.Z.SizeAtMost2
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht isInertConjugate GlobalSections2 ratios_eq_of_proportional proportional_of_coordinate_ratios_eq ratios_eq_of_galois_translate ht_nonneg)
open MixedShimura2.Special2.ResidueBox (boundedNormalizedHeight normHeight_nonneg normHeight_eq_of_cast_eq normHeight_le_tupleHeight)
variable {κ : Type} [Fintype κ]

section
variable {k : ComplexSubfield} [NumberField k] (x y : k)
theorem cast_finrank_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem normalized_height_mul_le : boundedNormalizedHeight (x * y) ≤ boundedNormalizedHeight x + boundedNormalizedHeight y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) cast_finrank_pos.le).trans_eq (add_div _ _ _)
theorem normalized_height_div_le : boundedNormalizedHeight (x / y) ≤ boundedNormalizedHeight x + boundedNormalizedHeight y := by
  rw [div_eq_mul_inv]
  exact (normalized_height_mul_le _ _).trans_eq (by simp only [boundedNormalizedHeight, logHeight₁_inv])
theorem normalized_height_add_le : boundedNormalizedHeight (x + y) ≤ Real.log 2 + boundedNormalizedHeight x + boundedNormalizedHeight y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) cast_finrank_pos.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ cast_finrank_pos.ne']; rfl)
end
theorem normalized_height_aeval_le (h0 : GlobalSections2) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ComplexSubfield) [NumberField k] (w : κ → k),
    boundedNormalizedHeight (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : ComplexSubfield) := {}
    refine ⟨boundedNormalizedHeight (q : (⊥ : ComplexSubfield)), normHeight_nonneg _, fun k _ w => (normHeight_eq_of_cast_eq h0 (by simp)).trans_le (le_mul_of_one_le_right (normHeight_nonneg _) ?_)⟩
    linarith [ht_nonneg w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [normalized_height_add_le (aeval w p) (aeval w q), hp k w, hq k w, ht_nonneg w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [normalized_height_mul_le (aeval w p) (w i), hp k w, normHeight_le_tupleHeight w i]
theorem height_root_of_specialization_le (h0 : GlobalSections2) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : ComplexSubfield) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → boundedNormalizedHeight x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => normalized_height_aeval_le h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (MixedShimura2.Special2.K.logHeight_monic_root_le (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (cast_finrank_pos (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ cast_finrank_pos.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [ht_nonneg w])) (Finset.sum_le_sum fun i _ => (normalized_height_div_le _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem mem_field_of_fixed_by_aut (G : MixedShimura2.GeometricAndArithmeticHypotheses) (k : ComplexSubfield) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.hFieldTower k.toSubfield (Siegel2.ValuationGaloisDescent.countable_of_algebraic2 _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := MixedShimura2.Special2.numberField_sup_adjoin_range k a2
  have a3 := MixedShimura2.Special2.finrank_sup_adjoin_le_of_orbit_bound (Siegel2.ValuationGaloisDescent.isAut_of G.f.fieldTag) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (MixedShimura2.Special2.mem_sup_adjoin_range k _ ())

variable {D : Datum2} (C : D.ThetaFamilyData) {M : ℕ} (M0 : 0 < M) (hCubeMul : 3 ∣ M)
include hCubeMul in
theorem roundedWeight_le_scaled : D.level2 M ≤ D.level2 3 := fun _ g => mem_congruence_of_congr g fun i j => (Int.natCast_dvd_natCast.2 hCubeMul).trans (congr_one_of_mem_congruence g i j)
include M0 hCubeMul
theorem dropUnit {σ : ℂ ≃+* ℂ} (hDetNe22 : σ (C.ζ 3) = C.ζ 3) (hZetaMem11 : σ (C.ζ M) = C.ζ M) {y y' : Vec2 D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : coordinateRatio (C.θ M y') = fun i => σ (coordinateRatio (C.θ M y) i)) : coordinateRatio (C.θ 3 y') = fun i => σ (coordinateRatio (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 hCubeMul hZetaMem11).1 y m
  have c := (C.ex M σ M0 hCubeMul hZetaMem11).2 _ _ _ a b
  have B := (C.base M M0 hCubeMul).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (proportional_of_coordinate_ratios_eq (B.model.ne x c.2.1) (e.trans (ratios_eq_of_galois_translate c).symm))
  rw [ratios_eq_of_proportional (theta_proportional_under_congruence (first_index_card_le_two_pow_T C) (roundedWeight_le_scaled hCubeMul g) c.2.1), ratios_eq_of_galois_translate ((C.ex 3 σ three_pos dvd_rfl hDetNe22).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem theta_height_le_level_three (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (level2 : Z.uniformGeneralTypeBound) : ∃ c : ℝ, ∀ y (k : ComplexSubfield) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = coordinateRatio (C.θ M y) i) → ThetaCoordinatesOver C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k binaryEquiv η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 hCubeMul).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.ratIndicator _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := Siegel2.Count2.exists_finite_defining_polynomials {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = embed2 (C.θ M) c₀ x ∧ e ∘ .inr = embed2 (C.θ 3) c₁ (H.modularAction D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.optimalAlg _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (embed2 (C.θ M) c₀ (y j)) (embed2 (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [modularAction_one2]; rfl⟩) i)
  obtain ⟨p, p1, p2, hDef⟩ := eq_projEmbed_of_polyClosure B (c₀ := c₀) (transport2.map zc .inl fun e ⟨x, u1, hLe, hDiff, _⟩ => ⟨x, u1, hLe, hDiff⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (prod_ne_zero_iff_eventually l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have hResult := thetaThree_of_polyClosure b.cone (b.chartBound_scale D).choose basisChange_one (fun γ g => ⟨γ, roundedWeight_le_scaled hCubeMul g, by rw [one_mul, mul_one]⟩) C M0 hCubeMul zc p1 p2 hDef
  rw [modularAction_one2] at hResult
  have hThetaNe : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [embed2, e] using (congrFun hResult c₁).symm.trans ((limit_eq_one_iff_eventually l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), boundedNormalizedHeight (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (level2 D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using hCubeMul, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) hThetaNe
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) hResult).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => isLimit_iff_aeval_eq_zero_eventually.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := height_root_of_specialization_le a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (embed2 (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun hDef j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show embed2 (C.θ M) c₀ (y i) j = coordinateRatio (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [ht_nonneg (ξ i)])))
  rw [MixedShimura2.Special2.ResidueBox.ht_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (normalized_height_div_le _ _).trans (add_le_add (u _) (u _))

omit M0 hCubeMul in
theorem assemble_theta_level_estimates (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (level2 : Z.uniformGeneralTypeBound) (theta_congruence_up_to_sign : Z.thetaRigidity) : ThetaHeightComparison := fun D C M M0 hCubeMul => by
  obtain ⟨c, hc⟩ := theta_height_le_level_three C M0 hCubeMul a b level2
  obtain ⟨N, hN2, hN⟩ := theta_congruence_up_to_sign D C M M0 hCubeMul
  haveI : NumberField (⊥ : ComplexSubfield) := {}
  have := MixedShimura2.Special2.numberField_sup_adjoin_range ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 hCubeMul).2⟩)
  obtain ⟨N', hNPrime, exists_unramified_level⟩ := MixedShimura2.Special2.IsUniformizerLike.exists_unramified_level (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos hN2 hNPrime, fun y m k _ η hDetNe22 hZetaMem11 hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, dropUnit C M0 hCubeMul
    (exists_unramified_level O σ (valuation_natCast_dvd O (dvd_mul_left _ _) v) s _ (MixedShimura2.Special2.mem_sup_adjoin_range _ _ 0))
    (exists_unramified_level O σ (valuation_natCast_dvd O (dvd_mul_left _ _) v) s _ (MixedShimura2.Special2.mem_sup_adjoin_range _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, coordinateRatio (C.θ 3 y) i ∈ k := fun i => mem_field_of_fixed_by_aut a.G k fun σ s => (congrFun (dropUnit C M0 hCubeMul (s _ hDetNe22) (s _ hZetaMem11) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : ThetaCoordinatesOver C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, hDetNe22, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := exists_maximizer O ((C.base M M0 hCubeMul).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (valuation_natCast_dvd O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [coordinateRatio, u, t1] using congrFun e (t, t)
  · rw [show embed2 (C.θ M) t (act2 γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end MixedShimura3.RelationInput
