/- Reading edition
Combines a prior growth estimate with effective size hypotheses for two points, one having
every base field point as a specialisation.
-/

module
public import P.Consequences.N.NonvanishingLeadingCoeffSpecLift
public import P.Consequences.J.JointSpecializationOfGroupSums
public import P.Consequences.G.GenericSumCompositumConstruction
public import P.Consequences.R.RelativeAlgebraicClosureSlicing

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta DifferenceEquationsReduction importedLogForms

theorem lift_bound_for_two_point_data : DifferenceEquationsReduction := by
  intro G G' hBound hT hG2 S g θ hS K₀ _ _ _ _ Z ptZero ζ T₀ fibreInterpInt hZNondeg L _ _ _ _ δ o b T hδ
  classical
  have hG : Good G := hBound.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => is_algebraic_adjoin_of_alg_of_size2 hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, xPt, t, hxh, hxo, hSpecializes, hZetaSpec, htSubset, hcard, hAlgIndepSum, hva, hyi⟩ :=
    exists_disjoint_sum_extension S Z ptZero ζ T₀ fibreInterpInt.1 fibreInterpInt.2.1 fibreInterpInt.2.2.1 fibreInterpInt.2.2.2 hZNondeg δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, cAux, R, hκ, hOrderTauBound, hRb, hRadius, hR, hka, hDeltaLe⟩ :=
    exists_slice_of_third_eq S hG hT hG2 hS Z ptZero ζ T₀ fibreInterpInt δ o b T hδ i₀ i₁ xPt t hxh hxo hSpecializes hZetaSpec htSubset hAlgIndepSum hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => xPt s := hAlgIndepSum.comp Sum.inl Sum.inl_injective
  have hCardSdiffAddLe : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset htSubset]
    have := Finset.card_le_card htSubset
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.RationalPoint2 M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Specialises2 S.E X := by
    intro M _ _ _ _ X
    have h1 := (RationalPoint2.specialises_iff_normalized_aeval (E := S.E) hxh fibreInterpInt.2.1 hxo fibreInterpInt.1.2.1).2 hZetaSpec
    exact h1.trans (specialises_of_witt_subst_family_eq_univ S hZNondeg M X)
  have hle : G^[40] g ≤ G' g := (IteratedLift.lift (i := 0) hBound).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, hRadius l⟩, ?_⟩
  intro M _ _ _ _ X x hX hx
  refine ⟨fun η y hκη hy hη hyo l => ?_, fun hM hlead => ?_⟩
  · have hJointSpec := joint_spec_of_sub_spec S δ b T hδ.2.1 hba _ ptZero xPt hxh hxo T₀ hxi κ cAux hκ hOrderTauBound t hka hCardSdiffAddLe
      hDeltaLe M X x hX hx η y hκη hy hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have hVecProp : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, eval_two_option_equiv_left_eq_aeval, aeval_rename, e]
    have h0 := hJointSpec (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← hVecProp]; exact hR l)
    rw [aeval_map_algebraMap, ← hVecProp] at h0
    exact h0
  · exact exists_split_spec_of_lead_ne_zero S δ _ ptZero xPt hxh hxo fibreInterpInt.1.1 hgen κ cAux hκ hOrderTauBound R hR hDeltaLe M X x hX hx hlead

end ArithmeticResults.LogCotangent2
