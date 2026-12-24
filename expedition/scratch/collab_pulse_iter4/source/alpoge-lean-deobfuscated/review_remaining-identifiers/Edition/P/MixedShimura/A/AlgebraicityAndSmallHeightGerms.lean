/- Reading edition
Shows number field images are algebraic, characterizes small germs through normalized
heights relative to the growth sequence, and combines several component statements into
the derivation inputs reduction.
-/

import P.MixedShimura.D.DerivativeRelationsAndContradiction
import P.MixedShimura.N.NormalizedHeightsOfChartCoordinates
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem isAlgebraic_image_numberField {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem toGerm_mem_small_iff_height {S : UltraHeightData} {z : IsRealValued S} :
    weightGapBound S z ∈ S.o ↔ Tendsto (fun m => @boundedNormalizedHeight _ (S.binaryEquiv m) (z m) / S.h m) S.𝒰 (𝓝 0) := toGerm_mem_small_iff
theorem toGerm_mem_bounded_of_height_le {S : UltraHeightData} {z : IsRealValued S} {C : ℝ} (h : ∀ m, @boundedNormalizedHeight _ (S.binaryEquiv m) (z m) ≤ C * S.h m) : weightGapBound S z ∈ S.CoordPolynomial :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem hSizeEq2 (good : unipotentGrowth) (hRouting5 : isBoundedMeasurable2) (par : PolynomialRelationsAndFlowInvariance) (ratIndicator : ExistsSeparatingRelations) : DerivationInputsReduction := by
  classical
  intro h0 sz u1 hPreFlow flow hPostFlow exists_bounded_coefficient_matrix tan hSpecialInput hSpecialAux _ g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (sz g) (tan g)) (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (hSpecialInput g) (good g))
    (show EventuallyOnPositiveMultiples fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨hBase, sz⟩, tan⟩, ⟨hSpecialInput, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : isChartPlace D E V θ, ht p.y ≤ C * (logRootDiscriminant2 p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 hNonzero30 ⟨s, c, hScaledNOneLe, hTagCapacity, hFirstIndexCard⟩ hIterLeAckFive hIterAckFourLe => ?_⟩
    choose c' hc' using ((hRouting5 g r M _ 𝒯 hg).off T hNonzero30.1).2
    obtain ⟨p1, p2, hBoundThird⟩ := valuation_bound_nonneg_and_finrank_pos k hIterAckFourLe
    refine (hC (s, fun o => if MixedShimura2.co M T (o, c o) = 0 then c' o else c o, {j | MixedShimura2.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, hNonzero30, hIterLeAckFive, hIterAckFourLe, hScaledNOneLe, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg hTagCapacity, if_neg ((hFirstIndexCard μ hμ).trans_ne hTagCapacity), hFirstIndexCard μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have hWtBound := fun m => valuation_bound_nonneg_and_finrank_pos _ (p m).wt
  have q0 : ∀ m, 0 < logRootDiscriminant2 (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(hWtBound m).1, (hWtBound m).2.1, (hWtBound m).2.2]
  have hAuxApply := fun a C a0 ha => tendsto_div_zero_of_linear_domination (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : UltraHeightData := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).binaryEquiv, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    hAuxApply _ 1 (fun m => add_nonneg (hWtBound m).1 (hWtBound m).2.2.le) fun m => by linarith [(hWtBound m).2.1]⟩
  obtain ⟨k₀, k₁, u1, hK0Prop, hK1Prop, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := ratIndicator r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, IsBalancedRelation 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ siegelBlockMatrices g r := fun m => (p m).periodPoints2.1
  have hFamilyBound := fun m c => chartCoords_mem_of_balanced_products (fun e => (hSpecialInput r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => co_none_eq_theta_constant2 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : PreservesUpper g r M ⊕ (weights5 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = hNormSmul c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, hFamilyBound m c₀ j⟩, fun _ _ => rfl⟩
  have hzInlEq : ∀ o c m, (z (.inl (o, c)) m : ℂ) = MixedShimura2.co M (p m).T (o, c) / MixedShimura2.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, hNormSmul, Sum.elim_inl]
  have hzNoneEq : ∀ c m, (z (.inl (none, c)) m : ℂ) = valueRatio M (c₀ none) (tau2 (p m).T) c := fun c m => by
    rw [hzInlEq, cn, cn, valueRatio]
  have hzNoneMem : ∀ c, weightGapBound S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (toGerm_mem_small_iff_height.2 (hAuxApply (fun m => boundedNormalizedHeight (z (.inl (none, c)) m)) |hBase| (fun m => normHeight_nonneg _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : LayeredIndex g M × LayeredIndex g M → (p m).k,
        ∀ c, (y c : ℂ) = thetaConstantAtLevel M (tau2 (p m).T) c.1 / thetaConstantAtLevel M (tau2 (p m).T) c.2 :=
      ⟨fun c => ⟨thetaConstantAtLevel M (tau2 (p m).T) c.1 / thetaConstantAtLevel M (tau2 (p m).T) c.2, by
        have := hFamilyBound m (fun _ => c.2) (.inl (none, c.1))
        rwa [hNormSmul, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [hzNoneEq, hy, valueRatio])]
    exact (normHeight_le_tupleHeight y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(hWtBound m).2.1]) (add_nonneg (hWtBound m).1 (hWtBound m).2.2.le) (abs_nonneg _)))
  have hConstMem : ∀ a (h : ∀ m, a ∈ (p m).k), weightGapBound S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (isAlgebraic_image_numberField k₀ (((germRingHom2 S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have hCoNeZero : ∀ m o, thetaCharAtLevel M (tau2 (p m).T) (c₀ o) (localLift (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (co_eq_theta_mul_exp (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := exists_bounded_coefficient_matrix g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (tau2 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (localLift (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (hCoNeZero m o)
    (fun c => ⟨hzNoneEq c m, by rw [hzInlEq, co_eq_theta_mul_exp (hT m).1, co_eq_theta_mul_exp (hT m).1, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W hIndexJ using hPostFlow g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let modelData : GaussianFiltrationData S (UpperIndex r) (LayeredIndex g M) (weights5 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => DiagonalTorsion M 𝔲 (p m).T,
    fun m => (p m).t, fun m => isDerivativeRelation (c₀ none) (p m).T (p m).k⟩
  have L : shareChannel modelData (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, hzNoneEq, hA, fun m c₁ => hIndexJ c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).hPrimeCase (none, c) :))
      fun h => (p m).ne none (((p m).hPrimeCase _).2 h), hConstMem _ fun m => (p m).ζ, hzNoneMem⟩
  have hg := fun m => chartCoords_height_comparison (c₀ := c₀) h0 (p m).periodPoints2.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, modelData.gen j = weightGapBound S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (LayeredIndex g M) := ⟨c₀ none⟩
  refine L.fin (L.bounded_descent_of_flatness tan exists_bounded_coefficient_matrix h4 hM u1 u4 (fun a ha => hK0Prop.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => hK1Prop x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, hAuxApply _ 1 (fun m => (hWtBound m).2.1) fun m => by linarith [(hWtBound m).1, (hWtBound m).2.2]⟩
    (fun j m m' h h' => h (((p m).hPrimeCase j).2 (((p m').hPrimeCase j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 hPreFlow hSpecialAux flow tan
    E.toSubfield (fun a ha => hConstMem a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 hNonzero30 =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).arithmetic_action_preserves_curve (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact hK0Prop.ge (toGerm_mem_bounded_of_height_le fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => boundedNormalizedHeight (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : modelData.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (toGerm_mem_small_iff_height (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (PreservesUpper g r M × PreservesUpper g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, ht_eq (z · m), Finset.sum_div]
  · have e : ∀ T : CoordinateFamily (g + r), hNormSmul c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = hNormSmul c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (hNonzero30 (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end MixedShimura2.Special2.ResidueBox
