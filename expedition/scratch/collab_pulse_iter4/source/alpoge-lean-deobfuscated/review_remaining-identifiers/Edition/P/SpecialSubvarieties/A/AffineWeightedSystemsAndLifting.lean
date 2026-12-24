/- Reading edition
Packages a weighted system of algebraic data and proves genericity, integrality
propagation and lifting statements, plus that a bounded-height complex number has bounded
extended degree.
-/

import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.U.UltralimitsOfSpecialPointSystems
import P.SpecialSubvarieties.P.PointBoundsFromAuxiliaryInputs

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.P
open Siegel2 MixedShimura2 MvPolynomial ZilberPink3 ZilberPink3.P MixedShimura3 MixedShimura3.SpecialPointSystem
open GrowthBounds (ScaleAtLeast65536 E Le)
open MixedShimura2.Special2 (ComplexSubfield ht coordinateRatio GlobalSections2)
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound hxPolar integerLogHeight flagWeightsSatisfy)
attribute [local irreducible] GrowthBounds.E
variable {R : ℕ}

structure AuxiliaryPolynomialData (R : ℕ) where
  (S S' : SpecialPointSystem)
  UniformPowerComparison : S.IsTranslationBound S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : GeometricAndArithmeticHypotheses
  k : Inputs2
  pos : 1 ≤ R
  pr : pairConsistencyIndicator UniformPowerComparison (a e₃) R
  h𝒢 : RankPresentation R 𝒢
  rel2 : UniformPowerComparison.R p q
  full : S'.sd q + UniformPowerComparison.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.AlgNumbers
  mem : p ∈ StepFiber S.X S.θ 𝒢 (a ∘ e₁)
  mapProp : ¬ F.IsOptimalAt S.X S.θ S.sp (StepFiber S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace AuxiliaryPolynomialData
variable (s : AuxiliaryPolynomialData R)
def y : s.S.κ → ℂ := F.embed2 s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.embed2 s.S'.θ s.i' s.q

theorem both_ratio_ranks_eq_zero_of_sd_le {T T'} (h : s.UniformPowerComparison.R T T') (v : T ∈ StepFiber s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.projectiveLocus F.AlgNumbers T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.thetaRatioTrDeg T') : s.S.thetaRatioTrDeg T = 0 ∧ s.S'.thetaRatioTrDeg T' = 0 := by
  obtain ⟨a1, a2, a3, hMulLeftLe, -⟩ := s.UniformPowerComparison.mem _ _ h
  have r1 : s.S'.thetaRatioTrDeg T' ≤ s.S.thetaRatioTrDeg T := ratio_rank_le_of_dependence s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.complexDimension2 (s.S.projectiveLocus F.AlgNumbers T) = s.S.thetaRatioTrDeg T := dim_locus_eq_trdeg s.G s.k a1
  suffices z : s.S.thetaRatioTrDeg T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.mapProp ⟨_, locus_irreducible_of_algClosed s.G a1, lo, point_closure_subset_of_mem_closed ((fiber_defined_by _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).closure_subset2 subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (sd_trdeg_le_of_mem_locus s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.complexDimension2 (s.S.projectiveLocus F.AlgNumbers T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsValuationCompatible R S I) (ia : Fin s.m' → σ) (coordMap10 : s.S.κ → σ)
    (rightMap : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ coordMap10 = s.y) (hy' : S ∘ rightMap = s.y') (constantLift : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.AlgNumbers P → eval ξ P = 0 → P ∈ I) ∧ s.UniformPowerComparison.R T T' ∧
      T ∈ StepFiber s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.projectiveLocus F.AlgNumbers T ∧ NonzeroScalarProportional (s.S.θ T) (ξ ∘ coordMap10) ∧ NonzeroScalarProportional (s.S'.θ T') (ξ ∘ rightMap) ∧
      ξ (coordMap10 s.i) = 1 ∧ ξ (rightMap s.i') = 1 := by
  obtain ⟨ξ, z, hNormSmul⟩ := s.G.f.hAdmissibleChoice σ I F.AlgNumbers hI.1 algebraic_numbers_countable
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, FrobeniusProjectiveFiltration.HasPermutationExpansion f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_map_int_cast_eq_aeval ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (hNormSmul _ (over_X _ i) ((eval_X i).trans k))))
  have hXiComp : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (constantLift i)
  have hLeftRel : NonzeroScalarProportional (s.S.θ s.p) (S ∘ coordMap10) := by rw [hy]; exact proportional_normalized s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim coordMap10 rightMap)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ coordMap10) (t ∘ rightMap))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, hPrLeft, hPrRight⟩ := s.pr _ _ (S ∘ coordMap10) (S ∘ rightMap) (ξ ∘ coordMap10) (ξ ∘ rightMap) s.rel2 hLeftRel (by rw [hy']; exact proportional_normalized s.ne.2)
    (fun f a b => by rw [← hXiComp, ← ev]; exact rel _ (expansion_rename a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((FrobeniusProjectiveFiltration.HasPermutationExpansion.X j).sub2 ((monomial_expansion 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, hNormSmul, r, ⟨(s.UniformPowerComparison.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, hPrLeft, hPrRight,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨hGenMem, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) coordMap10) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ coordMap10)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← weighted_zero_iff_proportional _ hk hPrLeft, ← hXiComp, ← ev]
    refine rel _ (expansion_rename hGenMem _) ?_
    rw [ev, ha, weighted_zero_iff_proportional _ hk hLeftRel]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (hNormSmul _ (over_rename o coordMap10) (by rw [eval_rename, homogeneous_zero_iff_proportional hk hPrLeft]; exact h))
    rwa [eval_rename, homogeneous_zero_iff_proportional hk hLeftRel] at this

theorem hDegBound7 {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.AlgNumbers) (j : κ) : y j ∈ F.AlgNumbers := by
  have := congrFun (ratios_eq_of_proportional h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.AlgNumbers)) (k i j)

theorem coordinate_y_mem_ideal {I} (hI : IsValuationCompatible R (Sum.elim (Sum.elim s.a s.y') s.y) I) (constantLift : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, hNormSmul, a1, hMulLeftLe, hStep58, hGen16, hGenLast, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => constantLift (.inl i)
  obtain ⟨b1, b2, -⟩ := s.UniformPowerComparison.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (constantLift (.inr i))] at hGenLast
  have k := (s.both_ratio_ranks_eq_zero_of_sd_le a1 hMulLeftLe hStep58 (le_add_right (sd_trdeg_le_of_mem_locus s.G s.k (s.UniformPowerComparison.mem _ _ s.rel2).2.1 ⟨b2, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (homogeneous_zero_iff_proportional hk hGenLast).1 ((homogeneous_zero_iff_proportional hk (proportional_normalized s.ne.2)).2 h)⟩).1)).1
  exact ZilberPink3.P.AuxiliaryPolynomialData.fix_advice hI hNormSmul (j := .inr j) (hDegBound7 hGen16 o ((ratio_rank_zero_iff_ratios_mem s.k.hRK (s.S.model.ne _ b1)).1 k) j)

theorem coordinate_y_prime_mem_ideal (hAlgebraic27 : ∀ j, s.y j ∈ F.AlgNumbers) {I} (hI : IsValuationCompatible R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (constantLift : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, hNormSmul, a1, -, -, hGen16, hGenLast, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => constantLift (.inl i)
  obtain ⟨b1, b2, hMemBound, -⟩ := s.UniformPowerComparison.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (constantLift (.inr i))] at hGen16
  have k := ratio_rank_le_of_dependence s.k.hRK (s.S.model.ne _ b1) (s.S'.model.ne _ b2) hMemBound
  rw [(ratio_rank_zero_iff_ratios_mem s.k.hRK (s.S.model.ne _ b1)).2 fun c i => (congrFun (ratios_eq_of_proportional hGen16) (i, c)).subst
    (motive := (· ∈ F.AlgNumbers)) (div_mem (hAlgebraic27 i) (hAlgebraic27 c)), Nat.le_zero, ratio_rank_zero_iff_ratios_mem s.k.hRK (s.S'.model.ne _ b2)] at k
  exact ZilberPink3.P.AuxiliaryPolynomialData.fix_advice hI hNormSmul (j := .inr j) (hDegBound7 hGenLast o k j)

def vanishingRelations2 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (FrobeniusProjectiveFiltration.HasPermutationExpansion P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (hRelation3 : BoundedRelationPrimeExtension) (hR : ScaleAtLeast65536 R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.IsOptimalAt s.S'.X s.S'.θ s.S'.sp (StepFiber s.S'.X s.S'.θ (s.vanishingRelations2 (E 3 R)) s.a) s.q := by
  rintro ⟨W, hWidthBound, periodVector3, hWCompat, hWModel, hWSpec⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.hAnticommutators _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W hWidthBound ⟨_, periodVector3, s.ne.2⟩
  have hMemIdealIff : ∀ P, P ∈ F.hSegment s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.embed2 s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, hISpec⟩ := hRelation3 _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.hSegment s.S'.θ s.i' W).comap (specializeLeft2 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_partial_eval _ _ P).symm.trans ((hMemIdealIff _).1 (Ideal.mem_comap.1 h) _ periodVector3 s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (hMemIdealIff _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, hPSpec⟩ := exists_weighted_homogenization FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.two_pow_mono a s.i'
        have hLeSelf : Le 0 (E 2 R) (E 2 R) := Le.pairSub le_rfl
        rw [eval_partial_eval, eval_map_int_cast_eq_aeval, ← hPSpec _ _ (div_self t2), weighted_zero_iff_proportional _ p2 (proportional_normalized t2)]
        refine (hWCompat t1).2 P ⟨⟨p1.mono (GrowthBounds.le_E_succ_of_Le hR (hLeSelf.add hLeSelf).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (GrowthBounds.le_E_succ_of_Le (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.mul (Le.pow (hLeSelf.add Le.discriminant_estimates_le_bound) (Le.pairSub (GrowthBounds.le_E_of_le 2 c1)))
            (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)))
        · rw [← weighted_zero_iff_proportional _ p2 (proportional_normalized s.ne.2), hPSpec _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, hNormSmul, a1, hMulLeftLe, hStep58, -, hGenLast, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (hISpec (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, specializeLeft2])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.UniformPowerComparison.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.hSegment s.S'.θ s.i' W := fun Q => by
    have := hISpec (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, specializeLeft2, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (homogeneous_zero_iff_proportional hk hGenLast).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have hWLeT : s.S'.complexDimension2 W ≤ s.S'.thetaRatioTrDeg T' := (mono (W' := s.S'.projectiveLocus F.AlgNumbers T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (hNormSmul _ (over_rename o _) (by
      rw [eval_rename]; exact (homogeneous_zero_iff_proportional hk hGenLast).2 h))) k hk⟩).trans (dim_locus_eq_trdeg (K := F.AlgNumbers) s.G s.k a2).le
  have := (s.both_ratio_ranks_eq_zero_of_sd_le a1 hMulLeftLe hStep58 ((hWSpec T' m1).trans (Nat.add_le_add_left hWLeT _))).2
  exact absurd (hWModel.trans hWLeT) (by omega)
end AuxiliaryPolynomialData

theorem galois_conj_mem_stepFiber (G : GeometricAndArithmeticHypotheses) (S : SpecialPointSystem) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : RankPresentation R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.GaloisRelated S.X S.θ σ p p') (m : p ∈ StepFiber S.X S.θ 𝒢 a)
    (mapProp : ¬ F.IsOptimalAt S.X S.θ S.sp (StepFiber S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ StepFiber S.X S.θ 𝒢 a ∧
      ¬ F.IsOptimalAt S.X S.θ S.sp (StepFiber S.X S.θ 𝒢 a) p' ∧ coordinateRatio (S.θ p') = fun i => σ (coordinateRatio (S.θ p) i) := by
  obtain ⟨hFirstCond, hSum8⟩ := ((G.f.hDyadicTheta _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨hStep53, hFixed53⟩ := (hSum8 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((fiber_defined_by _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).closure_subset2 subset_rfl)
  exact ⟨hFirstCond, hStep53.1 m, fun k => mapProp (hFixed53 k), (ratios_eq_of_proportional c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem point2 (G₀ : GeometricAndArithmeticHypotheses) (k₀ : Inputs2) (h0 : GlobalSections2) (hRelation3 : BoundedRelationPrimeExtension) (iso : LinearDescentOfTrivialTorsionFiber) (weightPairs : GenericParameterExists) : MixedArithmeticStatement := by
  rintro Φ S R g hundred_le_lam cn ⟨J, S', UniformPowerComparison, G, n, z, st, hBound⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar hInput mapProp
  obtain ⟨-, ha, t0⟩ := degree_height_of_input h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hTwoLeX2 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ StepFiber S.X S.θ 𝒢 a → extendedDegree (Sum.elim a (coordinateRatio (S.θ p))) d →
      ¬ F.IsOptimalAt S.X S.θ S.sp (StepFiber S.X S.θ 𝒢 a) p → heightsBoundedBy (coordinateRatio (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (hBound j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt hBaseBound hLamLeB gj hp dg mapProp
    obtain ⟨-, hContinuous, unmatchedRankBits, admissibleOfIndex, g1, g2, hComp⟩ := hBound j
    have hLargeB0 : ScaleAtLeast65536 b₀ := le_trans hundred_le_lam hLamLeB
    obtain ⟨ρ, r1, r2, hRhoSpec⟩ := weightPairs b₀ hLargeB0
    obtain ⟨b, hb⟩ : ∃ b, b = PureShimuraBounds2.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (ackIterate_mono (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (ackIterate_mono (by norm_num) b₀)).trans (ackIterate_le_iterate g 3 b₀)
    replace hRhoSpec := hRhoSpec S _ (UniformPowerComparison j) (cn.1.trans hLamLeB) (hContinuous.1.trans hBaseBound) fun w x w' x' e => unmatchedRankBits w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans hBaseBound, fun m => flagWeightsSatisfy_mono (u.2 m) hBaseBound⟩ ⟨v.1.trans hBaseBound, fun m => flagWeightsSatisfy_mono (v.2 m) hBaseBound⟩
    rw [← hb] at r1 hRhoSpec
    have hLargeB := hLargeB0.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have hLeU : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((iterate_bound_step g hLargeB ub).trans (iterate_mono_count g (by norm_num) _))).trans_eq hU.symm
    have hPhiLeU : Φ (E 3 (E 1 b)) ≤ U := (apply_le_iterate_succ5 g ((GrowthBounds.E_comp 3 1 b).le.trans (iterate_bound_step g hLargeB ub))).trans_eq hU.symm
    have hBLeU : b ≤ U := hLeU (GrowthBounds.le_E _ _)
    have hCastBLeU : (b : ℝ) ≤ U := Nat.cast_le.2 hBLeU
    have hContainsSL5 := hLargeB.mono hBLeU
    have hLeMul3 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hContainsSL5
    obtain ⟨hDegree, hHeight, -⟩ := degree_height_of_input h0 r1
    obtain ⟨rel2, full⟩ := g1 _ _ gj
    have hMemSpec := ((UniformPowerComparison j).mem _ _ rel2).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ hMemSpec)
    have hLeSelf : Le 0 b b := Le.pairSub le_rfl
    have hFourMulBLeTower : 4 * b ≤ E 1 b := GrowthBounds.le_E_one_of_Le hLargeB (Le.mul Le.discriminant_estimates_le_bound hLeSelf).mono
    have hLarge6 : 65536 ≤ b := hLargeB
    have n0 := cn.1
    have hCont := hContinuous.1
    have hConsForall : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : AuxiliaryPolynomialData (E 1 b) :=
      { S := S, S' := S' j, UniformPowerComparison := UniformPowerComparison j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 hVanish => hRhoSpec p p' u u' x x' v1 v2 v3 fun f w => hVanish f (expansion_mono_bound w (by omega) (by omega))
        h𝒢 := fun P h => ⟨expansion_mono_bound (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        rel2 := rel2, full := full, alg := hConsForall (· ∈ F.AlgNumbers) (fun j => dg.curve_valuation_ratio_cases (.inl j)) (hDegree.curve_valuation_ratio_cases ()), mem := hp, mapProp := mapProp, ne := ⟨hi, hi'⟩ }
    have hDegBoundE := hLargeB.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have finiteness_branch_of_auxiliary_results : Fintype.card S.κ ≤ E 1 b := by omega
    have hCardLe : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : extendedDegree (Sum.elim T.a T.y) (d * b) := (dg.elim hDegree).of_dist_le2 le_rfl fun k h => by
      rintro (j | j)
      exacts [hConsForall (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have hEComp : E 4 (E 1 b) = E 5 b := GrowthBounds.E_comp 4 1 b
    have D2 : extendedDegree (Sum.elim T.a T.y') (U * d) := (degree_height_of_input h0 (iso _ _ _ _ hDegBoundE c1 hCardLe hCardLe (Sum.elim T.a T.y) T.y' id _ _ (input_of_bounded_degree h0 D1)
      fun I hI constantLift j => T.coordinate_y_prime_mem_ideal (fun j => D1.curve_valuation_ratio_cases (.inr j)) hI constantLift j)).1.of_dist_le2 (by
        have : E 5 b * b ≤ U := hLeU (GrowthBounds.le_E_succ_of_Le hLargeB (Le.mono (j := 1) (Le.mul (Le.pairSub le_rfl) (Le.pairSub (GrowthBounds.le_E 5 b)))))
        rw [hEComp]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : heightsBoundedBy T.a (t + b) := hConsForall (logHeight2 · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((hHeight ()).trans (by linarith))
    have hHeightBound : extendedDegree (Sum.elim T.a (coordinateRatio ((S' j).θ q))) (U * d) := D2.of_dist_le2 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (ratios_eq_of_proportional (proportional_normalized hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have hZLe : z j ≤ E 3 (E 1 b) := GrowthBounds.le_E_of_le 3 (by omega)
    have hCastLeU : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (hLeU (GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hLargeB
      (Le.mono (j := 2) (Le.add (Le.mul (Le.pairSub le_rfl) (Le.pairSub (GrowthBounds.le_E 1 b))) Le.discriminant_estimates_le_bound)))))
    have hELeU : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (hLeU (GrowthBounds.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases admissibleOfIndex _ hZLe (μ + 1) (GrowthBounds.le_E_of_le 3 (by omega)) (T.vanishingRelations2 _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨hMemSpec, fun _ h => h.2⟩
      (input_of_height_bound h0 (D2.of_dist_le2 le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (input_of_bounded_degree h0 hHeightBound)
      (T.lift hRelation3 hDegBoundE c2 finiteness_branch_of_auxiliary_results) with h | ⟨σ, q₁, s1, powAct, id⟩
    · have H2 := (degree_height_of_input h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        scale2 hContainsSL5 hTwoLeX2 (by positivity) (by push_cast at hCastLeU ⊢; nlinarith) hPhiLeU
      have hYBound : heightsBoundedBy (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨hDegreeY, hHeightY, -⟩ := degree_height_of_input h0 (iso _ _ _ _ hDegBoundE c2 finiteness_branch_of_auxiliary_results finiteness_branch_of_auxiliary_results (Sum.elim T.a T.y') T.y id _ _
        (input_of_height_bound h0 D2 hYBound (by positivity) (hLeU (GrowthBounds.up c2))) fun I hI constantLift j => T.coordinate_y_mem_ideal hI constantLift j)
      have hYEst := ratio_heights_le_two_mul h0 (x := T.y) (hDegreeY.of_dist_le2 le_rfl fun k h j => h (.inr j)) fun j => hHeightY (.inr j)
      rw [show coordinateRatio T.y = _ from ratios_eq_of_proportional (proportional_normalized hi), hEComp] at hYEst
      have hCastTowerLeU : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (hLeU (GrowthBounds.up le_rfl))
      exact fun j => (discriminant_estimates_le_bound hContainsSL5 hTwoLeX2 ((hYEst j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((iterate_bound_step g hContainsSL5 hU.le).trans (iterate_mono_count (n := 7) g (by norm_num) _)).trans (iterate_mono_count (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have hFxMem := fx _ (flagWeightsSatisfy_mono cn.2.1 hLamLeB)
      obtain ⟨p₁, c, -⟩ := S.spec.is_galois_of_algebraic_alg_closed σ hFxMem p hp.1
      obtain ⟨-, hSum8, hStep53, hConjSpec⟩ := galois_conj_mem_stepFiber G₀ S h𝒢 (fun i => s1 i.succ) hFxMem c hp mapProp
      obtain ⟨j', q', l1, hIndexSpec, exists_singleton_norm_lower_bound⟩ := hComp _ (hZLe.trans (lt_growth_self g _).le) _ _ (g2 σ (fun x u => fx x (flagWeightsSatisfy_mono u hBaseBound)) _ _ _ _ gj c powAct) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (hIndexSpec.trans ((apply_le_iterate_succ5 g (hPhiLeU.trans hU.le)).trans (iterate_mono_count g (by norm_num) _)))
        (hLamLeB.trans (iterate_mono_count (m := 0) (n := 7) g (by norm_num) _)) exists_singleton_norm_lower_bound hSum8 ((dg.map σ).of_dist_le2 le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [hConjSpec]; exact h (.inr i)) hStep53
      rw [hConjSpec] at this
      exact fun j => (logHeight_galois_invariant h0 σ _).ge.trans (this j)
  obtain ⟨j, q, hJMem, hQSpec⟩ := st p hp.1
  have dg := (degree_height_of_input h0 hInput).1
  have hb := cl (R + 1) j R p q (by omega) hJMem le_rfl hQSpec hp dg mapProp
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have hELeU : E 1 R ≤ U := ((iterate_bound_step (m := 0) g hundred_le_lam le_rfl).trans (iterate_mono_count g (by omega) _)).trans hU.ge
  have hContainsSL5 : ScaleAtLeast65536 U := (GrowthBounds.ScaleAtLeast65536.E hundred_le_lam 1).mono hELeU
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hContainsSL5
  have w := fun e (h : e ≤ U) => scale2 hContainsSL5 hTwoLeX2 (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, binaryEquiv, y, theta_mem_projective_cone, y2, hYSpec⟩ := input_of_height_bound h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (GrowthBounds.le_E_one_of_Le hundred_le_lam (Le.mono (j := 2) (Le.add (Le.pairSub hμ) (Le.mul (Le.pairSub cn.1) (Le.pairSub cn.1))))).trans hELeU)
  exact ⟨k, binaryEquiv, y, theta_mem_projective_cone, y2, (le_pow_of_le_scaled hContainsSL5 hTwoLeX2 hYSpec).trans (pow_le_pow_right₀ (by linarith) ((iterate_bound_step g hContainsSL5 hU.le).trans (iterate_le_tower_bound g (by omega))))⟩
theorem extendedDegree_of_height_bound {z : ℂ} (h : flagWeightsSatisfy R z) : extendedDegree (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem exists_galois_lift (G₀ : GeometricAndArithmeticHypotheses) (h0 : GlobalSections2) : ShimuraComponentBounds.FinitenessFromHeightBounds := by
  intro Φ S R U g hundred_le_lam hPhiGrowth cn htp hTopSpec hParamSpec μ hμ 𝒢 h𝒢 a d t ar p hp hInput2 mapProp
  classical
  obtain ⟨a1, -, t0⟩ := degree_height_of_input h0 ar
  obtain ⟨k, _, adjointPairs, hkAddTwo⟩ := a1.elim (extendedDegree_of_height_bound cn.2.1)
  have := Special2.numberField_sup_adjoin_range k hInput2
  have fin := (Special2.orbit_finite_and_card_le_finrank k _ (Special2.mem_sup_adjoin_range k (coordinateRatio (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (Special2.HasBoundedDuplicationModel k (coordinateRatio (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : extendedDegree (Sum.elim a (coordinateRatio (S.θ p))) (n * (d * R)) := ⟨_, this, (Special2.finrank_sup_adjoin_le_of_orbit_bound
    (fun L c => (G₀.f.fieldTag L c).1) k hInput2 hn.ge).trans (Nat.mul_le_mul_left n adjointPairs), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (hkAddTwo (.inl i)), Special2.mem_sup_adjoin_range k _ i]⟩
  have hLarge6 : 65536 ≤ R := hundred_le_lam
  have hb := (degree_height_of_input h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, binaryEquiv, y, theta_mem_projective_cone, y2⟩ := ar
    exact ⟨k, binaryEquiv, y, theta_mem_projective_cone.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (input_of_bounded_degree h0 dg) mapProp)).2.1
  have hContainsSL5 : ScaleAtLeast65536 U := le_trans hundred_le_lam hPhiGrowth
  have g1 := hContainsSL5.E 1
  have hLeMul3 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hContainsSL5
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 hPhiGrowth
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hOneLeN : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have hTwoLeX2 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have hYLower : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have hTwoLeY : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have hYLe : Y ≤ n * (U * (d + t + 2)) := by
    have b1 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right b1 (show 0 ≤ t + 2 by linarith)]
  have hConjInvariant : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (coordinateRatio (S.θ p') = fun i => σ (coordinateRatio (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.KernelTestBounds (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := scale2 g1 hTwoLeY (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (GrowthBounds.le_E 1 U)
    have hWidthBound := scale2 (y := Y) (e := 1) g1 hTwoLeY (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, b1, b2⟩ := hTopSpec p' m _ _ (input_of_height_bound h0 (U := E 1 U)
      ((dg.map σ).of_dist_le2 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (logHeight_galois_invariant h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact GrowthBounds.le_E_one_of_Le hContainsSL5 (Le.mono (j := 1) (Le.mul (Le.pairSub (cn.1.trans hPhiGrowth)) (Le.pairSub (cn.1.trans hPhiGrowth))))))
    refine ⟨N, b1.trans ?_, b2⟩
    rw [pow_mul, ← GrowthBounds.E_comp 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (discriminant_estimates_le_bound g1 hTwoLeY ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at hWidthBound ⊢
    have periodVector3 : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ Special2.HasBoundedDuplicationModel k (coordinateRatio (S.θ p)), ∃ p', coordinateRatio (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ StepFiber S.X S.θ 𝒢 a ∧
      ¬ F.IsOptimalAt S.X S.θ S.sp (StepFiber S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.KernelTestBounds (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.is_galois_of_algebraic_alg_closed σ (s _ (hkAddTwo (.inr ()))) p hp.1
    obtain ⟨hFirstCond, hSum8, hStep53, hFixed53⟩ := galois_conj_mem_stepFiber G₀ S h𝒢 (fun i => s _ (hkAddTwo (.inl i))) (s _ (hkAddTwo (.inr ()))) c hp mapProp
    exact ⟨p', hFixed53, hFirstCond, hSum8, hStep53, hConjInvariant σ p' hSum8.1 hFixed53⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 hCombined3 hConstraint hSpec12 using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (hContainsSL5.E 2)) (lt_of_lt_of_le (by norm_num) hContainsSL5)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    GrowthBounds.le_E_succ_of_Le hContainsSL5 (Le.mono (j := 2) (Le.mul Le.discriminant_estimates_le_bound (Le.mul (Le.pairSub le_rfl) (Le.pairSub (GrowthBounds.le_E 2 U)))))
  have hOneLePow : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := hParamSpec _ (GrowthBounds.le_E_of_le 3 hPhiGrowth) _ _ (by omega) c1 (fiber_defined_by _ _ h𝒢 (GrowthBounds.le_E_of_le 3 hPhiGrowth) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, b1, b2⟩ := hSpec12 ξ x
        exact ⟨hCombined3 ξ x, f2 ξ x, N, Nat.le_floor b1, b2⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨baseHom2, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((ratios_eq_of_proportional e).symm.trans
          (f1 baseHom2 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x baseHom2 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 baseHom2 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact hConstraint ξ (fin.mem_toFinset.1 x) j
  have hSolution := solve c0 hOneLeN (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key hYLe
  obtain ⟨N, b1, b2⟩ := hConjInvariant (RingEquiv.refl ℂ) p hp.1 rfl
  have exists_singleton_norm_lower_bound := (lt_growth_self g (E 3 U)).le
  have hLargePhi : ScaleAtLeast65536 (Φ (E 3 U)) := (hContainsSL5.E 3).mono exists_singleton_norm_lower_bound
  have hBoundE := hLargePhi.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast GrowthBounds.le_E_one_of_Le hLargePhi (Le.mono (j := 1) (Le.mul (Le.pairSub le_rfl) (Le.pairSub ((GrowthBounds.le_E 3 U).trans exists_singleton_norm_lower_bound))))
  have finiteness_branch_of_auxiliary_results : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (hYLe.trans (mul_le_mul_of_nonneg_right hSolution (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (le_pow_of_le_scaled hBoundE hTwoLeX2 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), b2⟩
  · refine ((b1.trans (pow_le_pow_left₀ (by linarith) finiteness_branch_of_auxiliary_results _)).trans ((pow_mul _ _ _).ge.trans
      (scale2 hBoundE hTwoLeX2 (by positivity) le_rfl (GrowthBounds.le_E_of_le 1 (c1.trans exists_singleton_norm_lower_bound))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) hBoundE)
  · exact (iterate_bound_step g hBoundE (iterate_bound_step g hLargePhi (apply_le_iterate_succ5 g (iterate_bound_step (m := 0) g hContainsSL5 le_rfl)))).trans (iterate_mono_count g (by norm_num) _)
end ShimuraComponentBounds.P
