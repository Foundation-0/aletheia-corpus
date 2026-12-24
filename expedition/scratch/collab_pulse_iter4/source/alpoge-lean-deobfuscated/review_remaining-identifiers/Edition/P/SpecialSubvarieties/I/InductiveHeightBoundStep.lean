/- Reading edition
Bundles the main analytic hypotheses into a structure and proves monotonicity and
cardinality bounds. It shows Galois conjugation preserves fibres and non-lift points, then
runs the induction step bounding heights by dimension.
-/

import P.SpecialSubvarieties.A.AffineWeightedSystemSpecialization
import P.SpecialSubvarieties.F.FactorialLevelDivisibility

set_option autoImplicit false

noncomputable section
namespace ZilberPink3.P
open Siegel2 MixedShimura2 Matrix Complex MvPolynomial
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le)
open MixedShimura2.Special2 (ComplexSubfield ht coordinateRatio projectiveHeight GlobalSections2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] GrowthBounds.E
variable {g r M R : ℕ}

structure PointCountHypotheses : Prop where
  G : GeometricAndArithmeticHypotheses
  l : auxiliaryForms
  rk : hLambdaR
  blockSumEmbedding : isBoundedMeasurable2
  quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility
  h0 : GlobalSections2
  good : UniformThetaBoundsAndRelations
  alg : ∀ g M, logT 9 g M → ∀ r 𝔲 (D : AsympMonotone g r M 𝔲), D.HasBoundedAnnihilatingPolynomial
  pair : ∀ g M, logT 9 g M → ∀ r (𝔮 𝔟 ambientLie : Lie (g + r)) uPrime2 (a a' : CoordinateFamily (g + r)), AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 → MixedShimura2.IsAdmissibleExtension 𝔮 a →
    a' ∈ MixedShimura2.lieLocus 𝔟 a → MixedShimura2.IsAdmissibleExtension ambientLie a' → ∀ 𝔲 (D : AsympMonotone g r M 𝔲) (D₁ : AsympMonotone g r M uPrime2), modular_uniform_below_budget g 𝔲 ≤ 𝔟 → IsRatioAlgebraic F.AlgNumbers (D.θ a) (D₁.θ a')

theorem level_bound_mono {R' : ℕ} (h : layeredSizeAtMost g r M R) (l : R ≤ R') : layeredSizeAtMost g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem size_params_mono {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} {R' : ℕ} (h : HasBoundedPresentation D R) (l : R ≤ R') : HasBoundedPresentation D R' :=
  ⟨level_bound_mono h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem level_bound_large {k : ℕ} (lv : logT k g M) (h : layeredSizeAtMost g r M R) : ScaleAtLeast65536 R ∧ M ≤ R :=
  ⟨((logT.hundred_le_lam g).E k).mono (lv.le.trans ((GrowthBounds.le_E 95 M).trans h.1)), (GrowthBounds.le_E 95 M).trans h.1⟩

theorem card_coords_le (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (PreservesUpper g r M)) := by
  have a : Le 0 R r := Le.pairSub (by omega)
  have b : Le 0 R g := Le.pairSub (by omega)
  refine Le.of_le2 (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.discriminant_estimates_le_bound).mono.mul ((Le.pairSub h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem galois_conj_preserves_fiber (G : GeometricAndArithmeticHypotheses) {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (al : D.HasBoundedAnnihilatingPolynomial) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : RankPresentation R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (seq2 M) = seq2 M) {p p' : CoordinateFamily (g + r)} (c : F.GaloisRelated (siegelBlockMatrices g r) D.θ σ p p') (m : p ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a)
    (mapProp : ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) p) : D.complexDimension2 (D.toFamily2 p') = D.complexDimension2 (D.toFamily2 p) ∧ p' ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a ∧
      ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) p' ∧ coordinateRatio (D.θ p') = fun i => σ (coordinateRatio (D.θ p) i) := by
  obtain ⟨hFirstCond, hSum8⟩ := ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨hStep53, hFixedFieldConclusion⟩ := (hSum8 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((fiber_defined_by _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).closure_subset2 subset_rfl)
  exact ⟨hFirstCond, hStep53.1 m, fun k => mapProp (hFixedFieldConclusion k), (ratios_eq_of_proportional c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem scale2 {U e : ℕ} {y X : ℝ} (hU : ScaleAtLeast65536 U) (hX : 2 ≤ X) (hyPos : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ hyPos h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem le_pow_of_le_scaled {U : ℕ} (hU : ScaleAtLeast65536 U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact discriminant_estimates_le_bound hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def heightBoundAtDim (g r M s : ℕ) : Prop := ∀ 𝔲 (D : AsympMonotone g r M 𝔲) R, HasBoundedPresentation D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), RankPresentation R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a, 0 ≤ t →
    heightsBoundedBy a t → extendedDegree (Sum.elim a (coordinateRatio (D.θ p))) d → ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) p → D.complexDimension2 (D.toFamily2 p) < s →
    heightsBoundedBy (coordinateRatio (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem heightBoundAtDim_succ (H : PointCountHypotheses) (hRelation3 : BoundedRelationPrimeExtension) (iso : LinearDescentOfTrivialTorsionFiber) (polynomial_cut_statement_holds : BoundedThetaChartEquations) (admissible_of_index : LiftedSourceBounds) (hTransfer59 : BoundedLieDecomposition) (hPairExists : BoundedLieCorrespondenceEquations) (lv : logT 9 g M) {s : ℕ}
    (ih : heightBoundAtDim g r M s) : heightBoundAtDim g r M (s + 1) := by
  intro 𝔲 D R lv2 μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg mapProp sd
  obtain ⟨hundred_le_lam, hLevelCond⟩ := level_bound_large lv lv2.1
  have hLevelSix := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M hLevelSix).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hTwoLeSum : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, GrowthBounds.E_comp]
    exact GrowthBounds.E_mono_index (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (GrowthBounds.le_E 190 _).trans_eq hb.symm
  have hTowerLeB : E 350 R ≤ b := (GrowthBounds.le_E _ _).trans l1
  have lR : R ≤ b := (GrowthBounds.le_E _ _).trans hTowerLeB
  have hLevelAtB := hundred_le_lam.mono lR
  have hLeUOfLeTower : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (GrowthBounds.le_E_of_le _ h).trans_eq hU.symm
  have hBLeU : b ≤ U := hLeUOfLeTower (GrowthBounds.le_E _ _)
  have hCastBLeU : (b : ℝ) ≤ U := Nat.cast_le.2 hBLeU
  have hDegreeBoundU := hLevelAtB.mono hBLeU
  have hTwoLeU : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hDegreeBoundU
  rcases admissible_of_index g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R lv2 μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (input_of_height_bound H.h0 (dg.of_dist_le2 le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (input_of_bounded_degree H.h0 dg) mapProp with
    h | ⟨σ, p', 𝔫, s1, s2, powAct, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hPeriod3⟩
  · refine fun i => (((degree_height_of_input H.h0 h).2.1 (.inr i)).trans (le_pow_of_le_scaled hDegreeBoundU hTwoLeSum ?_)).trans fin
    exact (scale2 hDegreeBoundU hTwoLeSum (by positivity) (by nlinarith) (hTowerLeB.trans hBLeU)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨hFirstCond, hSum8, hStep53, hAuxSpec⟩ := galois_conj_preserves_fiber H.G (al 𝔲 D) h𝒢 s1 s2 powAct hp mapProp
  have hDegreeAtPPrime : extendedDegree (Sum.elim a (coordinateRatio (D.θ p'))) d := (dg.map σ).of_dist_le2 le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [hAuxSpec]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, ambientLie, uPrime2, D₁, γ, hPPrimeMem, hGammaCond, hDeltaLe, hPointWitness, hLevelBound, hGammaRel, hMulBound⟩ := hTransfer59 g M hLevelSix r _ (level_bound_mono lv2.1 (GrowthBounds.le_E _ _)) 𝔲 𝔫 p' n1 neg_one_zpow_mul_self3 hPeriod3
  obtain ⟨q, w, hQCond, -⟩ := hPointWitness.ex p' hPPrimeMem
  obtain ⟨ν, hν, ρ, 𝒬, hRhoCond, hPolynomialInput, hPairSpec4⟩ := hPairExists g M lv r _ hLevelBound.1 𝔮 𝔟 ambientLie uPrime2 γ p' hPointWitness hPPrimeMem hGammaRel hMulBound
  rw [← hb] at hν hRhoCond hPolynomialInput
  obtain ⟨hDegreeBound, hHeightBound, -⟩ := degree_height_of_input H.h0 hPolynomialInput
  obtain ⟨powRoot, hRootPowEq⟩ := exists_root_of_pow_eq H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = Special2.seq2 M by rw [Special2.seq2]; push_cast; rfl] at powRoot hRootPowEq
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, hEmbeddingCond, hMergedInput⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = Special2.seq2 M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (Special2.seq2 M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (Special2.seq2 M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.blockSumEmbedding g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' hPPrimeMem.1).2 none
  obtain ⟨c', hc'⟩ := (off q hQCond.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.discriminant_ne_zero_of_adjoint hPPrimeMem.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.discriminant_ne_zero_of_adjoint hQCond.1)
  have nb : MixedShimura2.TorsionMatrixCompatibility 𝔟 p' := (((H.l.hMatrixInput g r).2.2 p' hPPrimeMem.1).2.2.2.1 𝔟 fun A h => hPPrimeMem.2.1 A (hPointWitness.le.1 h)).2
    ((hPPrimeMem.partner_le H.l).trans hPointWitness.le.2.1)
  have full := dim_le_inf_of_subset H.l nb ((((H.l.hMatrixInput g r).2.2 p' hPPrimeMem.1).2.2.2.2.2 𝔲 D.symm).1.left_combined_of_linear_input H.l) (hDeltaLe.subset.trans hSubLe7)
  have pos := (dim_le_inf_of_subset H.l n1 nb hDeltaLe.superset).trans (locus_dim_mono inf_le_right p')
  have hBLeSelf : Le 0 b b := Le.pairSub le_rfl
  have f1 := size_params_mono lv2 lR
  have f2 := size_params_mono hLevelBound l1
  have hFourMulBLeTower : 4 * b ≤ E 1 b := GrowthBounds.le_E_one_of_Le hLevelAtB (Le.mul Le.discriminant_estimates_le_bound hBLeSelf).mono
  have hLarge6 : 65536 ≤ b := hLevelAtB
  have n0 := f1.2.1
  have hCardBound := f2.2.1
  have hCardSumAddBLeTower : Fintype.card (PreservesUpper g r M ⊕ PreservesUpper g r M) + b ≤ E 1 b := by
    have k := card_coords_le (hLevelCond.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact GrowthBounds.le_E_one_of_Le hLevelAtB ((k.add k).add (Le.pairSub le_rfl)).mono
  let S : AuxiliaryPolynomialData g r M (E 1 b) :=
    { 𝔲 := 𝔲, uPrime2 := uPrime2, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, ambientLie := ambientLie, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (polynomial_cut_statement_holds g M hLevelSix r R lv2.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := GrowthBounds.le_E_of_le 1 ((GrowthBounds.E_mono_index (by norm_num) R).trans hTowerLeB)
        ⟨expansion_mono_bound (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      total_degree_aeval_le_sq := fun T h => ⟨(((H.quadratic_limit_of_bounded_defect g r M _ _ go 𝔲 D).2.1 F.AlgNumbers).2.2 T h).2.2.1 inferInstance,
        (((H.quadratic_limit_of_bounded_defect g r M _ _ go uPrime2 D₁).2.1 F.AlgNumbers).2.2 T h).2.2.1 inferInstance⟩
      valuation_condition_algebraic_iff := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' hPointWitness x y z 𝔲 D D₁ hGammaCond
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := hPointWitness, hu := hGammaCond, hp := hPPrimeMem, hq := hQCond, rel2 := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨expansion_mono_bound (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      base16 := hRhoCond, pair := hPairSpec4
      alg := hMergedInput (· ∈ F.AlgNumbers) (fun j => dg.curve_valuation_ratio_cases (.inl j)) hDegreeBound.curve_valuation_ratio_cases (powRoot.curve_valuation_ratio_cases ())
      seq2 := hEmbeddingCond, mem := hSum8, mapProp := hStep53, ne := ⟨hc, hc', hi, hi'⟩ }
  have hTowerDegreeBound := hLevelAtB.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hCardSumFinLeTower : ∀ n ≤ b, Fintype.card ((PreservesUpper g r M ⊕ PreservesUpper g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : extendedDegree (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((hDegreeAtPPrime.elim hDegreeBound).elim powRoot).of_dist_le2 le_rfl fun k h => by
    rintro (j | j)
    exacts [hMergedInput (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have hTowerCompEq : E 4 (E 1 b) = E 5 b := GrowthBounds.E_comp 4 1 b
  have D2 : extendedDegree (Sum.elim a' S.y') (U * d) := (degree_height_of_input H.h0 (iso _ _ _ _ hTowerDegreeBound c1 (hCardSumFinLeTower _ hCardBound)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (input_of_bounded_degree H.h0 D1)
    fun I hI constantLift j => S.coordinate_y_prime_mem_ideal (fun j => D1.curve_valuation_ratio_cases (.inr j)) hI constantLift j)).1.of_dist_le2 (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := hLeUOfLeTower (GrowthBounds.le_E_succ_of_Le hLevelAtB (Le.mono (j := 5) (Le.mul (Le.pairSub le_rfl)
        (Le.mul (Le.pairSub (GrowthBounds.le_E 5 b)) (Le.mul Le.discriminant_estimates_le_bound (Le.pow (Le.pairSub (GrowthBounds.le_E_of_le 5 (hLevelCond.trans lR))) Le.discriminant_estimates_le_bound))))))
      rw [hTowerCompEq]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : heightsBoundedBy a' (t + U) := hMergedInput (logHeight2 · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (hHeightBound j).trans (by linarith)) (by rw [hRootPowEq]; linarith)
  have H2 := ih uPrime2 D₁ (E 3 (E 1 b)) (size_params_mono f2 (GrowthBounds.le_E_of_le 3 (GrowthBounds.le_E 1 b))) m' (GrowthBounds.le_E_of_le 3 (by omega)) (S.vanishingRelations2 _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨hQCond.1, fun _ h => h.2⟩ (by linarith) H1 (D2.of_dist_le2 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (ratios_eq_of_proportional (proportional_normalized hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift hRelation3 hTowerDegreeBound c2 (hCardSumFinLeTower _ n0)) (by
      have m1 := (H.l.indepBound g r _ _ _ _ _ _ _ hPointWitness hGammaCond hPPrimeMem w hQCond).1
      have hSizeBoundD := AsympMonotone.fiber_dim_add_finrank_eq H.l (al 𝔲 D) hPPrimeMem.1
      have hSizeBoundDOne := AsympMonotone.fiber_dim_add_finrank_eq H.l (al uPrime2 D₁) hQCond.1
      omega)
  have hHeightMerged : heightsBoundedBy (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (scale2 hDegreeBoundU hTwoLeSum (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (scale2 hDegreeBoundU hTwoLeSum (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, GrowthBounds.E_comp 3]
      exact GrowthBounds.E_mono _ (GrowthBounds.E_mono_index (by norm_num) b)
  obtain ⟨hDegreeSum, hHeightSum, -⟩ := degree_height_of_input H.h0 (iso _ _ _ _ hTowerDegreeBound c2 (hCardSumFinLeTower _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (input_of_height_bound H.h0 D2 hHeightMerged (by positivity) (hLeUOfLeTower (GrowthBounds.up c2))) fun I hI constantLift j => S.coordinate_y_mem_ideal hI constantLift j)
  have hHeightY := ratio_heights_le_two_mul H.h0 (x := S.y) (hDegreeSum.of_dist_le2 le_rfl fun k h j => h (.inr j)) fun j => hHeightSum (.inr j)
  rw [show coordinateRatio S.y = _ from (ratios_eq_of_proportional (proportional_normalized hi)).trans hAuxSpec, hTowerCompEq] at hHeightY
  have hCastTowerLeU : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (hLeUOfLeTower (GrowthBounds.up le_rfl))
  exact fun j => ((logHeight_galois_invariant H.h0 σ _).ge.trans (discriminant_estimates_le_bound hDegreeBoundU hTwoLeSum ((hHeightY j).trans (by gcongr)))).trans fin

end ZilberPink3.P
