/- Reading edition
Shows the generated field degree constant is at most three and gives Ackermann-level
explicit bounds for transferring bounded integer relations from complex values to generic
points.
-/

import P.SpecialPoints.A.AckermannTowerComparisons
import P.PureShimura.G.GeneratedFieldDegree
import P.PureShimura.S.SchemeClassFromZeroBound
import P.Siegel.H.HeightAlternativeAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
def generatedFieldSchedule {D : Datum2} (C : D.ThetaFamilyData) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds2.Setup6.rowSchedule fun h : GeneratedFieldDegreeBound ∧ zFamily C ζ ∧ kernelLevelBound C => h.1 D C ζ h.2.1 m n h.2.2
theorem generated_field_schedule_le_three (theta_values_galois_transform : GaloisConjugationStatement) (aut : Siegel2.F.domainAutomorphismProperties) (D : Datum2) (C : D.ThetaFamilyData) (ζ : ℂ) (z : zFamily C ζ) (m n : ℕ) : ∃ c ≤ 3, generatedFieldSchedule C ζ m n c := ⟨3, le_rfl, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G basisData hTwoLeX2 ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, hPSpec⟩, e⟩ := exists_root_of_pow_eq ok
    obtain ⟨q, cartanForm_map_one, complement_mul_add, theta_structure_properties, hQConclusion⟩ := monic_rescaled_root p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast basisData.le
    have hYBound := bound_combine (Y := Y) hTwoLeX2
    refine ((everyAtom.denominator_clearing_bound3 _ L T basisData.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q cartanForm_map_one theta_structure_properties fun k h => ?_).mono (by omega) ?_
    · rw [hQConclusion k h]
      refine ((hMulEvalBound basisData (I.u j) (hPSpec k)).mul (((diagonalEqualizer.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (complement_mul_add.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two hYBound
  have al : Algebra.IsAlgebraic (baseKernel T) L := basisData.basis.isAlgebraic_field
  have hBasisSpec := left_independent_input_proof basisData.basis
  have hFiniteRangeUnion := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (baseKernel T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (baseKernel T) := by
    rw [IntermediateField.adjoin_adjoin_left, BoundedRepresentation.K, ← Set.union_assoc]
  have hFiniteDimE : FiniteDimensional (baseKernel T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have hFiniteDimK : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := Siegel2.FrobeniusInputs.finrank_le_card_of_embedding_labels (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.slotDegree (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := Siegel2.FrobeniusInputs.exists_complex_aut_extending aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using galois_acts_on_theta_by_group theta_values_galois_transform z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (baseKernel T) E K, (Module.finrank_mul_finrank (baseKernel T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul basisData.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩
end PureShimura2.H.U
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds2.A
variable {D : Datum2} (C : D.ThetaFamilyData) {ζ : ℂ}
theorem tower_of_complexity {level18 : ℕ} (hCore16 : PureShimuraBounds2.ScaleAtLeast65536 level18) (r : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer) (m : ℕ) (b1 : m ≤ level18) (b2 : C.r 3 ≤ level18) : ∃ c ≤ PureShimuraBounds2.A 3 level18,
    ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : BoundedIndexData C m), ImportedModel S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, q, H⟩ := PureShimuraBounds2.H.ofE (r m level18 hCore16 b1)
  refine ⟨(C.r 3 + 1) * c, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply PureShimuraBounds2.Setup6.toPoint2 hCore16,
    fun σ _ L _ _ _ S X Z T ξ ev N I h hSpec hDataZ => ?_⟩
  obtain ⟨Y, hRadiusSuccLeY, y2, hYPowLeZ⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self hSpec).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ hDataZ⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 hYPowLeZ
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, HasPermutationExpansion f D B → HasPermutationExpansion f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).sub2 (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := HasPermutationExpansion.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (Siegel2.uniformHeightOrSubspace.I.boundedPoly_prod Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).sub2 (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).sub2 (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (Siegel2.uniformHeightOrSubspace.I.boundedPoly_prod Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)
theorem small_or_valuation_bound {level18 : ℕ} (hCore16 : PureShimuraBounds2.ScaleAtLeast65536 level18) (hPrimary : ExplicitSmallValuationElement) (hST : vanishingCriterion) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (hDistAux3 : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound) (powAct : ExtendAutomorphismMatchingValuation) (theta_values_galois_transform : GaloisConjugationStatement)
    (aut : Siegel2.F.domainAutomorphismProperties) (z : zFamily C ζ) (m₀ m c₁ n : ℕ) (exists_injective_family_of_distinct_fibers : m₀ ≤ level18) (b1 : m ≤ level18) (b2 : c₁ ≤ level18) (first_index_card_le_two_pow_T : n ≤ level18)
    (hCanonical : ∃ c ≤ PureShimuraBounds2.A 260 level18, PureShimuraBounds2.H.pointRepresentationConst C ζ m n c) (scaleChain : ∃ c ≤ level18, PureShimuraBounds2.H.thetaLevelConst C ζ m₀ c) : ∃ c ≤ PureShimuraBounds2.A 261 level18,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : BoundedIndexData C m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, GaussianFiltrationData I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    isValuationSeparated I ζ m₀ c₁ P x y v 𝒬 w → Small2 D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, complement_mul_add, hCanonical⟩ := hCanonical
  obtain ⟨hSub, theta_structure_properties, hH⟩ := generated_field_schedule_le_three theta_values_galois_transform aut D C ζ z m n
  obtain ⟨widthFactor, hWidthBound, hPrimary⟩ := PureShimuraBounds2.H.ofE (hPrimary n level18 hCore16 first_index_card_le_two_pow_T)
  obtain ⟨hPowerLower, hScaleSpec, scaleChain⟩ := scaleChain
  obtain ⟨polyBound, hPolyBound, h7⟩ := GrowthBounds.PolyBoundedBy.ex <| (((GrowthBounds.PolyBoundedBy.id2.add (GrowthBounds.PolyBoundedBy.id2.pow hPowerLower)).pow c₁).add (GrowthBounds.PolyBoundedBy.id2.pow hPowerLower)).add
    ((GrowthBounds.PolyBoundedBy.const m).add ((GrowthBounds.PolyBoundedBy.const 2).mul ((GrowthBounds.PolyBoundedBy.const m₀).mul (GrowthBounds.PolyBoundedBy.id2.pow hPowerLower))))
  obtain ⟨c, q, hc⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 261) (PureShimuraBounds2.H.ofE (explicit_cost_le_pow_of_bounded_params n c2 (hSub + 1) 3 widthFactor polyBound (PureShimuraBounds2.A 260 level18) (PureShimuraBounds2.Setup6.hundred_le_lam hCore16) (PureShimuraBounds2.Setup6.standardProductBasis first_index_card_le_two_pow_T) complement_mul_add (PureShimuraBounds2.Setup6.constantLift hCore16 (by omega))
    (PureShimuraBounds2.Setup6.constantLift hCore16 (by decide)) (PureShimuraBounds2.Setup6.up hWidthBound) (by
      subst hPolyBound
      exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd hDataZ hz hUniform12 hpr hk hN₀ pulledComponent rel hQ => ?_⟩
  clear q complement_mul_add theta_structure_properties hWidthBound hScaleSpec hPolyBound exists_injective_family_of_distinct_fibers b1 b2 first_index_card_le_two_pow_T
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I x _ X Z T ξ ev N U N₀ v (degreeBound23 n c2 X) hd (hXPowLe.trans hDataZ) hUniform12 hpr hN₀ with h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (small_mono31 h (by exact_mod_cast hXPowLe))
  right
  have hXLeScale : X ≤ hFixQ n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, hLevelLower, hLevelUpper, hLevelCondition, ⟨Λ⟩⟩ := scaleChain (hFixQ n c2 X) levelPowerOperator (hTwoLeX2.trans hXLeScale) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (hTwoLeX2.trans hXLeScale)
  replace hc := fun N => hc X hTwoLeX2 _ N le_rfl
  beta_reduce at h7
  generalize hFixQ n c2 X ^ hPowerLower = Y at hLevelUpper Λ h7
  generalize hFixQ n c2 X ^ polyBound = b at h7 hc
  obtain ⟨G, hG2, O, hd', ok, hto, sep, hValuation, hex, hB⟩ := hl m₀ l Y Λ lp hLevelCondition (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ hFixQ n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z hG2 N m₀ l Y Λ G hd'.mod hTwoLeX2 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have hFinrankPos : 0 < Module.finrank (baseKernel T) (G.K T ξ) := Module.finrank_pos
  have hAddPowPos : 0 < (X + b) ^ (hSub + 1) := pow_pos (by omega) _
  have hAddLePow : X + b ≤ (X + b) ^ (hSub + 1) := Nat.le_self_pow (by omega) _
  have hAddPowLe : (X + Y) ^ hSub ≤ (X + b) ^ (hSub + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (baseKernel T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have hSubsetAdjoin := IntermediateField.subset_adjoin (baseKernel T) (E := L)
  obtain ⟨ψ, hPsiAux, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (hSub + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (hSubsetAdjoin _ ⟨.inl i, rfl⟩), (un _ Y _).1 (hSubsetAdjoin _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (hSubsetAdjoin _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (hSubsetAdjoin _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (hSubsetAdjoin _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (hSubsetAdjoin _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono hAddPowLe (pow_le_pow_right₀ one_le_two hAddPowLe)) hIndexJ hJBound12 sep hValuation sat (weighted_count_lt_power hFinrankPos hAddPowPos hBc)
  clear hc hAddLePow hAddPowLe
  have hPsiLeFinrank : indexWeight T (ψ : L) ≤ Module.finrank (baseKernel T) (G.K T ξ) := filtrationScore_le_genericInner _ ψ
  generalize Module.finrank (baseKernel T) (G.K T ξ) = N₁ at hF hFinrankPos hψ hPsiBound hPsiLeFinrank
  generalize (X + b) ^ (hSub + 1) = W at hF hAddPowPos hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n widthFactor X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold fF2 at hF
  have hDPos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound hDPos
  generalize evenLinearForm n widthFactor X W N₁ = E at hF hψ
  have x0 : val hG2 (ψ : L) ≠ 0 := fun e => hPsiAux (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ hG2 ψ D E N₁ Z hd'.mod.indep hψ hPsiLeFinrank (by omega) (by omega) e))
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hDiscBounds m _ L _ X Z T ξ hG2 N ψ D _ hd'.mod hOneLeTwoPow hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have main := hDistAux3 k (Fin m) y (y I.z) (val hG2 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le hOneLeTwoPow (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, hFilter⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, hyMem11, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp hyMem11
      have hPrimeAux := valuation_natCast_eq_one6 O' (by simpa using (valuation_comap_lt_one_iff _ O' _).1 wp) pp fun h : p ∣ N => hFilter (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := exists_finite_extension2 powAct hd'.mod ok hto hPrimeAux (fun f a => rel f (a.mono pulledComponent (pow_le_pow_right₀ one_le_two pulledComponent))) _
        (hM p hp (fun h => hFilter (h.mul_left _)) O' e)
      refine hSubspace m n L _ X Z T ξ hG2 N I.z Q F O O' ψ _ hd'.mod hT (le (hSubsetAdjoin _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 hValuation hPrimeAux hyMem11
        fun σ h1 h2 => hPsiBound _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [intPolyEval] using (over_galois_translate hValuation σ (MvPolynomial.X i)).1)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogPowProductLe : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left hLogPowProductLe (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := le_div_add_of_mul_le (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) hDPos)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_primes_le_log2 (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have mulVec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow2 (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have hTotalLeXPow : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith
theorem classification_of_local_bounds : PureShimuraBounds2.H.AuxReduction := by
  intro h2 hPrimary hST hStructure hSubspace hDiscBounds hDistAux3 powAct theta_values_galois_transform aut hCanonical D K ζ level18 m₀ m c₁ matrixCentralizer exists_injective_family_of_distinct_fibers b1 b2 scaleChain
  have hCore16 := matrixCentralizer.hDist7.hundred_le_lam
  choose! cn hC hCoverResult using fun n (h : n < m) => small_or_valuation_bound K hCore16 hPrimary hST hSubspace hDiscBounds hDistAux3 powAct theta_values_galois_transform aut matrixCentralizer.seq2 m₀ m c₁ n exists_injective_family_of_distinct_fibers b1 b2 (h.le.trans b1)
    (hCanonical D K ζ level18 m n matrixCentralizer b1 (h.le.trans b1)) scaleChain
  obtain ⟨c1, cartanForm_map_one, hR⟩ := tower_of_complexity K hCore16 hStructure m b1 (le_self_add.trans matrixCentralizer.matrixCentralizer.2.1)
  obtain ⟨C, q, hC1LeC, hC⟩ : ∃ C ≤ PureShimuraBounds2.A 261 level18, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PureShimuraBounds2.Setup6.up cartanForm_map_one, hC⟩
  obtain ⟨C', q', h2⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 266) (PureShimuraBounds2.H.ofE (h2 m C _ (PureShimuraBounds2.Setup6.hundred_le_lam hCore16) (PureShimuraBounds2.Setup6.standardProductBasis b1) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply PureShimuraBounds2.Setup6.toPoint2 hCore16,
    fun I x k _ y U N P v 𝒬 w hat his hz hUniform12 hpr hPSpec2 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) hPSpec2 with ⟨G, Q, hG7, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, pulledComponent, DomainOrbitGeometry, mod, hUnitCancel⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have hNatAbsGPos : 0 < G.natAbs := Int.natAbs_pos.2 hG7
    have s1 := sum_log_primes_le_log2 𝒬 hNatAbsGPos fun p hp => by
      obtain ⟨pp, wp, hyMem11, wz⟩ := hQ.1 p hp
      generalize w p = w at wp hyMem11 wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_natCast_eq_one6 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aeval_mem w hyMem11 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_le_two_pow2 (a := P ^ C') hNatAbsGPos (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mulVec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have hTwoLeX2 : 2 ≤ X := hPSpec2.trans pulledComponent
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left DomainOrbitGeometry _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod hTwoLeX2 (up _ hC1LeC)
  rcases hCoverResult n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨hTwoLeX2, mod, hUnitCancel, hat, r2 (bounded_type_map_mono (algebraMap k ℂ) his pulledComponent)⟩
    (up _ (hC n nm)) hz hUniform12 hpr (hk.trans pulledComponent) (hN.trans (Nat.pow_le_pow_right two_pos pulledComponent)) pulledComponent r1 hQ with h | h
  · exact .inl (small_mono31 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 pulledComponent)) top))
end PureShimura2.H.U
