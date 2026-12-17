/- Reading edition
Combines tower data with explicit constants to cover prime sets with small theta
valuations by approximation data, and derives the connected family arithmetic statement
from the other prime family inputs.
-/

import P.SpecialPoints.A.AlgebraicPointsAndHeightTransfer
import P.PureShimura.T.TowerSegmentOutputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField PureShimura2.H.HeightBoundedAlgebraics Classical
open PureShimuraBounds2.EffectiveResidueSeparation (Condition Place2 residueSeparationBound tower_bound_of_le nine_le_of_large integral_generator integral_zero2 exists_common_annihilator_family le_ack_iterate2 A_comp_eq_add)
open GrowthBounds (le_E E_comp E_mono E_mono_index)
attribute [local irreducible] GrowthBounds.E
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ : ℕ}

section
variable (loc : PureShimuraBounds2.EffectiveResidueSeparation.LocalLogApproximationAndSeparation) (hB : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension) (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) (G : ControlAssignment (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (hPos13 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ integralHull G.x) (hbStep : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ p₀))
  (E : RefinementWitness (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : GrowthBounds.ScaleAtLeast65536 X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : residueSeparationBound C ζ m₀ X)
include loc hB hH z isActiveSlot hPos13 e0 hΨ hbStep x0 n₀ hj E hX sz fr
theorem segment_outputs_of_tower {c : ℕ} (hcEq9 : c = GrowthBounds.E 9 X) (t : Fin G.n → G.K) (scaleChain : ∀ ψ ∈ Ψ, Condition t (N * ψ) X) : ∀ a, IsAdaptedTower Ψ N e a t → ∀ y (k : ComplexSubfield) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : integralClosureSubring G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → IsSubalgebraAdmissible D U y → D.IsCellProjection U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : ComplexSubfield) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, IsGoodPrime (C.𝒯 3) (embed2 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → SegmentOutputs (approxClosure C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  intro a tow y k _ η U N₀ v s pt g d A A' B hy hDecay5 hUniform12 hpr n0 hp h0 hb hd hAPos6 hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 isActiveSlot hPos13 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨hbStep o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr scaleChain
  rw [← hcEq9] at hL
  clear hcEq9 sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp hPiOne pivotElem mem isGood ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (embed2 (C.θ 3) c₀ y) := fun o => by
    rw [val_mul52 pt (natCast_mem _ _) (G.mem_adjoin o), val_natCast2, hp]
  obtain ⟨T, hT, hModelSpec⟩ := (C.base 3 three_pos dvd_rfl).1.model.ratIndicator y hy
  replace hModelSpec : ∀ c ∈ T, embed2 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 hModelSpec c h) n0
  have hScaledXiMem : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (hbStep _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (hModelSpec c h) ((vb (some c)).symm.trans (by rw [q, val_zero2]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, hExponentSpec⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (hScaledXiMem c b), vb, map_mul, hPiOne p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((isGood p₁ h₁ T hT).trans_lt (pivotElem p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (hScaledXiMem c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, hScaledXiMem c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, hRootSpec, rk⟩ := exists_field_containing_roots k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [intPolyEval, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using hRootSpec ()
  have hWNeZero : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have hPiValEqW : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have hCastFXi : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (embed2 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have hCastProdFXi : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, embed2 (C.θ 3) c₀ y c := fun T => by simp [hCastFXi]
  obtain ⟨H, hHEq⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hHEq]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [hHEq, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have hLogHeightPowLe : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := logHeight_prod_le2 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine SegmentOutputs.of_split_by_predicate (IsDeepAtPrime k' w A') (by positivity) le_rfl (fun s h => sum_log_le2 hB hAPos6 (hHEq ▸ hz) hWNeZero s fun p b => (h p b).2) fun s' _ h => .one2 ?_
  obtain ⟨y', yz, hYSpec, hYData, hYEq, -, hYLeft, hYRight, hImportedBound⟩ := exists_slot_assignment E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : FieldInequalityAt (slotIndices E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [hYSpec, hCastFXi]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [hYEq, hCastFXi]; rfl⟩⟩
  obtain ⟨σ, hSigmaEval⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, hYRight]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have hScaledHNonneg := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨slotIndices E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (log_height_tuple_le hH (hImportedBound (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (logHeight_div_le_add _ _).trans (by linarith [hLogHeightPowLe S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(logHeight_div_le_add _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (logHeight_div_le_add _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), hLogHeightPowLe (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P hP2 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [hYEq, yz, hYLeft, if_pos h, mul_div_cancel₀ _ hWNeZero]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      hUniform12 hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [hSigmaEval _ (i₁ (tow.2.1 i)), yz, hYRight, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ hWNeZero)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [hHEq]; push_cast; ring
  · simp only [hYData, hYEq, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 hModelSpec ((hCastProdFXi T).symm.trans (congrArg Subtype.val q))
  · have := val_aeval6 pt (fun ψ : ↥(insert 0 Ψ) => rational_hull_of_integral (hΨ _ ψ.2)) F
    rw [q, val_zero2] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (hSigmaEval _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [hSigmaEval _ (hbStep o), hf _ (.inl (hbStep o)), vb]
    cases o <;> simp [hYSpec, hYEq, hCastFXi]
  obtain ⟨b, nb⟩ := h p b
  have wp := (valuation_comap_lt_one_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have hWidthBound := (hPiValEqW p b).ge.trans_lt (pivotElem p b)
  have hValFEqPow : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, hPiValEqW p b]
  obtain ⟨ϖ, -, hMultiplierCondition, hMax2, hValuationSpec6⟩ := exists_uniformizer8 _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := hValuationSpec6 w (((O p).valuation_le_one_iff _).1 hWidthBound.le) hWNeZero
  refine ⟨pp p b, wp, hImportedBound (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 hWidthBound.le)
    (hCastFXi none ▸ Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring _ z.1) (fun _ => ?_) (fun _ c => hCastFXi (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [hSigmaEval _ (i₁ q), yz, ← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow]; exact hValFEqPow ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((valuation_comap_lt_one_iff _ _ _).2 hWidthBound).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨hWNeZero, pp p b, _, ϖ, wp, hMultiplierCondition,
      hi.trans_le (pow_le_pow_right_of_le_one' hMultiplierCondition.le (by omega))⟩, hMultiplierCondition, hMax2, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, hCastProdFXi, IntermediateField.coe_pow, map_div₀, map_pow, hExponentSpec p b, hPiValEqW p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, hCastProdFXi, map_div₀]
      exact div_le_one_of_le₀ ((isGood p b T q).trans_eq (hPiValEqW p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, val_zero2, map_zero]; exact zero_le
    · exact (hValFEqPow _ q).trans_le (pow_le_one' hWidthBound.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, hValFEqPow _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

theorem exists_segment_outputs (algRoot : PureShimuraBounds2.EffectiveResidueSeparation.boundedInertiaAndExtension) (al : PureShimuraBounds2.flagWeightsSatisfy X ζ) (hMLeX2 : m ≤ X) (hBlock6 : ∀ ψ ∈ insert 0 Ψ, Condition G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, IsAdaptedTower Ψ N e a t ∧ ∀ ψ ∈ Ψ, Condition t (N * ψ) X) : ∃ c ≤ GrowthBounds.E 12 X, ∀ y (k : ComplexSubfield) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : integralClosureSubring G.x →+* ℂ),
    C.Support2 k y → C.HasIntegralHeightBound k y η → IsSubalgebraAdmissible D U y → D.IsCellProjection U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (embed2 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, embed2 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) < 1) →
    SegmentOutputs (approxClosure C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = GrowthBounds.E 9 X := ⟨_, rfl⟩
  have hMain := segment_outputs_of_tower loc hB hH z isActiveSlot G hPos13 e0 hΨ hbStep x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, hASpec⟩ := algRoot ζ X hX z.1 al
  have hGPos := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have hFMemAndBound : ∀ b : F, b.1 ∈ integralClosureSubring G.x ∧ Condition G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨rational_hull_of_integral (hΨ _ h), hBlock6 _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.mem_adjoin o, integral_generator hX o⟩
  obtain ⟨M, M0, hSqLeCube, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, Condition G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (hFMemAndBound b).2⟩
  obtain ⟨q, hq, hQBound⟩ := exists_common_annihilator_family hX cF hM
  have hEOneLeCOne : GrowthBounds.E 1 X ≤ c₁ := e₁ ▸ E_mono_index (by omega) X
  generalize GrowthBounds.E 1 X = Y at hq hEOneLeCOne
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨c, hcBound, hc⟩ : ∃ c, c + c₁ ≤ GrowthBounds.E 12 X ∧ ∀ P, 2 ≤ P → (fun d => (fun A => m * ((C.r 3 + 1) * (A + 1) * (d * A * g)) + d * A +
      (C.r 3 + 1) * A + hAInvariant (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (hAInvariant Ψ.card (d * g) P))
        (P * a * Y ^ Fintype.card F) ≤ P ^ c := by
    have hXLeCOne : X ≤ c₁ := e₁ ▸ le_E 9 X
    have h₁ := hX.mono hXLeCOne
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ E_mono_index (by omega) X)
    have hWidthBound : Y ^ Fintype.card F ≤ GrowthBounds.E 1 c₁ := tower_bound_of_le h₁
    have hgLe : g ≤ GrowthBounds.E 1 c₁ := by rw [hg]; exact tower_bound_of_le h₁
    have hCOneAddLeEOne : c₁ + (M * G.M + 1) ≤ GrowthBounds.E 1 c₁ := tower_bound_of_le h₁
    have hW := h₁.E 1
    have hCOneLeIteratedE := (le_E 1 c₁).trans (le_E 1 _)
    have hIteratedEAddLe : GrowthBounds.E 1 (GrowthBounds.E 1 c₁) + c₁ ≤ GrowthBounds.E 12 X := le_trans (tower_bound_of_le (hW.E 1)) (by rw [e₁, E_comp, E_comp, E_comp])
    generalize GrowthBounds.E 1 c₁ = W at hWidthBound hgLe hCOneAddLeEOne hIteratedEAddLe hW
    have hWAux := nine_le_of_large hW
    have pd := ((Place2.id2 (X := W)).mul (.const a)).mul (.const (Y ^ Fintype.card F))
    have hRankDiv := fun {j j' n d} (n' : Place2 j W n) (d' : Place2 j' W d) => show Place2 _ W (fun P => hAInvariant (n P) (d P) P) from
      (((Place2.const 2).mul .id2).mul (n'.mul d')).add (.const 1)
    have hRankMul := hRankDiv (.const Ψ.card) (pd.mul (.const g))
    have pr := Place2.const (X := W) (C.r 3 + 1)
    exact ⟨_, hIteratedEAddLe, ((((((Place2.const m).mul ((pr.mul (hRankMul.add (.const 1))).mul ((pd.mul hRankMul).mul (.const g)))).add (pd.mul hRankMul)).add
      (pr.mul hRankMul)).add (hRankDiv (hRankMul.pow Ψ.card) ((pd.mul hRankMul).mul (.const g)))).add ((hRankMul.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, hcBound, fun y k η U N₀ v P s pt hBounds2 hs hUniform12 hpr BinaryPolynomial2 hk n0 hp h0 hQ => ?_⟩
  clear hcBound e₁ sz
  replace hc := (hc P BinaryPolynomial2).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := hBounds2.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have hDecay5 := hs.1
  have hComplexMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace hQBound : ∀ b : F, q.eval₂ (intPolyEval fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := SpecializationSeparation.val_eval2_eq_zero pt G.mem_adjoin (mul_mem (natCast_mem _ M) (hFMemAndBound b).1) (hQBound b)
    rwa [funext hp, val_mul52 pt (natCast_mem _ M) (hFMemAndBound b).1, val_natCast2] at this
  obtain ⟨k₀, _, l₀, hNoneCase, r₀⟩ := hASpec k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := exists_field_containing_roots k₀ hq.1 (Option.forall.2 ⟨hNoneCase, fun c => l₀ (hBounds2.2.2.2 c c₀)⟩) hQBound
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, hTCondition, t0, t1, t2⟩ := exists_integral_monic_minpoly_lift hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : ComplexSubfield) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ hComplexMNeZero] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, hURelation⟩ := hRoot5 hq (hDecay5.trans l) t0 (hQBound ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have hMIntegralBound : IsBoundedIntegral2 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) hDecay5, mul_nonneg M.cast_nonneg hDecay5]
    exact ⟨i, fun k' _ le x e => height_bound4 x (mul_mem (pow_mem (le (l₁ (l₀ hTCondition))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) hComplexMNeZero)
      ((u1.mul hMIntegralBound).mono u4) (by rw [e, mul_assoc]; exact hURelation.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have hFNeZero : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have hCardDegreeEstimate := cellsFromWires (n := Ψ.card) (d := d * g) hDecay5 BinaryPolynomial2 (A := hAInvariant _ _ P) rfl
  have hAPos6 : 0 < hAInvariant Ψ.card (d * g) P := Nat.succ_pos _
  generalize hAInvariant Ψ.card (d * g) P = A at hc hCardDegreeEstimate hAPos6
  have hPowDegreeEstimate := cellsFromWires (n := A ^ Ψ.card) (d := d * A * g) hDecay5 BinaryPolynomial2 (A := hAInvariant _ _ P) rfl
  have A1 : 0 < hAInvariant (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize hAInvariant (A ^ Ψ.card) (d * A * g) P = A' at hc hPowDegreeEstimate A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (SegmentOutputs.of_split_by_predicate (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => sum_log_prime_divisors_le (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    SegmentOutputs.of_split_by_predicate (fun p => ∃ ψ, IsDeepAtPrime k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (log_sum_le_sum_bounds (fun ψ => IsDeepAtPrime k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => sum_log_le2 hB hAPos6
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (hFNeZero ψ)).trans (by simpa using hCardDegreeEstimate)) fun s₂ _ h₂ => (SegmentOutputs.union_uniform (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => IsGoodPrime (C.𝒯 3) (embed2 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using hPowDegreeEstimate)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, isGood⟩ := hQ p b
    have wp := (valuation_comap_lt_one_iff (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, pivotElem, hMax2, hValuationSpec6⟩ := exists_uniformizer8 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => hValuationSpec6 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (mem_integral_hull_iff.1 (mem_integral_hull_iff_integral.2 ⟨q, hq.1, hQBound ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring O z.1, mem⟩))
      rwa [map_mul, valuation_natCast_eq_one6 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (hFNeZero ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, hFNeZero ψ, pp, _, π, wp, pivotElem, (hj ψ).trans_le (pow_le_pow_right_of_le_one' pivotElem.le c)⟩⟩,
      pp, O, π, vp, valuation_natCast_eq_one6 O vp pp fun h => nd (h.mul_left _), (valuation_comap_lt_one_iff _ O π).1 pivotElem, mem, fun T h => (comap_valuation_le_iff14 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (hBounds2.2.2.2 c c₀))⟩ π).1 (hMax2 _ ((valuation_comap_lt_one_iff _ O _).2 (isGood T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, htSpec, scaleChain⟩ := tow (ex a)
    exact (hMain t scaleChain _ htSpec y k₁ η U N₀ v s pt g _ A A' B hBounds2.1 hDecay5 hUniform12 hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono hDecay5 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.PureShimuraBounds2.EffectiveResidueSeparation.otherPrimeFamily_holds : PureShimuraBounds2.EffectiveResidueSeparation.otherPrimeFamilyFromInputs := by
  intro hBase _ _ importedHeightGapProof mono algRoot free loc hB hH D C ζ z m₀ R hRAux hRSpec isActiveSlot
  have fr := free D C ζ z m₀ R hRAux hRSpec
  have hRLeAThree := le_ack_iterate2 3 R
  have hAThreeCompLeANine : PureShimuraBounds2.A 3 (PureShimuraBounds2.A 3 R) ≤ PureShimuraBounds2.A 9 R := (le_ack_iterate2 3 _).trans_eq (by rw [A_comp_eq_add, A_comp_eq_add])
  generalize PureShimuraBounds2.A 3 R = R₁ at fr hRLeAThree hAThreeCompLeANine
  have h₁ : GrowthBounds.ScaleAtLeast65536 R₁ := le_trans hRAux.1 hRLeAThree
  have rR := hRAux.2.1.trans hRLeAThree
  obtain ⟨Y, hYEq2⟩ : ∃ Y, Y = GrowthBounds.E (20 * R₁ + 20) (GrowthBounds.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have hROneLeY : R₁ ≤ Y := hYEq2 ▸ (le_E _ _).trans (le_E _ _)
  have hY := h₁.mono hROneLeY
  have top : GrowthBounds.E 15 Y ≤ PureShimuraBounds2.A 9 R := le_trans (by rw [hYEq2, E_comp, E_comp]; exact hBase _ R₁ h₁ (tower_bound_of_le h₁)) hAThreeCompLeANine
  obtain ⟨m, em⟩ : ∃ m, m = GrowthBounds.E 1 Y := ⟨_, rfl⟩
  have hYLeM : Y ≤ m := em ▸ le_E 1 Y
  have hm := hY.mono hYLeM
  obtain ⟨c, hcEq9⟩ : ∃ c, c = GrowthBounds.E 12 m := ⟨_, rfl⟩
  have hMLeC : m ≤ c := hcEq9 ▸ le_E 12 m
  obtain ⟨d, hDAddCLeANine, hd⟩ : ∃ d, d + c ≤ PureShimuraBounds2.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := le_E 1 c
    exact ⟨GrowthBounds.E 1 c, le_trans (tower_bound_of_le ((hm.mono hMLeC).E 1)) (le_trans (by rw [hcEq9, em, E_comp, E_comp, E_comp]) top),
      ((Place2.const (X := c) (C.r 3 + 1)).mul (((Place2.const (C.r 3 + 1)).mul .id2).pow c)).ex (hm.mono hMLeC)⟩
  refine ⟨m, d + c, by omega, hDAddCLeANine, fun y k η U N₀ P v 𝒬 hBounds2 hs hUniform12 hpr BinaryPolynomial2 hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomial2).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hDecay5 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (SegmentOutputs.union_uniform (W := approxClosure C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, embed2 (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, isGood, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := isGood.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, pt, X, hGSpec, hXSpec, nR, q⟩ := importedHeightGapProof _ (fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PureShimuraBounds2.EffectiveResidueSeparation.exists_point_matching_specialization hRAux (hRLeAThree.trans hGSpec) q Function.injective_id hBounds2.1 (g p b).1 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, hPos13, e0, hPsiAux, hNBound, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono hGSpec) q.le.1 (E_mono_index (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : GrowthBounds.E (20 * R₁ + 20) X ≤ Y := hYEq2 ▸ E_mono _ hXSpec
    have hXLe := (le_E _ X).trans l1
    have hSqLeCube := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ GrowthBounds.E 1 Y := tower_bound_of_le hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ GrowthBounds.E 1 Y := tower_bound_of_le hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := exists_segment_outputs (m := m) loc hB hH z isActiveSlot G hPos13 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.mem_of_mem_polyImage⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (hROneLeY.trans hYLeM)) algRoot (PureShimuraBounds2.EffectiveResidueSeparation.algebraic_height_mono hRAux.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨integral_zero2 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).translateWitt hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.right_base_of_compatible_forms i).mono hXLe⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans hYLeM)⟩
    rw [← hcEq9] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η U N₀ v _ s pt hBounds2 hs hUniform12 hpr (BinaryPolynomial2.trans PP) (hk.trans PP) (g p b).1 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.vanishingImpliesZero ψ (hΨ ψ h).2 u)) fun p b => (g p b).2).mono (fun _ h => h.mono hDecay5 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg hDecay5 P0.le]

end PureShimura2.H.U
