/- Reading edition
Combines approximation, auxiliary properties, local estimates, nondegeneracy and
archimedean bounds to establish the auxiliary place sum reduction.
-/

import P.NumberFields.P.PeriodHeightReductionCriteria
import P.Vojta.A.AuxiliaryPlaceSumReduction
import P.Vojta.L.LogHouseAndIdealElementBounds

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module Height ArithmeticCore.V HeightElimination
open StatementData (ht)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.AuxiliaryTower (FrameExponentData pos_log_eq_log_of_one_le one_le_max_abs_of_inv_closed abs_eq_one_of_max_le_one_of_inv_closed
  pos_log_eq_zero_or_ge_log_abs_norm)

private theorem field_constant_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold fieldConstant2
  positivity

private theorem finite_place_integer_le_one7 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem auxiliary_place_sum_reduction : auxiliaryPlaceSumReduction := by
  intro hApproximation hAuxiliary hLocal hPairFamilyNondeg hScale γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b hv
  classical
  have : Nonempty Φ := ⟨𝓜.twistedBlock 𝓜.root⟩
  have hVNeZero : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using hv g
  choose fa hFinBound2 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have hInfGeOne : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    one_le_max_abs_of_inv_closed w.1 𝓜.inv v hv (hFinBound2 w)
  have hFinGeOne : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    one_le_max_abs_of_inv_closed w.1 𝓜.inv v hv (hfb w)
  obtain ⟨hsupp, hsum⟩ := hApproximation F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have hSupportFinite : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have hNEq : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact pos_log_eq_log_of_one_le (hFinGeOne w)
  have hNNonneg : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set approxShiftWithLevel := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with hIntegralInv2
  have hApproxNonneg : 0 ≤ approxShiftWithLevel := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hFinsumNonneg : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hNNonneg
  set H := ∑ f, logHeight₁ (v f) with hH
  have hFinsumLeH : ∑ᶠ w, n w ≤ H := by linarith
  have hHNonneg : 0 ≤ H := by linarith
  have hZeroImpOne : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← hNEq w, h0] at this
      exact lt_irrefl _ this
    exact abs_eq_one_of_max_le_one_of_inv_closed w.1 𝓜.inv v hv (hfb w) h1 g
  have hZeroOrLogNormLe : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact pos_log_eq_zero_or_ge_log_abs_norm hAuxiliary w (hVNeZero _)
  obtain ⟨m, S, hm0, hmSpec, hS, hnS, hnSpec⟩ := hPairFamilyNondeg F n A hA hSupportFinite hZeroOrLogNormLe
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAPos : (0 : ℝ) < A := by linarith
  have hRatioNonneg : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg hAPos.le
  obtain ⟨t, htSpec2, htBound⟩ := hScale F (fun w => Real.posLog (w (v (fa w))) / A) hRatioNonneg
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (htBound w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [hRatioNonneg w]
  have hmNe : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t hTNeZero) (Units.mk0 (m : F) hmNe)
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hSumHt : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := field_constant_nonneg2 F
  have hAvgNonneg : 0 ≤ H / finrank ℚ F := by positivity
  have hUnitHt : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * fieldConstant2 F := by
    rw [hSumHt]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := ArithmeticCore.V.QuotientClosure.height_le_log_house m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hFinsumLeH (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = approxShiftWithLevel / A := by
        rw [hIntegralInv2, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : approxShiftWithLevel / A ≤ H := (div_le_self hApproxNonneg hA1).trans (by linarith)
      have h3 : approxShiftWithLevel / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at htSpec2
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : FrameExponentData Φ B s, κ.Admissible3 l c W A ∧
      (∀ i, w (κ.expTower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.twistedBlock (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := htBound w
    have hwPos : 0 < w t := w.1.pos hTNeZero
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff hwPos).1 (by linarith [hRatioNonneg w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := pos_log_eq_log_of_one_le (hInfGeOne w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ hAPos.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) hAPos.le
    obtain ⟨κ, hadm, hKappaLe17, hg⟩ :=
      (hLocal γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true hv (hFinBound2 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, hKappaLe17, ?_⟩
    have hg' : Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.twistedBlock (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨logWeight, htS⟩ : ∃ logWeight : FinitePlace F → ℝ, ∀ w, logWeight w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : FrameExponentData Φ B s, κ.Admissible3 l c W A ∧
      (∀ i, w (κ.expTower 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.twistedBlock (b w)))⁻¹)) - r) - (D + c + s) * n w - W * logWeight w ≤
          -Real.log (w (κ.evalFrameMonomial 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, hNormSpec⟩ := hAuxiliary F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := finite_place_integer_le_one7 w m
    have hLogInv : Real.log (w ((v (𝓜.twistedBlock (b w)))⁻¹)) = -Real.log (w (v (𝓜.twistedBlock (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (hNNonneg w)
    by_cases hwMem3 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w hwMem3
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← hNEq w]; exact hnA
      obtain ⟨κ, hadm, hKappaLe17, hg⟩ :=
        (hLocal γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hv (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, hKappaLe17, fun r hr0 _ => ?_, fun h _ => absurd hwMem3 h⟩
      have hg' : Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.twistedBlock (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← hNEq w] at hg'
      rw [htS w, if_pos hwMem3, hLogInv]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, hKappaLe17, hg⟩ :=
          (hLocal γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hv (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) = l * Real.log (w (v (𝓜.twistedBlock (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, hKappaLe17, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← hNEq w] at hg'
          rw [htS w, if_neg hwMem3, hLogInv]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := hZeroImpOne w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (hZeroImpOne w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w hwMem3).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have hLogEq : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← hNEq w, hLogEq]; exact hnA
        have hExponentForm : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := hNormSpec _ (hVNeZero (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, hKappaLe17, hg⟩ :=
          (hLocal γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hv (hfb w) hm1).2.2 hlt hA' hExponentForm
        refine ⟨κ, hadm, hKappaLe17, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.twistedBlock (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← hNEq w, hLogEq] at hg'
        rw [htS w, if_neg hwMem3, hLogInv, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', hUnitHt, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = hSupportFinite.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold placeLogSum negativeLocalLogSum
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := hZeroImpOne w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hPlaceBound : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).evalFrameMonomial 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.twistedBlock (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hPlaceBound x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← hIntegralInv2] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).evalFrameMonomial 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.twistedBlock (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, logWeight w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have hFinsumEq : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, logWeight w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have hWNonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hDcsNonneg : (0 : ℝ) ≤ D + c + s := by positivity
  have hRatioLe : approxShiftWithLevel / A + ∑ w ∈ T, logWeight w ≤ 3 * H / A := by
    rw [htT]
    have h1 : approxShiftWithLevel / A + 2 * (∑ᶠ w, n w) / A = (approxShiftWithLevel + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (approxShiftWithLevel + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) hAPos.le
    linarith
  have hW := mul_le_mul_of_nonneg_left hRatioLe hWNonneg
  have hMulLeH : (D + c + s) * (approxShiftWithLevel + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) hDcsNonneg
  linarith

end ArithmeticCore.NumberFields.Constants2
