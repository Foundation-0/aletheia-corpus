/- Reading edition
Combines valuation comparisons and fourth-power approximation estimates to find a
direction and a pairing where the second coordinate is smaller than the fourth and the
directional quantity attains the base maximum.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace exists_direction_attaining_base_max

theorem eq_of_dim_eq_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') (ho : secondaryOrder γ = secondaryOrder γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem order_antitone_of_dim_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') (hle : γ ≤ γ') :
    secondaryOrder γ' ≤ secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.projectedUnitValuation g) :
    ∀ d, S.w d g = S.projectedUnitValuation g := by
  have h0 : ∀ d, 0 ≤ secondaryOrder (S.w d g) := fun d => by
    have := order_antitone_of_dim_eq ((S.w d).ne_zero_iff.mpr hg) (S.projectedUnitValuation.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.real2] at this
    exact this
  have hz : ∀ d, secondaryOrder (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra hNonzero
    have hmem : d ∈ hfin.toFinset := by simpa using hNonzero
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact hNonzero this
  intro d
  exact eq_of_dim_eq_order_eq ((S.w d).ne_zero_iff.mpr hg) (S.projectedUnitValuation.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.real2])

theorem order_lt_of_lt_of_dim_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') (hlt : γ < γ') :
    secondaryOrder γ' < secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem exists_orders_of_both_signs {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g : F) (hg1 : S.projectedUnitValuation g ≤ 1)
    (hc : ∀ c : K, ¬ S.projectedUnitValuation (g - algebraMap K F c) < 1) :
    (∃ d, secondaryOrder (S.w d g) < 0) ∧ ∃ d, 0 < secondaryOrder (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hExistsNeg : ∃ d, secondaryOrder (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := order_lt_of_lt_of_dim_eq (S.projectedUnitValuation.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.real2] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨hExistsNeg, ?_⟩
  obtain ⟨d0, hNegOrd⟩ := hExistsNeg
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using hNegOrd.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact hNegOrd.ne this

theorem valuation_div_lt_one3 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem div_close_to_neg_one_of_add_lt {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact valuation_div_lt_one3 w ha h

theorem div_close_to_zero_of_lt {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact valuation_div_lt_one3 w ha h

theorem div_self_close_to_one {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem div_close_of_close_of_unit {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have hbNeZero23 : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem ratio_base_and_direction_comparisons {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    S.projectedUnitValuation (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.projectedUnitValuation ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ maxCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have hPairSum4 : S.projectedUnitValuation (u 0 + u 1) < maxCoordValuation S.projectedUnitValuation u := hN.2.2.2.2.2.1.2.1
  have h23 : S.projectedUnitValuation (u 2 + u 3) < maxCoordValuation S.projectedUnitValuation u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact hPairSum4
  have hValEq61 : S.projectedUnitValuation (u 1 + u 0) < maxCoordValuation S.projectedUnitValuation u := by rw [add_comm]; exact hPairSum4
  have h32 : S.projectedUnitValuation (u 3 + u 2) < maxCoordValuation S.projectedUnitValuation u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.projectedUnitValuation (a + b) < maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation a = maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation b = maxCoordValuation S.projectedUnitValuation u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.projectedUnitValuation (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    by_contra hNe15
    have H : (S.projectedUnitValuation (u 0) < maxCoordValuation S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 1) < maxCoordValuation S.projectedUnitValuation u) ∨
        (S.projectedUnitValuation (u 2) < maxCoordValuation S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 3) < maxCoordValuation S.projectedUnitValuation u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ hPairSum4 h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) hNe15
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.projectedUnitValuation (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, div_self_close_to_one S.projectedUnitValuation (hu.ne _)⟩
        | exact ⟨-1, div_close_to_neg_one_of_add_lt S.projectedUnitValuation (lt_of_lt_of_eq hPairSum4 hi.symm)⟩
        | exact ⟨-1, div_close_to_neg_one_of_add_lt S.projectedUnitValuation (lt_of_lt_of_eq hValEq61 hi.symm)⟩
        | exact ⟨-1, div_close_to_neg_one_of_add_lt S.projectedUnitValuation (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, div_close_to_neg_one_of_add_lt S.projectedUnitValuation (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, div_close_to_zero_of_lt S.projectedUnitValuation (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, div_close_to_zero_of_lt S.projectedUnitValuation (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.projectedUnitValuation (u i) ≠ 0 := fun i => (S.projectedUnitValuation.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.projectedUnitValuation (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have hU3Max : S.projectedUnitValuation (u 3) = maxCoordValuation S.projectedUnitValuation u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have hU1Lt2 : S.projectedUnitValuation (u 1) < maxCoordValuation S.projectedUnitValuation u := h13 ▸ h3
      have h0 : S.projectedUnitValuation (u 0) < maxCoordValuation S.projectedUnitValuation u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ hPairSum4 h0) hU1Lt2.ne
      have h2 : S.projectedUnitValuation (u 2) < maxCoordValuation S.projectedUnitValuation u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (u i))
      have hk' : maxCoordValuation S.projectedUnitValuation u = S.projectedUnitValuation (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt hU1Lt2)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have hNPos : 0 < maxCoordValuation S.projectedUnitValuation u := by
    rw [← hU3Max]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.projectedUnitValuation (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.projectedUnitValuation
        (valuation_div_lt_one3 S.projectedUnitValuation (hu.ne 3) (lt_of_lt_of_eq hPairSum4 hU3Max.symm)) hc
    have e2 : S.projectedUnitValuation (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      div_close_to_neg_one_of_add_lt S.projectedUnitValuation (lt_of_lt_of_eq h32 hU3Max.symm)
    have hValFactor : S.projectedUnitValuation (u 3 / u 3 - algebraMap K F 1) < 1 := div_self_close_to_one S.projectedUnitValuation (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.projectedUnitValuation (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, hValFactor⟩]
    obtain ⟨hKiFirst, hKiSecond⟩ := hk i
    obtain ⟨hKjFirst, hKjSecond⟩ := hk j
    have ha : S.projectedUnitValuation (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), hU3Max]
      exact hle j
    have hb : S.projectedUnitValuation (u i / u 3) = 1 := by
      rw [map_div₀, hi, hU3Max, div_self hNPos.ne']
    have hq := div_close_of_close_of_unit S.projectedUnitValuation ha hb hKjSecond hKiSecond
    apply hj (hKjFirst / hKiFirst)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem lt_one_of_same_dim_order_zero {γ γ' : Γ} (h : γ ≠ 0) (h0 : secondaryOrder γ = 0) (hl : size2 γ' = size2 γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem valuation_eq_of_add_div_lt_one {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem reorder_eq_self_of_pairwise_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hPairSum4 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : orderWithinPairs w u = u := by
  simp [orderWithinPairs, hPairSum4, h23]

theorem max_eq_of_pairwise_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hPairSum4 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : maxCoordValuation w u = max (w (u 1)) (w (u 3)) := by
  simp only [maxCoordValuation]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, hPairSum4, h23]

theorem scaled_ratio_fourth_identity (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem cancel_scaled_fourth (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem paired_fourth_power_identities {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (hPairSum4 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    orderedDeltaFourthPowerValue D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * mixedQuadraticCorrection D δ u 0)) ^ 4 ∧
      orderedDeltaFourthPowerValue D w δ (swapPairs3 u) * max 1 (w (u 1 / u 3)) ^ 2 = w (mixedQuadraticCorrection D δ (swapPairs3 u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : maxCoordValuation w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [max_eq_of_pairwise_eq w u hPairSum4 h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : maxCoordValuation w (swapPairs3 u) = maxCoordValuation w u := by
    rw [max_eq_of_pairwise_eq w u hPairSum4 h23,
      max_eq_of_pairwise_eq w (swapPairs3 u) (by simpa [swapPairs3] using h23) (by simpa [swapPairs3] using hPairSum4)]
    simp [swapPairs3, max_comm]
  have hs' : orderWithinPairs w (swapPairs3 u) = swapPairs3 u :=
    reorder_eq_self_of_pairwise_eq w (swapPairs3 u) (by simpa [swapPairs3] using h23) (by simpa [swapPairs3] using hPairSum4)
  have hc : ¬ w (swapPairs3 u 0) < w (swapPairs3 u 1) := by simp [swapPairs3, h23]
  have ha0 : swapPairs3 u 0 = u 2 := rfl
  have hAuxU1 : swapPairs3 u 1 = u 3 := rfl
  generalize hMaxDef5 : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← hMaxDef5]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [orderedDeltaFourthPowerValue, hTripleLeQuadruple, reorder_eq_self_of_pairwise_eq w u hPairSum4 h23, hPairSum4, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, hPairSum4]
    exact scaled_ratio_fourth_identity _ _ _ _ hb hm
  · simp only [orderedDeltaFourthPowerValue, hTripleLeQuadruple, hs', hc, ite_false, hna, hn]
    rw [ha0, hAuxU1]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact cancel_scaled_fourth _ _ _ hb hm

theorem base_and_direction_fourth_identities {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 u = S.projectedUnitValuation (-(u 1 / u 3 * mixedQuadraticCorrection D S.δ0 u 0)) ^ 4 ∧ orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 (swapPairs3 u) = S.projectedUnitValuation
      (mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0) ^ 4 ∧
    ∀ d, orderedDeltaFourthPowerValue D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * mixedQuadraticCorrection D (S.δ d) u 0)) ^ 4 ∧
      orderedDeltaFourthPowerValue D (S.w d) (S.δ d) (swapPairs3 u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (mixedQuadraticCorrection D (S.δ d) (swapPairs3
        u) 0) ^ 4 := by
  have hA := (ratio_base_and_direction_comparisons hu S hN hDataZ hT hM).1
  have hNonzero := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hSum23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.projectedUnitValuation (u 0 + u 1) < maxCoordValuation S.projectedUnitValuation u := hN.2.2.2.2.2.1.2.1
  have h13 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.projectedUnitValuation.ne_zero_iff.mpr (hNonzero 3))] at hA
    exact hA
  have hc0 : S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have hU1Lt : S.projectedUnitValuation (u 1) < maxCoordValuation S.projectedUnitValuation u := lt_of_le_of_lt hc hlt
    have hUZeroLt : S.projectedUnitValuation (u 0) < maxCoordValuation S.projectedUnitValuation u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.projectedUnitValuation _ _) (max_lt hlt hU1Lt)
    have g2 : S.projectedUnitValuation (u 2) < maxCoordValuation S.projectedUnitValuation u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.projectedUnitValuation _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ hU1Lt))
    have hU3Lt : S.projectedUnitValuation (u 3) < maxCoordValuation S.projectedUnitValuation u := h13 ▸ hU1Lt
    have hAllLt : ∀ i, S.projectedUnitValuation (u i) < maxCoordValuation S.projectedUnitValuation u := by
      intro i
      fin_cases i
      · exact hUZeroLt
      · exact hU1Lt
      · exact g2
      · exact hU3Lt
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => hAllLt i)
  have hSum01Lt : S.projectedUnitValuation ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr (hNonzero 1)))]
    exact hc0
  have hSum23Lt : S.projectedUnitValuation ((u 2 + u 3) / u 3) < 1 := by
    rw [hSum23, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.projectedUnitValuation.ne_zero_iff.mpr (hNonzero 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨lt_one_of_same_dim_order_zero (S.projectedUnitValuation.ne_zero_iff.mpr (div_ne_zero hoff (hNonzero 1))) (S.real2 _)
        (S.size d _) hSum01Lt,
      lt_one_of_same_dim_order_zero (S.projectedUnitValuation.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (hNonzero 3)))
        (S.real2 _) (S.size d _) hSum23Lt⟩
  have e0 := paired_fourth_power_identities (D := D) S.projectedUnitValuation S.δ0 u (hNonzero 3) (valuation_eq_of_add_div_lt_one S.projectedUnitValuation (hNonzero 1) hSum01Lt)
    (valuation_eq_of_add_div_lt_one S.projectedUnitValuation (hNonzero 3) hSum23Lt)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => paired_fourth_power_identities (D := D) (S.w d) (S.δ d) u (hNonzero 3)
    (valuation_eq_of_add_div_lt_one _ (hNonzero 1) (hd d).1) (valuation_eq_of_add_div_lt_one _ (hNonzero 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem valuation_add_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem valuation_sub_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact valuation_add_sq_lt w hy (by rwa [Valuation.map_neg])

theorem valuation_mul_sq_lt_of_le_one {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem valuation_lt_one_of_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem sq_lt_of_seventh_power_max_bound {x Θ t : Γ} (hThetaNe22 : Θ ≠ 0) (hThetaLtOne3 : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr hThetaNe22
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have hTPow : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le hThetaLtOne3.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) hTPow))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos hThetaLtOne3 (by norm_num)))

theorem valuation_eq_of_cancellation {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem normalized_deriv_eq_log_deriv_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (hRatioDeriv : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem normalized_second_deriv_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (hRatioDeriv : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem base_ratio_and_derivative_sq_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    S.projectedUnitValuation ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.projectedUnitValuation (normalizedLogDerivRatio D u) ^ 2 < Θ ∧ S.projectedUnitValuation (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.projectedUnitValuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := ratio_base_and_direction_comparisons hu S hN hDataZ hT hM
  unfold UniformValuationHypotheses at hN
  obtain ⟨hLeadNe18, -, hThetaNe22, -, hThetaBound20, hOneCond, -⟩ := hN
  unfold DiophantineExamples.One at hOneCond
  obtain ⟨hL, hlt, hH, -⟩ := hOneCond
  have hNonzero := hu.ne
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hThetaLtOne3 : Θ < 1 := hThetaBound20
  have hpos : 0 < Θ := zero_lt_iff.mpr hThetaNe22
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ maxCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have h23 : S.projectedUnitValuation (u 2 + u 3) < maxCoordValuation S.projectedUnitValuation u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have hU1EqU3 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.projectedUnitValuation.ne_zero_iff).mpr (hNonzero 3))).mp hx1
  have hSecondTerm2 : S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (u i))
    have hk' : S.projectedUnitValuation (u k) = maxCoordValuation S.projectedUnitValuation u := hk.symm
    fin_cases k
    · exact valuation_eq_of_cancellation S.projectedUnitValuation (hle 1) hlt hk'
    · exact hk'
    · exact hU1EqU3.trans (valuation_eq_of_cancellation S.projectedUnitValuation (hle 3) h23 hk')
    · exact hU1EqU3.trans hk'
  have hU0Max : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u :=
    valuation_eq_of_cancellation S.projectedUnitValuation (hle 0) (by rwa [add_comm]) hSecondTerm2
  have hThirdTerm : S.projectedUnitValuation (u 3) = maxCoordValuation S.projectedUnitValuation u := hU1EqU3.symm.trans hSecondTerm2
  have hSumTerm : S.projectedUnitValuation (u 2) = maxCoordValuation S.projectedUnitValuation u :=
    valuation_eq_of_cancellation S.projectedUnitValuation (hle 2) (by rwa [add_comm]) hThirdTerm
  have hZeroCase6 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := hSecondTerm2 ▸ (S.projectedUnitValuation.ne_zero_iff).mpr (hNonzero 1)
  have hReindexEqSelf : orderWithinPairs S.projectedUnitValuation u = u := by
    unfold orderWithinPairs
    simp [hU0Max, hSecondTerm2, hSumTerm, hThirdTerm]
  rw [hReindexEqSelf] at hL hH
  unfold LocalRadiusBounds at hH
  obtain ⟨-, hHSecond, hPowSevenLeJ, -, -⟩ := hH hThirdTerm
  have hb : S.projectedUnitValuation ((u 0 + u 1) / u 3) ^ 2 < Θ := sq_lt_of_seventh_power_max_bound hThetaNe22 hThetaLtOne3 h2 hHSecond
  have hRatio01 : S.projectedUnitValuation (u 0 / u 1) = 1 := by rw [map_div₀, hU0Max, hSecondTerm2, div_self hZeroCase6]
  have htA : S.projectedUnitValuation (normalizedLogDerivRatio D u) ^ 2 < Θ := by
    rw [map_mul, hRatio01, one_mul, map_pow, hx1, one_pow, div_one] at hPowSevenLeJ
    exact sq_lt_of_seventh_power_max_bound hThetaNe22 hThetaLtOne3 h2 hPowSevenLeJ
  have hLamEq10 : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have hOneDivThreeNe : u 1 / u 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hLamNe : lam D u ≠ 0 := fun h => hLeadNe18 (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply hLamNe
    rw [hLamEq10, h, zero_div]
  have hb1 : S.projectedUnitValuation ((u 0 + u 1) / u 3) < 1 := valuation_lt_one_of_sq_lt S.projectedUnitValuation hb hThetaLtOne3
  have hTermLt : S.projectedUnitValuation (normalizedLogDerivRatio D u) < 1 := valuation_lt_one_of_sq_lt S.projectedUnitValuation htA hThetaLtOne3
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have hDiffLeOne : S.projectedUnitValuation ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.projectedUnitValuation.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [hNonzero 1, hNonzero 3]
    ring
  have hRatioDerivEq : normalizedLogDerivRatio D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold normalizedLogDerivRatio logDeriv2 lam logDeriv2
    rw [hq]
  have hDRatio : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + normalizedLogDerivRatio D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [hRatioDerivEq]
    exact normalized_deriv_eq_log_deriv_sum D _ _ hOneDivThreeNe hDX hbx
  have hβ : S.projectedUnitValuation (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [hDRatio]
    exact valuation_add_sq_lt S.projectedUnitValuation hb (valuation_mul_sq_lt_of_le_one S.projectedUnitValuation htA hDiffLeOne)
  have hDerivRatioBound2 : S.projectedUnitValuation (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.projectedUnitValuation.map_sub _ _).trans (max_le (valuation_lt_one_of_sq_lt S.projectedUnitValuation hβ hThetaLtOne3).le hx1.le)
  have hValSq : S.projectedUnitValuation (quadraticCorrection2 D u 1) ^ 2 < Θ := by
    have hz := hDataZ.1
    unfold orderedPairBound at hz
    rw [if_pos (hSumTerm.trans hThirdTerm.symm), hReindexEqSelf] at hz
    unfold derivativeFourthPowerValue at hz
    rw [if_neg (by rw [hU0Max, hSecondTerm2]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hU0Max, hSecondTerm2, hSumTerm, hThirdTerm, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 hZeroCase6), mul_one] at hz
    have hsq : (S.projectedUnitValuation (quadraticCorrection2 D u 1) ^ 2) ^ 2 ≤ (S.projectedUnitValuation 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have hRatioDerivIdentity : D (normalizedLogDerivRatio D u) / (D (u 1 / u 3) / (u 1 / u 3)) = quadraticCorrection2 D u 1 - normalizedLogDerivRatio D u - normalizedLogDerivRatio D u ^ 2 := by
    unfold quadraticCorrection2
    rw [hLamEq10]
    ring
  have hDSq : S.projectedUnitValuation (D (normalizedLogDerivRatio D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [hRatioDerivIdentity, pow_two (normalizedLogDerivRatio D u)]
    exact valuation_sub_sq_lt S.projectedUnitValuation (valuation_sub_sq_lt S.projectedUnitValuation hValSq htA) (valuation_mul_sq_lt_of_le_one S.projectedUnitValuation htA hTermLt.le)
  rw [hLamEq10]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [normalized_second_deriv_expansion D _ _ _ hOneDivThreeNe hDX hDRatio]
  exact valuation_add_sq_lt S.projectedUnitValuation (valuation_add_sq_lt S.projectedUnitValuation hβ (valuation_mul_sq_lt_of_le_one S.projectedUnitValuation hDSq hDiffLeOne))
    (valuation_mul_sq_lt_of_le_one S.projectedUnitValuation htA hDerivRatioBound2)

theorem fourth_lt_of_scaled_sq_bound {scale39 t m Θ Y : Γ} (hValEq79 : scale39 ≠ 0) (ht : t ≤ scale39 * m) (hm : m ^ 2 < Θ)
    (hY : scale39 ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (scale39 * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = scale39 ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < scale39 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr hValEq79) 4)
    _ ≤ Y := hY

theorem max_sq_lt_of_sq_lt {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem lt_one_of_sq_lt_threshold {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem normalized_log_deriv_sub_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (hRatioDeriv : D x = l * x)
    (hDSum2 : D b = l * β) : logDeriv2 D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul, map_sub, hRatioDeriv, hDSum2]
  field_simp
  ring

theorem normalized_deriv_difference_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (hRatioDeriv : D x = l * x) (hDSum2 : D b = l * β)
    (hDBeta : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, hRatioDeriv, hDSum2, hDBeta]
  field_simp

theorem base_fourth_bounds_for_direction_errors {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    ∀ d, S.projectedUnitValuation ((-(u 1 / u 3 * mixedQuadraticCorrection D (S.δ d) u 0)) - (-(u 1 / u 3 * mixedQuadraticCorrection D S.δ0 u 0))) ^ 4 < maxSwappedBound D S.projectedUnitValuation
      S.δ0 u ∧
    S.projectedUnitValuation ((2 * (u 1 * scaledPairSumHalfSymbol D (S.δ d) u / lam D u)) - (2 * (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u))) ^ 4 < maxSwappedBound D
      S.projectedUnitValuation S.δ0 u := by
  intro d
  have hNonzero := hu.ne
  have h1 : u 1 ≠ 0 := hNonzero 1
  have h3 : u 3 ≠ 0 := hNonzero 3
  have hPairSum4 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := ratio_base_and_direction_comparisons hu S hN hDataZ hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := base_ratio_and_derivative_sq_bounds hu S hN hDataZ hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    have := hφ g
    simpa using this
  have hValEq79 : S.projectedUnitValuation (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hTwoNe2
  have hTwoLtOne6 : S.projectedUnitValuation (2 : F) < 1 := by
    have := S.small
    simpa using this
  have hThetaLtOne3 : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hRatioDeriv : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, logDeriv2, div_mul_cancel₀ _ hx0]
  have hMaxDef : max (max (S.projectedUnitValuation ((u 0 + u 1) / u 3)) (S.projectedUnitValuation (normalizedLogDerivRatio D u)))
      (max (S.projectedUnitValuation (D ((u 0 + u 1) / u 3) / lam D u))
        (S.projectedUnitValuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    max_sq_lt_of_sq_lt (max_sq_lt_of_sq_lt hb htA) (max_sq_lt_of_sq_lt hβ hy)
  set m := max (max (S.projectedUnitValuation ((u 0 + u 1) / u 3)) (S.projectedUnitValuation (normalizedLogDerivRatio D u)))
      (max (S.projectedUnitValuation (D ((u 0 + u 1) / u 3) / lam D u))
        (S.projectedUnitValuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have hLeM1 : S.projectedUnitValuation ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.projectedUnitValuation (normalizedLogDerivRatio D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have hLeM2 : S.projectedUnitValuation (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have hLeM3 : S.projectedUnitValuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := lt_one_of_sq_lt_threshold hb hThetaLtOne3
  have hDerivRatioBound2 := lt_one_of_sq_lt_threshold hβ hThetaLtOne3
  have hTm : S.projectedUnitValuation (D (normalizedLogDerivRatio D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.projectedUnitValuation ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have hDiffNe4 : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have hDSum2 : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have hDBeta : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have hTermExpr : normalizedLogDerivRatio D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [normalizedLogDerivRatio, hq]
      exact normalized_log_deriv_sub_div D _ _ _ _ hx0 hDiffNe4 hl hRatioDeriv hDSum2
    rw [hTermExpr, normalized_deriv_difference_ratio D _ _ _ _ _ hDiffNe4 hl hRatioDeriv hDSum2 hDBeta, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ hLeM3 hLeM2
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ hLeM2 hLeM1)
        (Valuation.map_sub_le _ hDerivRatioBound2.le hx1.le)
  have hK : φ * D (normalizedLogDerivRatio D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (normalizedLogDerivRatio D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [normalizedLogDerivRatio, hl]
    · rw [hRatioDeriv]
      field_simp
  refine ⟨fourth_lt_of_scaled_sq_bound hValEq79 ?_ hMaxDef hT.1, fourth_lt_of_scaled_sq_bound hValEq79 ?_ hMaxDef hT.1⟩
  · have hDiff32 : (-(u 1 / u 3 * mixedQuadraticCorrection D (S.δ d) u 0)) - (-(u 1 / u 3 * mixedQuadraticCorrection D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (normalizedLogDerivRatio D u) - S.δ0 (normalizedLogDerivRatio D u) - φ * D (normalizedLogDerivRatio D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (normalizedLogDerivRatio D u) / lam D u)) := by
      simp only [mixedQuadraticCorrection, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [hDiff32, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hDiff32 : (2 * (u 1 * scaledPairSumHalfSymbol D (S.δ d) u / lam D u)) - (2 * (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [scaledPairSumHalfSymbol, halfSymbol, symbol]
      rw [hRatioDeriv]
      field_simp
      ring
    rw [hDiff32]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hLeM2
    · exact (he _).trans (mul_le_mul' le_rfl hLeM1)

theorem fourth_lt_sq_of_sq_lt {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem lam_swap_pairs2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (swapPairs3 u) = -lam D u := by
  have he : (swapPairs3 u) 1 / (swapPairs3 u) 3 = (u 1 / u 3)⁻¹ := by
    simp [swapPairs3, inv_div]
  simp only [lam, logDeriv2, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem swapped_normalized_deriv_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    normalizedLogDerivRatio D (swapPairs3 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (swapPairs3 u) 0 / (swapPairs3 u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [swapPairs3]
    simp
    field_simp
    linear_combination hs
  rw [normalizedLogDerivRatio, h23, lam_swap_pairs2 (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [logDeriv2, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem swapped_direction_error_fourth_lt {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    ∀ d, S.projectedUnitValuation ((mixedQuadraticCorrection D (S.δ d) (swapPairs3 u) 0) - (mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0)) ^ 4 < maxSwappedBound D S.projectedUnitValuation S.δ0 u := by
  intro d
  obtain ⟨hTauOne, -, hTauThree, hDerivSqBound2⟩ := base_ratio_and_derivative_sq_bounds hu S hN hDataZ hT hM
  obtain ⟨-, -, hThetaNe22, -, hThetaBound20, -⟩ := hN
  have hTFirst2 := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    simpa using hφ g
  have hTwoLe : S.projectedUnitValuation 2 ≤ 1 := by
    have := S.projectedUnitValuation.map_add 1 1
    rwa [one_add_one_eq_two, S.projectedUnitValuation.map_one, max_self] at this
  have hTwoNeZero8 : S.projectedUnitValuation 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hThetaLtOne3 : Θ ≤ 1 := hThetaBound20.le
  have hSmall48 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le hThetaLtOne3) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.projectedUnitValuation (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (hSmall48 _ hTauOne)
  have hbNeZero23 : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have hDerivFormula3 := swapped_normalized_deriv_formula (K := K) (D := D) hu hbNeZero23
  have hLamEq10 := lam_swap_pairs2 (K := K) (D := D) h1 h3
  set sumRatio := (u 0 + u 1) / u 3 with hbSq
  set β := D sumRatio / lam D u with hβ
  set γ := D β / lam D u with hγ
  set transformedTerm := normalizedLogDerivRatio D (swapPairs3 u) with hRatioDef2
  set x' := (swapPairs3 u) 1 / (swapPairs3 u) 3 with hx'
  have hXPrimeNeZero : x' ≠ 0 := by simp [x', swapPairs3, h1, h3]
  set lamValue := lam D (swapPairs3 u) with hIndep43
  set E := D transformedTerm / lamValue with hE
  have hEExpand : E = γ / (1 + sumRatio) - β ^ 2 / (1 + sumRatio) ^ 2 := by
    rw [hE, hDerivFormula3, hLamEq10]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have hDSum2 : D sumRatio = β * lam D u := by rw [hβ]; field_simp
      have hDBeta : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, hDSum2, hDBeta]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D transformedTerm = lamValue * E := by
    by_cases hl : lamValue = 0
    · have : transformedTerm = 0 := by
        simp only [transformedTerm, normalizedLogDerivRatio]
        rw [show lam D (swapPairs3 u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : mixedQuadraticCorrection D (S.δ d) (swapPairs3 u) 0 - mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0 =
      (S.δ d transformedTerm - S.δ0 transformedTerm - φ * D transformedTerm) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D transformedTerm - D x' / x' * E) := by
    show (S.δ d transformedTerm - S.δ d x' / x' * D transformedTerm / lamValue + 0 * transformedTerm * 2 * normalizedHalfSymbol D (S.δ d) (swapPairs3 u)) -
      (S.δ0 transformedTerm - S.δ0 x' / x' * D transformedTerm / lamValue + 0 * transformedTerm * 2 * normalizedHalfSymbol D S.δ0 (swapPairs3 u)) = _
    rw [hE]
    ring
  have hz : D transformedTerm - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.projectedUnitValuation β) (max (S.projectedUnitValuation γ) (S.projectedUnitValuation β ^ 2)) with hMDef
  have hBaseValEq : S.projectedUnitValuation transformedTerm = S.projectedUnitValuation β := by
    rw [hDerivFormula3, map_div₀, Valuation.map_neg, hb1, div_one]
  have hEValLeMax : S.projectedUnitValuation E ≤ max (S.projectedUnitValuation γ) (S.projectedUnitValuation β ^ 2) := by
    rw [hEExpand]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have hDeltaQuotLeTwo : S.projectedUnitValuation ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.projectedUnitValuation 2 := by
    have hx0 : S.projectedUnitValuation x' ≠ 0 := (Valuation.ne_zero_iff _).mpr hXPrimeNeZero
    rw [map_div₀]
    calc S.projectedUnitValuation (S.δ d x' - S.δ0 x' - φ * D x') / S.projectedUnitValuation x' ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation x' / S.projectedUnitValuation x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.projectedUnitValuation 2 := by field_simp
  have hdiff : S.projectedUnitValuation ((S.δ d transformedTerm - S.δ0 transformedTerm - φ * D transformedTerm) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.projectedUnitValuation 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' transformedTerm).trans ?_
      rw [hBaseValEq]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation E := by gcongr
        _ ≤ S.projectedUnitValuation 2 * M := by
          gcongr
          exact hEValLeMax.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have hDerivRatioBound2 : S.projectedUnitValuation β ^ 2 ≤ 1 := (hTauThree.trans_le hThetaLtOne3).le
    have hBetaSqSqLtTheta : (S.projectedUnitValuation β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le hDerivRatioBound2 two_ne_zero) hTauThree
    rcases max_choice (S.projectedUnitValuation β) (max (S.projectedUnitValuation γ) (S.projectedUnitValuation β ^ 2)) with h | h <;> rw [hMDef, h]
    · exact hTauThree
    · rcases max_choice (S.projectedUnitValuation γ) (S.projectedUnitValuation β ^ 2) with h' | h' <;> rw [h']
      · exact hDerivSqBound2
      · exact hBetaSqSqLtTheta
  calc _ ≤ (S.projectedUnitValuation 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.projectedUnitValuation 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (fourth_lt_sq_of_sq_lt hM2) (pow_pos (zero_lt_iff.mpr hTwoNeZero8) 4)
    _ ≤ _ := hTFirst2

theorem lt_of_dim_lt_of_ne_zero2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem dim_lt_of_lt_of_order_eq7 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = secondaryOrder γ')
    (hlt : γ < γ') : size2 γ < size2 γ' := by
  rcases lt_trichotomy (size2 γ) (size2 γ') with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_dim_eq_order_eq h h' hl ho) hlt.ne
  · exact absurd (lt_of_dim_lt_of_ne_zero2 h' h hl) (not_lt.mpr hlt.le)

theorem reorder_and_max_of_small_pair_sum {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (hPairSum4 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    orderWithinPairs w u = u ∧ w (u 3) = maxCoordValuation w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have hSumEq64 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hValEq61 : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at hPairSum4
    exact absurd (hPairSum4.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at hSumEq64
    rw [hSumEq64] at h
    exact absurd ((h.trans hPairSum4).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at hSumEq64
    rw [← hSumEq64] at hPairSum4
    exact absurd (hPairSum4.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [orderWithinPairs, hValEq61, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp hValEq61).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem pair_sum_lt_of_equal_middle_values {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < maxCoordValuation w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have hSumEq64 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ maxCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change maxCoordValuation w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← hSumEq64, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem correction_bound_and_direction_scaling {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    S.projectedUnitValuation (2 * (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u)) ^ 4 ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * scaledPairSumHalfSymbol D (S.δ d) u / lam D u)) ^ 2 = S.projectedUnitValuation (2 * (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have hTwoValNeZero2 : S.projectedUnitValuation 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.projectedUnitValuation (u 1 / u 3) = 1 := (ratio_base_and_direction_comparisons hu S hN hDataZ hT hM).1
  have hU3ValNeZero : S.projectedUnitValuation (u 3) ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq hU3ValNeZero).mp hx1
  obtain ⟨-, hAuxBound, hHNonneg, -⟩ := hN.2.2.2.2.2.1
  have hPairSum4 : S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 1) := pair_sum_lt_of_equal_middle_values S.projectedUnitValuation hu.eq h13 hAuxBound
  obtain ⟨hBaseReorder, hReorder⟩ := reorder_and_max_of_small_pair_sum S.projectedUnitValuation hu.eq hPairSum4 h13.le
  rw [hBaseReorder] at hHNonneg
  have hBranchSpec := (hHNonneg hReorder).2.2.2.2
  simp only [hPairSum4, ↓reduceIte, hx1, mul_one] at hBranchSpec
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.projectedUnitValuation (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u) ^ 4 =
      (S.projectedUnitValuation (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], hBranchSpec]
    exact hT.1
  · intro d hd
    have hSumNe3 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : size2 (S.projectedUnitValuation (u 0 + u 1)) < size2 (S.projectedUnitValuation (u 1)) :=
      dim_lt_of_lt_of_order_eq7 ((S.projectedUnitValuation.ne_zero_iff).mpr hSumNe3) ((S.projectedUnitValuation.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.real2, S.real2]) hPairSum4
    have hSumLtU1 : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply lt_of_dim_lt_of_ne_zero2 ((S.w d).ne_zero_iff.mpr hSumNe3) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have huThreeValNe : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have hU1LeU3 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr huThreeValNe)).mp hd
      exact this.le
    obtain ⟨-, -, hNdBound, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨hLocalReorder, hnd⟩ := reorder_and_max_of_small_pair_sum (S.w d) hu.eq hSumLtU1 hU1LeU3
    rw [hLocalReorder] at hNdBound
    have hScaled17 := (hNdBound hnd).2.2.2.2
    simp only [hSumLtU1, ↓reduceIte] at hScaled17
    have hTwoValEqBase : S.w d 2 = S.projectedUnitValuation 2 := by
      have hTwoValNe : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine eq_of_dim_eq_order_eq hTwoValNe hTwoValNeZero2 (S.size d 2) ?_
      rw [S.real2, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, hScaled17, hBranchSpec, hTwoValEqBase]
    exact (mul_assoc _ _ _).symm

theorem order_eq_twice_of_le_twice {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (g h : F) (hle : ∀ d, secondaryOrder (S.w d h) ≤ 2 * secondaryOrder (S.w d g)) :
    ∀ d, secondaryOrder (S.w d h) = 2 * secondaryOrder (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, secondaryOrder (S.w e g) = ∑ e ∈ T, secondaryOrder (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, secondaryOrder (S.w e h) = ∑ e ∈ T, secondaryOrder (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * secondaryOrder (S.w e g) - secondaryOrder (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * secondaryOrder (S.w e g) - secondaryOrder (S.w e h) := fun e => by linarith [hle e]
  by_contra hNonzero
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply hNonzero
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem add_sq_lt_of_both_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem sub_sq_lt_of_both_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact add_sq_lt_of_both_sq_lt w ha (by rwa [Valuation.map_neg])

theorem valuation_sq_lt_scaled_threshold {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem max_sq_lt_of_both_sq_lt {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem path_map_zero_of_add {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem path_neg_add_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsApproximateDerivation2 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, path_map_zero_of_add h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem normalized_add_defect_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem normalized_neg_defect_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem normalized_leibniz_defect_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem base_first_term_approximation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    S.projectedUnitValuation ((-(u 1 / u 3 * mixedQuadraticCorrection D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < maxSwappedBound D S.projectedUnitValuation S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := ratio_base_and_direction_comparisons hu S hN hDataZ hT hM
  obtain ⟨hb, htA, hβ, -⟩ := base_ratio_and_derivative_sq_bounds hu S hN hDataZ hT hM
  have hTop := hT.1
  obtain ⟨-, -, hThetaNe22, -, hThetaBound20, hOneCond, -⟩ := hN
  obtain ⟨-, hlt, hConditionalEstimate, -⟩ := hOneCond
  have hNonzero := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hValUThreeNe : S.projectedUnitValuation (u 3) ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr (hNonzero 3)
  have hU1EqU3_3 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq hValUThreeNe] at h
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ maxCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have hM1 : S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.projectedUnitValuation (u 3) < maxCoordValuation S.projectedUnitValuation u := by rw [← hU1EqU3_3]; exact h
    have h23 : S.projectedUnitValuation (u 2 + u 3) < maxCoordValuation S.projectedUnitValuation u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.projectedUnitValuation (u 0) < maxCoordValuation S.projectedUnitValuation u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.projectedUnitValuation.map_sub_lt hlt h
    have h2 : S.projectedUnitValuation (u 2) < maxCoordValuation S.projectedUnitValuation u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.projectedUnitValuation.map_sub_lt h23 h3
    have key : ∀ j, S.projectedUnitValuation (u j) < maxCoordValuation S.projectedUnitValuation u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (u i))
    exact (key i).ne hi.symm
  have hU3EqMax : S.projectedUnitValuation (u 3) = maxCoordValuation S.projectedUnitValuation u := hU1EqU3_3.symm.trans hM1
  have hSmall48 : S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 1) := hlt.trans_eq hM1.symm
  have hReindexEqSelf : orderWithinPairs S.projectedUnitValuation u = u := by
    have n1 : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have hNotU3LtU2 : ¬ S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) := not_lt.mpr ((hle 2).trans hU3EqMax.ge)
    unfold orderWithinPairs; simp only [n1, hNotU3LtU2, ↓reduceIte]; rfl
  rw [hReindexEqSelf] at hConditionalEstimate
  have hIndexJ := (hConditionalEstimate hU3EqMax).2.2.2.2
  simp only [hSmall48, ↓reduceIte] at hIndexJ
  rw [hx1, mul_one] at hIndexJ
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hbNeZero23 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hne0 := hNonzero 0
  have hne1 := hNonzero 1
  have hPairingU3 := hNonzero 3
  have hRatioDeriv : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, logDeriv2, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at hIndexJ
    exact hThetaNe22 hIndexJ.symm
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hTwoValNeZero : S.projectedUnitValuation 2 ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr hTwoNe2
  have hTwoValLtOne : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hKeyIdentity : u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [scaledPairSumHalfSymbol, halfSymbol, symbol, lam, logDeriv2]
    field_simp
    ring
  have hCorrectionSqEq : S.projectedUnitValuation (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.projectedUnitValuation 2 ^ 2 * Θ := by
    rw [hKeyIdentity, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 hTwoValNeZero)] at hIndexJ
    rw [hIndexJ, mul_comm]
  have hRatioMulDiff : normalizedLogDerivRatio D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have hDerivEq := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at hDerivEq
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination hDerivEq
    simp only [normalizedLogDerivRatio, lam, logDeriv2]
    rw [hY]
    field_simp
    ring
  have hyc : mixedQuadraticCorrection D S.δ0 u 0 = S.δ0 (normalizedLogDerivRatio D u) - S.δ0 (u 1 / u 3) * D (normalizedLogDerivRatio D u) / D (u 1 / u 3) := by
    simp only [mixedQuadraticCorrection, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have hThetaLtOne3 : Θ < 1 := hThetaBound20
  have hLtOneOfSqLt : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans hThetaLtOne3)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with hBNe16
  set t := normalizedLogDerivRatio D u with htd
  set β := D b / lam D u with hBeta2
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have hNEq : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [hNEq t, hNEq β, hNEq b]
  rw [hNEq b] at hCorrectionSqEq
  have hb1 : S.projectedUnitValuation b < 1 := hLtOneOfSqLt _ hb
  have hSubBaseOne : S.projectedUnitValuation (x - b) = 1 := by rw [S.projectedUnitValuation.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have hSubBaseOneRev : S.projectedUnitValuation (b - x) = 1 := by rw [S.projectedUnitValuation.map_sub_swap, hSubBaseOne]
  have hxNe2 : x - b ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mp (by rw [hSubBaseOne]; exact one_ne_zero)
  have hNegXValOne : S.projectedUnitValuation (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have hNVanish : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self hRatioDeriv, mul_one, sub_self]
  have hDeltaAddBound : ∀ g h, S.projectedUnitValuation (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation g) (S.projectedUnitValuation h) :=
    fun g h => by have := S.generatorPencil2.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.projectedUnitValuation (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.projectedUnitValuation 2 * (S.projectedUnitValuation g * S.projectedUnitValuation h) :=
    fun g h => by have := S.generatorPencil2.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := path_neg_add_bound S.generatorPencil2
  have hMulTermSqLt : S.projectedUnitValuation (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact normalized_leibniz_defect_eq D S.δ0 x t (b - x)
    rw [e]
    refine valuation_sq_lt_scaled_threshold S.projectedUnitValuation hTwoValNeZero ?_ htA
    have := hmul t (b - x); rwa [hSubBaseOneRev, mul_one] at this
  have E2 : S.projectedUnitValuation (N (β + -b) - N β - N (-b)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact normalized_add_defect_eq D S.δ0 x β (-b)
    rw [e]
    refine valuation_sq_lt_scaled_threshold S.projectedUnitValuation hTwoValNeZero (hDeltaAddBound β (-b)) (max_sq_lt_of_both_sq_lt hβ ?_)
    rwa [Valuation.map_neg]
  have hNegAddSqLt : S.projectedUnitValuation (N (-b) + N b) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact normalized_neg_defect_eq D S.δ0 x b
    rw [e]
    exact valuation_sq_lt_scaled_threshold S.projectedUnitValuation hTwoValNeZero (hneg b) hb
  have hTMulSqLt : S.projectedUnitValuation (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact normalized_add_defect_eq D S.δ0 x b (-x)
    rw [e]
    refine valuation_sq_lt_scaled_threshold S.projectedUnitValuation hTwoValNeZero ?_ htA
    have h1 := hDeltaAddBound b (-x)
    rw [hNegXValOne, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.projectedUnitValuation 2)]
    exact mul_le_mul' le_rfl h1
  have hTNegAddSqLt : S.projectedUnitValuation (t * (N (-x) + N x)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact normalized_neg_defect_eq D S.δ0 x x
    rw [e]
    refine valuation_sq_lt_scaled_threshold S.projectedUnitValuation hTwoValNeZero ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.projectedUnitValuation 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.projectedUnitValuation (t * N b) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, hCorrectionSqEq]
    refine mul_lt_of_lt_one_left ?_ (htA.trans hThetaLtOne3)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 hTwoValNeZero) hThetaNe22)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [hRatioMulDiff, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have hErrorExpansion : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * hNVanish
  have hR : S.projectedUnitValuation ((b - x) * N t - (N β - N b)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    rw [hErrorExpansion]
    exact sub_sq_lt_of_both_sq_lt _ (sub_sq_lt_of_both_sq_lt _ (sub_sq_lt_of_both_sq_lt _ (sub_sq_lt_of_both_sq_lt _
      (add_sq_lt_of_both_sq_lt _ E2 hNegAddSqLt) E6) hTNegAddSqLt) hTMulSqLt) hMulTermSqLt
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, hSubBaseOne, div_one, one_mul]
  calc S.projectedUnitValuation ((b - x) * N t - (N β - N b)) ^ 4
        = (S.projectedUnitValuation ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.projectedUnitValuation 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u := hTop

theorem sq_lt_add_of_sq_lt {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem scaled_valuation_sq_bound {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem valuation_le_of_sub_sub_le {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem path_map_zero_of_mul {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem path_one_valuation_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem normalized_leibniz_defect_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem normalized_add_defect_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem log_deriv_neg_sum_div_log_deriv_inv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hRatioDeriv : D x ≠ 0) (hb : 1 + b ≠ 0) :
    logDeriv2 D (-(1 + b)) / logDeriv2 D x⁻¹ = -(D b / logDeriv2 D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [logDeriv2, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem inverse_normalization_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (hRatioDeriv : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / logDeriv2 D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / logDeriv2 D x) := by
  simp only [logDeriv2, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem normalized_deriv_neg_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem combine_unit_denominator_errors {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (residual5 nb correction4 baseValue n1 permRatio transformedTerm h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (correction4 - transformedTerm * baseValue - h * residual5) ^ 2 < T) (h2 : w (nb + correction4) ^ 2 < T)
    (h3 : w (transformedTerm * (baseValue - n1 - permRatio)) ^ 2 < T) (h4 : w (transformedTerm * n1) ^ 2 < T)
    (h5 : w (transformedTerm * permRatio) ^ 2 < T) (hPowBound44 : w (E * dt) ^ 2 < T) :
    w (residual5 + E * dt + nb / h) ^ 2 < T := by
  have e : residual5 + E * dt + nb / h = -(correction4 - transformedTerm * baseValue - h * residual5) / h + (nb + correction4) / h +
      -(transformedTerm * (baseValue - n1 - permRatio)) / h + -(transformedTerm * n1) / h + -(transformedTerm * permRatio) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine sq_lt_add_of_sq_lt w (sq_lt_add_of_sq_lt w (sq_lt_add_of_sq_lt w
    (sq_lt_add_of_sq_lt w (sq_lt_add_of_sq_lt w ?_ ?_) ?_) ?_) ?_) hPowBound44
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem base_swapped_term_approximation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    S.projectedUnitValuation ((mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < maxSwappedBound D
      S.projectedUnitValuation S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := ratio_base_and_direction_comparisons hu S hN hDataZ hT hM
  obtain ⟨hb2, -, hSpecBound, hDerivBoundAux⟩ := base_ratio_and_derivative_sq_bounds hu S hN hDataZ hT hM
  have hTFirst2 := hT.1
  obtain ⟨hLeadNe18, -, hThetaNe22, -, hThetaBound20, hOneCond, -⟩ := hN
  have ap := S.generatorPencil2
  have hTwoLtOne6 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoValNeZero3 : S.projectedUnitValuation 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hThetaLtOne3 : Θ ≤ 1 := hThetaBound20.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hValUThreeNe : S.projectedUnitValuation (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.projectedUnitValuation (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.projectedUnitValuation ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 hThetaLtOne3) (not_lt.mpr (one_le_pow₀ hc))
  have hU1EqU3_2 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq hValUThreeNe] at e
    exact e
  have hSumLtThird : S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.projectedUnitValuation (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr hValUThreeNe)
      _ = _ := one_mul _
  have hw0 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hU1EqU3_2]; exact hSumLtThird),
      Valuation.map_neg]
  have hValEq79 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hSumLtThird), Valuation.map_neg]
  have hnA : maxCoordValuation S.projectedUnitValuation u = S.projectedUnitValuation (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans hU1EqU3_2).le
      · exact hU1EqU3_2.le
      · exact hValEq79.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ 3)
  have hReindexEqSelf : orderWithinPairs S.projectedUnitValuation u = u := by
    have c1 : ¬ S.projectedUnitValuation (u 1) < S.projectedUnitValuation (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.projectedUnitValuation (u 3) < S.projectedUnitValuation (u 2) := by rw [hValEq79]; exact lt_irrefl _
    simp only [orderWithinPairs, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, hConditionalEstimate, -⟩ := hOneCond
  rw [hReindexEqSelf] at hL hConditionalEstimate
  have hLamEq10 : lam D u ≠ 0 := fun h => hLeadNe18 (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hRatioDeriv : D (u 1 / u 3) ≠ 0 := fun h => hLamEq10 (by simp only [lam, logDeriv2, h, zero_div])
  have h4 := (hConditionalEstimate (by rw [hnA])).2.2.2.1
  have hRatioValOne : S.projectedUnitValuation (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hRatioValOne, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le hTwoLtOne6.le)] at h4
  have hClosureValLeOne : S.projectedUnitValuation (normalizedHalfSymbol D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have hTwoNeZero8 : (2 : F) ≠ 0 := fun h => hTwoValNeZero3 (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have hNRatioEq : N (u 0 / u 1) = 2 * (u 0 / u 1) * normalizedHalfSymbol D S.δ0 u := by
    rw [hN]
    simp only [normalizedHalfSymbol, halfSymbol, symbol, lam, logDeriv2]
    field_simp
  have hNRatioBound : S.projectedUnitValuation (N (u 0 / u 1)) ≤ S.projectedUnitValuation 2 := by
    rw [hNRatioEq, Valuation.map_mul, Valuation.map_mul, hRatioValOne, mul_one]
    exact mul_le_of_le_one_right' hClosureValLeOne
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have hNOneBound3 : S.projectedUnitValuation (N 1) ≤ S.projectedUnitValuation 2 := hN1 ▸ path_one_valuation_le_two ap
  have hZeroCase6 : N 0 = 0 := by rw [hN, path_map_zero_of_mul ap, map_zero]; simp
  have hNVanish : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self hRatioDeriv, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have hInvRatioValOne : S.projectedUnitValuation (u 3 / u 1) = 1 := by rw [Valuation.map_div, hU1EqU3_2, div_self hValUThreeNe]
  have hNInvRatioBound : S.projectedUnitValuation (N (u 3 / u 1)) ≤ S.projectedUnitValuation 2 := by
    have hm := normalized_leibniz_defect_bound D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, hNVanish, mul_zero, sub_zero, hx1, hInvRatioValOne, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.projectedUnitValuation.map_sub_le hNOneBound3 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have hNProductBound : S.projectedUnitValuation (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.projectedUnitValuation 2 := by
    have ha := normalized_add_defect_bound D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [hRatioValOne, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.projectedUnitValuation.map_add_le (S.projectedUnitValuation.map_add_le ha hNRatioBound) hNOneBound3
  have hNSumRatioBound : S.projectedUnitValuation (N ((u 0 + u 1) / u 3)) ≤ S.projectedUnitValuation 2 := by
    have hm := normalized_leibniz_defect_bound D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [hInvRatioValOne, mul_one] at hm
    have hB : S.projectedUnitValuation ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.projectedUnitValuation 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans hNInvRatioBound
    have := valuation_le_of_sub_sub_le S.projectedUnitValuation (hm.trans (mul_le_of_le_one_right' hb1.le)) hNProductBound hB
    rwa [Valuation.map_mul, hInvRatioValOne, one_mul] at this
  have hInvRatioEq : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have hOnePlusValOne : S.projectedUnitValuation (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hbNeZero23 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at hOnePlusValOne
    exact zero_ne_one hOnePlusValOne
  have hU2RatioEq : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have hDerivFormula3 : normalizedLogDerivRatio D (swapPairs3 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := log_deriv_neg_sum_div_log_deriv_inv D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 hRatioDeriv hbNeZero23
    rw [← hU2RatioEq, ← hInvRatioEq] at this
    exact this
  have hg : mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0 = N (normalizedLogDerivRatio D (swapPairs3 u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (normalizedLogDerivRatio D (swapPairs3 u)) / lam D u) := by
    have := inverse_normalization_identity D S.δ0 (u 1 / u 3) (normalizedLogDerivRatio D (swapPairs3 u)) (normalizedHalfSymbol D S.δ0 (swapPairs3 u)) hx0 hRatioDeriv
    rw [← hInvRatioEq, ← hN] at this
    exact this
  have hE : S.projectedUnitValuation (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.projectedUnitValuation 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, hInvRatioValOne, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [hInvRatioEq]
      field_simp
      ring
    rw [e]
    exact S.projectedUnitValuation.map_sub_le (path_one_valuation_le_two ap) (by simpa using hm)
  rw [← hN, hg, hDerivFormula3]
  set b := (u 0 + u 1) / u 3 with hBNe16
  set β := D b / lam D u with hBeta2
  set h := 1 + b with hHAux6
  have hNegBetaDivVal : S.projectedUnitValuation (-β / h) = S.projectedUnitValuation β := by rw [Valuation.map_div, Valuation.map_neg, hOnePlusValOne, div_one]
  have hNegDivCancel : -β / h * h = -β := div_mul_cancel₀ _ hbNeZero23
  have hdt := normalized_deriv_neg_div D β h (lam D u) hbNeZero23 hLamEq10
    (by rw [hHAux6, map_add, Derivation.map_one_eq_zero, zero_add, hBeta2, div_mul_cancel₀ _ hLamEq10])
  have hDerivRatioBound2 : S.projectedUnitValuation β ^ 2 ≤ 1 := hSpecBound.le.trans hThetaLtOne3
  have hNegRatioDerivSq : S.projectedUnitValuation (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine sq_lt_add_of_sq_lt S.projectedUnitValuation ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, hOnePlusValOne, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hOnePlusValOne, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.projectedUnitValuation β ^ 2)]; exact mul_le_of_le_one_right' hDerivRatioBound2) hSpecBound
  have hSecondTerm2 : S.projectedUnitValuation (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have hm := normalized_leibniz_defect_bound D ap (u 1 / u 3) N hN (-β / h) h
    rw [hNegDivCancel, hNegBetaDivVal, hOnePlusValOne, mul_one] at hm
    exact scaled_valuation_sq_bound S.projectedUnitValuation hTwoValNeZero3 hm hSpecBound
  have hSumTerm : S.projectedUnitValuation (N β + N (-β)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have ha := normalized_add_defect_bound D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, hZeroCase6, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact scaled_valuation_sq_bound S.projectedUnitValuation hTwoValNeZero3 ha hSpecBound
  have hThirdTerm : S.projectedUnitValuation (-β / h * (N h - N 1 - N b)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    have ha := normalized_add_defect_bound D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine scaled_valuation_sq_bound S.projectedUnitValuation hTwoValNeZero3 ?_ hSpecBound
    rw [Valuation.map_mul, hNegBetaDivVal, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have hBetaNOneSqLt : S.projectedUnitValuation (-β / h * N 1) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    refine scaled_valuation_sq_bound S.projectedUnitValuation hTwoValNeZero3 ?_ hSpecBound
    rw [Valuation.map_mul, hNegBetaDivVal, mul_comm]
    exact mul_le_mul_of_nonneg_right hNOneBound3 zero_le
  have hBetaNbSqLt : S.projectedUnitValuation (-β / h * N b) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    refine scaled_valuation_sq_bound S.projectedUnitValuation hTwoValNeZero3 ?_ hSpecBound
    rw [Valuation.map_mul, hNegBetaDivVal, mul_comm]
    exact mul_le_mul_of_nonneg_right hNSumRatioBound zero_le
  have hLogDerivBound : S.projectedUnitValuation ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.projectedUnitValuation 2 ^ 2 * Θ := by
    refine scaled_valuation_sq_bound S.projectedUnitValuation hTwoValNeZero3 ?_ hNegRatioDerivSq
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := combine_unit_denominator_errors S.projectedUnitValuation (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    hbNeZero23 hOnePlusValOne hSecondTerm2 hSumTerm hThirdTerm hBetaNOneSqLt hBetaNbSqLt hLogDerivBound
  refine lt_of_lt_of_le ?_ hTFirst2
  have hFourthEqSquareSquare : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [hFourthEqSquareSquare, hFourthEqSquareSquare, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem scaled_determinant_cancellation {F : Type} [Field F] (u0 u1 uThree firstDeriv hBridgeAux ratioDeriv secondDeriv : F) (h1 : u1 ≠ 0)
    (h3 : uThree ≠ 0) (hs : u0 + u1 ≠ 0) (hD : ratioDeriv ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((firstDeriv * secondDeriv - hBridgeAux * ratioDeriv) / (u1 / uThree * ((u0 + u1) / uThree)) / 2) / (u1 * uThree))
      / (ratioDeriv / (u1 / uThree))) = -(hBridgeAux - firstDeriv * secondDeriv / ratioDeriv) := by
  field_simp
  ring

theorem valuation_add_fourth_le {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem valuation_add_fourth_lt {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem combine_fourth_power_approximations {F : Type} [Field F] (w : Valuation F Γ) (x b comparisonTerm commonDen f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (hIndexJ : J = -comparisonTerm) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (commonDen - comparisonTerm) / (x - b)) ^ 4 < Y)
    (hH : w (g + commonDen / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have hxNe2 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have hOneAddB : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (commonDen - comparisonTerm) = w (x * (commonDen - comparisonTerm) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have hDiffPowLe : w (commonDen - comparisonTerm) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (commonDen - comparisonTerm) / (x - b) = f + -(f - x * (commonDen - comparisonTerm) / (x - b)) := by ring
    rw [this]
    exact valuation_add_fourth_le w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have hKeyIdentity : w comparisonTerm ^ 4 ≤ Y := by
    rw [hIndexJ, w.map_neg] at hJY
    exact hJY
  have hDenPowLe : w commonDen ^ 4 ≤ Y := by
    have : commonDen = (commonDen - comparisonTerm) + comparisonTerm := by ring
    rw [this]
    exact valuation_add_fourth_le w _ _ Y hDiffPowLe hKeyIdentity
  have hbPowLtOne : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have hYPos : 0 < Y := zero_lt_iff.mpr hY
  have hStrict7 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left hYPos hbPowLtOne
  have hR : w (b * (commonDen - comparisonTerm) / (x - b) + commonDen * b / (1 + b)) ^ 4 < Y := by
    apply valuation_add_fourth_lt
    · rw [map_div₀, map_mul, hxb, div_one]
      exact hStrict7 _ hDiffPowLe
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact hStrict7 _ hDenPowLe
  have key : f + g - J = (f - x * (commonDen - comparisonTerm) / (x - b)) + (g + commonDen / (1 + b)) +
      (b * (commonDen - comparisonTerm) / (x - b) + commonDen * b / (1 + b)) := by
    rw [hIndexJ]
    field_simp
    ring
  rw [key]
  exact valuation_add_fourth_lt w _ _ Y (valuation_add_fourth_lt w _ _ Y hG hH) hR

theorem base_pair_sum_correction_error {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) {L Θ : Γ}
    (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) (hT : DeltaMaximumBounds u S Θ) (hM : HasNonconstantReduction u S) :
    S.projectedUnitValuation ((-(u 1 / u 3 * mixedQuadraticCorrection D S.δ0 u 0)) + (mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0) - (2 * (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam
      D u))) ^ 4 < maxSwappedBound D S.projectedUnitValuation S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := ratio_base_and_direction_comparisons hu S hN hDataZ hT hM
  have hC := (base_ratio_and_derivative_sq_bounds hu S hN hDataZ hT hM).1
  have hValEq79 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hb1 : S.projectedUnitValuation ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have hValUThreeNe : S.projectedUnitValuation (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.projectedUnitValuation (u 1) = S.projectedUnitValuation (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq hValUThreeNe).mp hx1
  have hlt : S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hValUThreeNe) hb1
  have hPairSum4 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.projectedUnitValuation.map_add_eq_of_lt_left (by rw [S.projectedUnitValuation.map_neg, h13]; exact hlt), S.projectedUnitValuation.map_neg]
  have h23 : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.projectedUnitValuation.map_add_eq_of_lt_left (by rw [S.projectedUnitValuation.map_neg, S.projectedUnitValuation.map_neg]; exact hlt),
      S.projectedUnitValuation.map_neg]
  have hReindexEqSelf : orderWithinPairs S.projectedUnitValuation u = u := by simp [orderWithinPairs, hPairSum4, h23]
  have hRatioDeriv : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [hReindexEqSelf, show lam D u = 0 by simp [lam, logDeriv2, h0], map_zero] at hL
    exact hN.1 hL.symm
  have hIndexJ : 2 * (u 1 * scaledPairSumHalfSymbol D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have hTwoNe2 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [scaledPairSumHalfSymbol, halfSymbol, symbol, lam, logDeriv2]
    exact scaled_determinant_cancellation _ _ _ _ _ _ _ hu1 hu3 hs hRatioDeriv hTwoNe2
  have hB := (base_and_direction_fourth_identities hu S hN hDataZ hT hM).1
  have hF := (correction_bound_and_direction_scaling hu S hN hDataZ hT hM).1
  have hf : S.projectedUnitValuation (-(u 1 / u 3 * mixedQuadraticCorrection D S.δ0 u 0)) ^ 4 ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u := by
    rw [← hB]
    unfold maxSwappedBound
    exact le_max_left _ _
  have hTFirst2 : maxSwappedBound D S.projectedUnitValuation S.δ0 u ≠ 0 := by
    have h2 : S.projectedUnitValuation 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact combine_fourth_power_approximations S.projectedUnitValuation (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ hTFirst2 hx1 hb1 hIndexJ hf hF
    (base_first_term_approximation hu S hN hDataZ hT hM) (base_swapped_term_approximation hu S hN hDataZ hT hM)

theorem dim_order_mul6 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' ∧ secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem dim_order_one5 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [size2, secondaryOrder] <;> rfl

theorem dim_order_pow4 {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    size2 (γ ^ n) = n * size2 γ ∧ secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  induction n with
  | zero => simpa using dim_order_one5
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := dim_order_mul6 (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_iff_dim_lt_or_order_gt3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ size2 γ < size2 γ' ∨ (size2 γ = size2 γ' ∧ secondaryOrder γ' < secondaryOrder γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem direction_lt_of_base_lt_of_ne_zero {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.projectedUnitValuation h < S.projectedUnitValuation g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [lt_iff_dim_lt_or_order_gt3 (S.projectedUnitValuation.ne_zero_iff.mpr hh) (S.projectedUnitValuation.ne_zero_iff.mpr hg), S.real2, S.real2] at hlt
  rw [lt_iff_dim_lt_or_order_gt3 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem exists_max_direction_of_small_term {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (x firstTerm4 hUZeroLt target12 : F) (fd localApprox : S.Dir → F) (a b : S.Dir → Γ) (a0 secondBound : Γ)
    (hx1 : S.projectedUnitValuation x = 1) (hxc : ∀ c : K, ¬ S.projectedUnitValuation (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.projectedUnitValuation firstTerm4 ^ 4) (hbNeZero23 : secondBound = S.projectedUnitValuation hUZeroLt ^ 4) (hM : max a0 secondBound ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (localApprox d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 secondBound)
    (hApprox2 : ∀ d, S.projectedUnitValuation (fd d - firstTerm4) ^ 4 < max a0 secondBound ∧ S.projectedUnitValuation (localApprox d - hUZeroLt) ^ 4 < max a0 secondBound)
    (hR : S.projectedUnitValuation (firstTerm4 + hUZeroLt - target12) ^ 4 < max a0 secondBound)
    (hIndexJ : S.projectedUnitValuation target12 ^ 4 < max a0 secondBound) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 secondBound) ∨ (1 < S.w d x ∧ b d = max a0 secondBound) := by
  set M := max a0 secondBound with hMDef
  have hPowFourLtIff : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.projectedUnitValuation (firstTerm4 + hUZeroLt) ^ 4 < M := by
    have hle : S.projectedUnitValuation (firstTerm4 + hUZeroLt) ≤ max (S.projectedUnitValuation (firstTerm4 + hUZeroLt - target12)) (S.projectedUnitValuation target12) := by
      have := S.projectedUnitValuation.map_add (firstTerm4 + hUZeroLt - target12) target12
      rwa [sub_add_cancel] at this
    rcases le_total (S.projectedUnitValuation (firstTerm4 + hUZeroLt - target12)) (S.projectedUnitValuation target12) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hIndexJ
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.projectedUnitValuation firstTerm4 = S.projectedUnitValuation hUZeroLt := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.projectedUnitValuation hUZeroLt ^ 4 := by
        rw [hMDef, ha0, hbNeZero23]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.projectedUnitValuation firstTerm4 ^ 4 := by
        rw [hMDef, ha0, hbNeZero23]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.projectedUnitValuation firstTerm4 ^ 4 := by rw [hMDef, ha0, hbNeZero23, hfg, max_self]
  have hMg : M = S.projectedUnitValuation hUZeroLt ^ 4 := by rw [hMf, hfg]
  have hNeZero2 : firstTerm4 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : hUZeroLt ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have hxNeZero : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have hxDimZero : ∀ d, size2 (S.w d x) = 0 := fun d => by rw [S.size, hx1, dim_order_one5.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d firstTerm4 := fun d => by
    have h0 : S.projectedUnitValuation (fd d - firstTerm4) < S.projectedUnitValuation firstTerm4 := (hPowFourLtIff _ _).mp (by rw [← hMf]; exact (hApprox2 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (direction_lt_of_base_lt_of_ne_zero S hNeZero2 h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d hUZeroLt = S.w d firstTerm4 := fun d => by
    have h0 : S.projectedUnitValuation (firstTerm4 + hUZeroLt) < S.projectedUnitValuation firstTerm4 := (hPowFourLtIff _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (firstTerm4 + hUZeroLt) < S.w d (-firstTerm4) := by
      rw [Valuation.map_neg]
      exact direction_lt_of_base_lt_of_ne_zero S hNeZero2 h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : firstTerm4 + hUZeroLt + -firstTerm4 = hUZeroLt := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (localApprox d) = S.w d firstTerm4 := fun d => by
    have h0 : S.projectedUnitValuation (localApprox d - hUZeroLt) < S.projectedUnitValuation hUZeroLt := (hPowFourLtIff _ _).mp (by rw [← hMg]; exact (hApprox2 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (direction_lt_of_base_lt_of_ne_zero S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d firstTerm4 ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hNeZero2
  have hMDimOrder : size2 M = 4 * size2 (S.projectedUnitValuation firstTerm4) ∧ secondaryOrder M = 0 := by
    have e := dim_order_pow4 (S.projectedUnitValuation.ne_zero_iff.mpr hNeZero2) 4
    rw [hMf, e.1, e.2, S.real2]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ size2 (a d) = size2 M ∧
      (S.w d x ≤ 1 → secondaryOrder (a d) + 2 * secondaryOrder (S.w d x) = 4 * secondaryOrder (S.w d firstTerm4)) ∧
      secondaryOrder (S.w d x) ≤ 2 * secondaryOrder (S.w d firstTerm4) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr hxNeZero
    have hMaxNeZero : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have haNeZero : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have hBNe16 : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := dim_order_mul6 (mul_ne_zero haNeZero (pow_ne_zero 2 hX)) (pow_ne_zero 2 hMaxNeZero)
    have e2 := dim_order_mul6 haNeZero (pow_ne_zero 2 hX)
    have hValFactor := dim_order_pow4 hX 2
    have hFourthEqSquareSquare := dim_order_pow4 hMaxNeZero 2
    have hPowDiv := dim_order_pow4 (hF d) 4
    have hOrderMul := dim_order_mul6 hBNe16 (pow_ne_zero 2 hMaxNeZero)
    have la := congrArg size2 ha
    have hOrderA := congrArg secondaryOrder ha
    have lb := congrArg size2 hb
    have hOrderB := congrArg secondaryOrder hb
    rw [e1.1, e2.1, hValFactor.1, hFourthEqSquareSquare.1, hPowDiv.1] at la
    rw [e1.2, e2.2, hValFactor.2, hFourthEqSquareSquare.2, hPowDiv.2] at hOrderA
    rw [hOrderMul.1, hFourthEqSquareSquare.1, hPowDiv.1] at lb
    rw [hOrderMul.2, hFourthEqSquareSquare.2, hPowDiv.2] at hOrderB
    have hlm : size2 (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, hxDimZero]
      · rw [max_eq_left h, dim_order_one5.1]
    rw [hlm, hxDimZero, S.size] at la
    rw [hlm, S.size] at lb
    have hla : size2 (a d) = size2 M := by
      rw [hMDimOrder.1]
      push_cast at la
      linarith
    have hlb : size2 (b d) = size2 M := by
      rw [hMDimOrder.1]
      push_cast at lb
      linarith
    have hOrderANonneg : 0 ≤ secondaryOrder (a d) := by
      have := order_antitone_of_dim_eq haNeZero hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [hMDimOrder.2] at this
    have hOrderBNonneg : 0 ≤ secondaryOrder (b d) := by
      have := order_antitone_of_dim_eq hBNe16 hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [hMDimOrder.2] at this
    push_cast at hOrderA hOrderB
    refine ⟨haNeZero, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, dim_order_one5.2] at hOrderA
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, dim_order_one5.2] at hOrderA
        linarith
      · rw [max_eq_right h] at hOrderB
        linarith
  have heq := order_eq_twice_of_le_twice S firstTerm4 x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (exists_orders_of_both_signs S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr hxNeZero
  have hlt : S.w d x < 1 := by
    rw [lt_iff_dim_lt_or_order_gt3 hX one_ne_zero, hxDimZero, dim_order_one5.1, dim_order_one5.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have hOrderAZero : secondaryOrder (a d) = 0 := by linarith
  exact eq_of_dim_eq_order_eq (key d).1 hM (key d).2.1 (by rw [hOrderAZero, hMDimOrder.2])

theorem dim_le_of_le15 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    size2 γ ≤ size2 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem lt_of_dim_lt9 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (dim_le_of_le15 h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem direction_lt_of_base_lt5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hlt : S.projectedUnitValuation g < S.projectedUnitValuation h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have hHValNeZero : S.projectedUnitValuation h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mp hHValNeZero
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.projectedUnitValuation g ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hg
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases lt_or_eq_of_le (dim_le_of_le15 hg0 hHValNeZero hlt.le) with h1 | h1
    · exact h1
    · exact absurd (eq_of_dim_eq_order_eq hg0 hHValNeZero h1 (by rw [S.real2, S.real2])) hlt.ne
  apply lt_of_dim_lt9 ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem lt_of_fourth_lt_fourth {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem fourth_eq_sq_sq (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem add_fourth_lt_of_both_lt {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem exists_max_direction_of_scaling {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (x firstTerm4 hUZeroLt target12 : F) (fd localApprox : S.Dir → F) (a b : S.Dir → Γ) (a0 secondBound : Γ)
    (hx1 : S.projectedUnitValuation x = 1) (hxc : ∀ c : K, ¬ S.projectedUnitValuation (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.projectedUnitValuation firstTerm4 ^ 4) (hbNeZero23 : secondBound = S.projectedUnitValuation hUZeroLt ^ 4) (hM : max a0 secondBound ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (localApprox d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 secondBound)
    (hApprox2 : ∀ d, S.projectedUnitValuation (fd d - firstTerm4) ^ 4 < max a0 secondBound ∧ S.projectedUnitValuation (localApprox d - hUZeroLt) ^ 4 < max a0 secondBound)
    (hR : S.projectedUnitValuation (firstTerm4 + hUZeroLt - target12) ^ 4 < max a0 secondBound)
    (approx10 : S.Dir → F) (hIndexJ : S.projectedUnitValuation target12 ^ 4 = max a0 secondBound)
    (hScaled17 : ∀ d, S.w d x < 1 → S.w d (approx10 d) ^ 2 = S.projectedUnitValuation target12 ^ 2 * S.w d x)
    (hApproxBound12 : ∀ d, S.projectedUnitValuation (approx10 d - target12) ^ 4 < max a0 secondBound) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 secondBound) ∨ (1 < S.w d x ∧ b d = max a0 secondBound) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have hValNeZero : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have hApproxValEq : ∀ d, S.projectedUnitValuation (approx10 d) = S.projectedUnitValuation target12 := by
    intro d
    have h1 : S.projectedUnitValuation (approx10 d - target12) < S.projectedUnitValuation target12 := lt_of_fourth_lt_fourth (by rw [hIndexJ]; exact hApproxBound12 d)
    have h2 := S.projectedUnitValuation.map_add_eq_of_lt_left h1
    rwa [show target12 + (approx10 d - target12) = approx10 d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (approx10 d) ^ 4 = max a0 secondBound * S.w d x ^ 2 := by
    intro d hd
    rw [fourth_eq_sq_sq, hScaled17 d hd, mul_pow, ← fourth_eq_sq_sq, hIndexJ]
  have hStrict7 : ∀ d e, S.projectedUnitValuation e ^ 4 < max a0 secondBound → S.w d e < S.w d (approx10 d) := by
    intro d e he
    apply direction_lt_of_base_lt5 S _ d
    rw [hApproxValEq d]
    exact lt_of_fourth_lt_fourth (by rw [hIndexJ]; exact he)
  obtain ⟨⟨dp, hPosOrder⟩, ⟨negDirection, hNegOrder⟩⟩ := exists_orders_of_both_signs S x hx1.le hxc
  have hxz : S.w negDirection x < 1 := by
    by_contra hc
    have h1 := order_antitone_of_dim_eq (S.projectedUnitValuation.ne_zero_iff.mpr hx0) (hValNeZero negDirection) (S.size negDirection x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.real2] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := order_antitone_of_dim_eq (hValNeZero dp) (S.projectedUnitValuation.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.real2] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 secondBound) with hMaxEq18 | hMaxEq18
  ·
    have hGPowEq : S.projectedUnitValuation hUZeroLt ^ 4 = max a0 secondBound := by rw [← hbNeZero23]; exact hMaxEq18
    have hg0 : S.projectedUnitValuation hUZeroLt ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at hGPowEq
      exact hM hGPowEq.symm
    have hGNeZero : hUZeroLt ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (localApprox d) = S.w d hUZeroLt := by
      intro d
      have h1 : S.projectedUnitValuation (localApprox d - hUZeroLt) < S.projectedUnitValuation hUZeroLt := lt_of_fourth_lt_fourth (by rw [hGPowEq]; exact (hApprox2 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (direction_lt_of_base_lt5 S h1 d)
      rwa [show hUZeroLt + (localApprox d - hUZeroLt) = localApprox d by ring] at h2
    have hP : ∀ d, S.w d hUZeroLt ^ 4 ≤ max a0 secondBound * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (approx10 d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.projectedUnitValuation (fd d + localApprox d - approx10 d) ^ 4 < max a0 secondBound := by
          have e : fd d + localApprox d - approx10 d =
              (fd d - firstTerm4) + ((localApprox d - hUZeroLt) + ((firstTerm4 + hUZeroLt - target12) + -(approx10 d - target12))) := by ring
          rw [e]
          exact add_fourth_lt_of_both_lt _ (hApprox2 d).1 (add_fourth_lt_of_both_lt _ (hApprox2 d).2
            (add_fourth_lt_of_both_lt _ hR (by rw [Valuation.map_neg]; exact hApproxBound12 d)))
        have hFibreLeTheta : S.w d (localApprox d) ≤ S.w d (approx10 d) := by
          have e : localApprox d = (approx10 d - fd d) + (fd d + localApprox d - approx10 d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (hStrict7 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le hFibreLeTheta 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have hBNe16 : b dp ≠ max a0 secondBound := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 secondBound := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) hBNe16
    have hstrict : S.w dp hUZeroLt ^ 4 < max a0 secondBound * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (hValNeZero dp)))
    have hy : hUZeroLt ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 hGNeZero) hx0
    have hconv : ∀ d, S.w d (hUZeroLt ^ 2 / x) ≤ S.projectedUnitValuation (hUZeroLt ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (hValNeZero d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← fourth_eq_sq_sq, mul_pow, ← fourth_eq_sq_sq, hGPowEq]
      exact hP d
    have hFlat := flat S _ hy hconv
    have hlt : S.w dp (hUZeroLt ^ 2 / x) < S.projectedUnitValuation (hUZeroLt ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (hValNeZero dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← fourth_eq_sq_sq, mul_pow, ← fourth_eq_sq_sq, hGPowEq]
      exact hstrict
    exact absurd (hFlat dp) hlt.ne
  ·
    refine ⟨negDirection, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.projectedUnitValuation (-hUZeroLt) ^ 4 < max a0 secondBound := by rw [Valuation.map_neg, ← hbNeZero23]; exact hMaxEq18
    have hE : S.projectedUnitValuation (fd negDirection - approx10 negDirection) ^ 4 < max a0 secondBound := by
      have e : fd negDirection - approx10 negDirection = (fd negDirection - firstTerm4) + ((firstTerm4 + hUZeroLt - target12) + (-hUZeroLt + -(approx10 negDirection - target12))) := by
        ring
      rw [e]
      exact add_fourth_lt_of_both_lt _ (hApprox2 negDirection).1 (add_fourth_lt_of_both_lt _ hR (add_fourth_lt_of_both_lt _ hg
        (by rw [Valuation.map_neg]; exact hApproxBound12 negDirection)))
    have hf : S.w negDirection (fd negDirection) = S.w negDirection (approx10 negDirection) := by
      have h1 := (S.w negDirection).map_add_eq_of_lt_left (hStrict7 negDirection _ hE)
      rwa [show approx10 negDirection + (fd negDirection - approx10 negDirection) = fd negDirection by ring] at h1
    have h2 := (hab negDirection).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx negDirection hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (hValNeZero negDirection)) h2

end exists_direction_attaining_base_max

theorem exists_direction_attaining_base_max : SymmetricMaximizerExit := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hDataZ hT hM
  obtain ⟨hx1, hxc, hdir⟩ := exists_direction_attaining_base_max.ratio_base_and_direction_comparisons hu S hN hDataZ hT hM
  obtain ⟨ha0, hbNeZero23, hab⟩ := exists_direction_attaining_base_max.base_and_direction_fourth_identities hu S hN hDataZ hT hM
  have hDf := exists_direction_attaining_base_max.base_fourth_bounds_for_direction_errors hu S hN hDataZ hT hM
  have hDirSpec := exists_direction_attaining_base_max.swapped_direction_error_fourth_lt hu S hN hDataZ hT hM
  obtain ⟨baseDirection, hScaled17⟩ := exists_direction_attaining_base_max.correction_bound_and_direction_scaling hu S hN hDataZ hT hM
  have hR := exists_direction_attaining_base_max.base_pair_sum_correction_error hu S hN hDataZ hT hM
  have hTFirst2 : maxSwappedBound D S.projectedUnitValuation S.δ0 u ≠ 0 := by
    have h2 : S.projectedUnitValuation 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ orderedDeltaFourthPowerValue D (S.w d) (S.δ d) u = maxSwappedBound D S.projectedUnitValuation S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ orderedDeltaFourthPowerValue D (S.w d) (S.δ d) (swapPairs3 u) = maxSwappedBound D S.projectedUnitValuation S.δ0 u) := by
    rcases lt_or_eq_of_le baseDirection with hlt | heq
    · exact exists_direction_attaining_base_max.exists_max_direction_of_small_term S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * mixedQuadraticCorrection D (S.δ d) u 0))
        (fun d => mixedQuadraticCorrection D (S.δ d) (swapPairs3 u) 0) (fun d => orderedDeltaFourthPowerValue D (S.w d) (S.δ d) u)
        (fun d => orderedDeltaFourthPowerValue D (S.w d) (S.δ d) (swapPairs3 u)) _ _ hx1 hxc ha0 hbNeZero23 hTFirst2 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, hDirSpec d⟩) hR hlt
    · exact exists_direction_attaining_base_max.exists_max_direction_of_scaling S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * mixedQuadraticCorrection D (S.δ d) u 0))
        (fun d => mixedQuadraticCorrection D (S.δ d) (swapPairs3 u) 0) (fun d => orderedDeltaFourthPowerValue D (S.w d) (S.δ d) u)
        (fun d => orderedDeltaFourthPowerValue D (S.w d) (S.δ d) (swapPairs3 u)) _ _ hx1 hxc ha0 hbNeZero23 hTFirst2 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, hDirSpec d⟩) hR (fun d => 2 * (u 1 * scaledPairSumHalfSymbol D (S.δ d) u / lam D u)) heq hScaled17
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨swapPairs3 u, by simp, d, ?_, hy⟩
    simpa [swapPairs3] using (hdir d).2.mpr hx

end ArithmeticCore.QuadrilateralBound
