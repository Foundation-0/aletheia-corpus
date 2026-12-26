/- Reading edition
Defines two uniform statements about good primes of number fields giving growth parameters
with spread gain and rescaled spread bounds, proves the first from prerequisites and
derives the second.
-/

import P.SurfaceInequalities.G.GeneratorGrowthAndBasisRefinement

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

def uniformSpreadGainStatement : Prop := ∀ d J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ForallCurveData fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : PrimeUniformizerData F) (X : Frame Qbar K) (s r N g n₀ n₁ : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → SpreadIndex g J), SectionPairData C X b N →
  AdmissibleCoords F b u η → genus2 Qbar K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)) →
  HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ HasAdmissibleGenerators C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    IsShortOffDiagonal g n₀ n₁ c q (A * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, IsCompatible6 v l → ∀ k,
      ApproximationCondition v X b n₀ n₁ (changeBasisFamily e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        ValuationSeparation2 v X n₀ n₁ (changeBasisFamily e (c k)) (up q) (κ l).ν (κ l).m 0

def rescaledSpreadBoundStatement : Prop := ∀ d N₀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ForallCurveData fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : PrimeUniformizerData F) (X : Frame Qbar K) (s r g n₀ n₁ : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), SectionPairData C X b N₀ → AdmissibleCoords F b u η → genus2 Qbar K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)) →
  HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N₀ B → (∀ l, SpreadPenaltyBound C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    IsShortOffDiagonal g n₀ n₁ c q (A * (B + ht b + logAbsDiscriminant2 F + 1)) ∧ ∀ (v : AbsoluteValue Qbar ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * logSupDividedDifferenceDet v b u r ≤ t * (R l * logAbsNorm l + (2 * g - 2) * (P.ramificationIndex l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : Qbar) = 1 ∧ ∃ k, HasRescaledSpreadBound v X b n₀ n₁ (changeBasisFamily e (c k)) (up q) J u
          (t * (R l * logAbsNorm l + (2 * g - 2) * (P.ramificationIndex l - Real.log (l N₀.factorial))))

theorem uniform_spread_gain_holds (pl : PlaceProperties) (V : Val.BoxEstimates) (hF : MainInputs2) (cg : GrowthParametersAtPlace) (frobeniusLemma : GoodGeneratorGrowthClaim) (lm : ApproximateBasisRefinementClaim) :
    uniformSpreadGainStatement := by
  intro d J
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨A * (J + 2), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν hLevel31 hmo hgen hg h₀ h₁ hodd hDim16 ⟨κ, hκ, hPosBounds, hValPos⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using hPosBounds ∅
  have hn : 0 ≤ ∑ l ∈ S, logAbsNorm l := Finset.sum_nonneg fun l _ => (P.log_abs_norm_pos5 l).le
  have hNonneg : 0 ≤ (J : ℝ) * (B + logAbsDiscriminant2 F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, logAbsNorm l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) logAbsNorm fun l _ =>
      ⟨(P.log_abs_norm_pos5 l).le, fun _ => (P.place_uniformizer_lt_one l).le.trans (Real.one_le_exp (P.log_abs_norm_pos5 l).le)⟩
    have hHeightLe47 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have hzBound11 := hz l hl ()
      rw [← P.size] at hzBound11
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have hAddLe2 := l.add_le (z ()) (P.π l - z ())
      have hSymm : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right hzBound11.le] at y2
      rw [add_sub_cancel, hSymm] at hAddLe2
      exact le_antisymm y2 ((le_max_iff.1 hAddLe2).resolve_right hzBound11.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans hHeightLe47, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.place_uniformizer_pos l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans hHeightLe47, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * logAbsNorm l))) →
          (∀ w ∈ auxiliaryWeights n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, IsCompatible6 v l → ⇑v = valuationReal β →
            Good β X b (auxiliaryWeights n₀ n₁) (changeBasisFamily e c) (ν l).ν ∧ ValuationSeparation2 v X n₀ n₁ (changeBasisFamily e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, hWitness, ht, ev, hEval⟩ := hValPos l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have hModel := frobeniusLemma F K n C X s N g _ b l _ G hLevel31 hgen hg (fun w => mem_three_point_weights h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) hLevel31.branch hgen hg (fun w => mem_three_point_weights h₀ h₁)
      (by simp [auxiliaryWeights]) hDim16 (fun w hw => (g1 w (mem_three_point_weights h₀ h₁ hw)).2) hModel hWitness ht ev hEval
    have lq : l q < 1 := hq'' l hl ▸ P.place_uniformizer_lt_one l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨adjPair, hkAddTwo, hLower⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨adjPair, fun v β hWitness hβ => ⟨hkAddTwo v β hWitness hβ, uniform_spread_gain_of_admissible hWitness.1 (b := b) ((hWitness.apply_up_lt_one_iff q).2 lq).le (ν l).m_le_succ
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (hModel v β hWitness hβ).controlled_approx_of_same_point _ (by simp [auxiliaryWeights]))
      (hβ ▸ (hkAddTwo v β hWitness hβ).controlled_approx_of_same_point _ (by simp [auxiliaryWeights])) (by simpa only [map_pow] using hLower v hWitness)
      (g2 n₀ n₁ h₀ h₁ hodd q v hWitness lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * logAbsNorm l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.log_abs_norm_pos5 l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have hHeightLe47 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) := fun w => by
    have hzBound11 := hPosBounds S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (hHeightLe47 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (hHeightLe47 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v hWitness k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.init3 Qbar v (abs_nat_cast_le_one hWitness.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l hLevel31 hmo (by omega) hodd hWitness hβ hq
    (hq'' l hl ▸ P.place_uniformizer_lt_one l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β hWitness hβ).1, ((h3 l hl).2 v β hWitness hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.hFixed66, hγ, hDim16 w hw i γ hγ]

theorem rescaled_spread_bound_of_gain (pl : PlaceProperties) (hAtom2 : PointPrerequisites) (ce : uniformSpreadGainStatement) : rescaledSpreadBoundStatement := by
  intro d N₀ J
  obtain ⟨A, hA, hce⟩ := ce d J
  choose Cb hCbNonneg2 hCbSpec using fun s => hAtom2.seriesBound2 d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => hCbNonneg2 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R hLevel31 hmo hgen hg h₀ h₁ hodd hDim16 hRange hR
  obtain ⟨S₀, hS0Sub, hS0Bound⟩ := hCbSpec s F hd b hLevel31.points
  have hν : ∀ l, ∃ κ : SpreadIndex g J, R l < 2 * g - 2 → HasAdmissibleGenerators C X g l κ.ν κ.m ∧ κ.rescalingBound ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, hcBound⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν hLevel31 hmo hgen hg h₀ h₁ hodd hDim16 hRange
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, logAbsNorm l + logAbsDiscriminant2 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + logAbsDiscriminant2 F + 1) := by
    have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := hRange; simpa using h ∅
    have hzBound11 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => hCbNonneg2 s) (Finset.mem_range.2 (by have := hLevel31.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.log_abs_norm_pos5 l).le).trans hS0Sub
    have hAddLe2 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + logAbsDiscriminant2 F + 1) :=
      mul_le_mul hzBound11 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce hCbSpec
  intro v l t hWitness ht e
  have ha : IsCompatible6 v l := ⟨hWitness, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := hAtom2.pole v s r b u
  obtain ⟨p2, hp2Spec⟩ := p2 hWitness _ (P.prime l).ne_zero (hmo.fin v hWitness _ (P.prime l) (ha.natCast_lt_one_of_place_lt_one (P.lt l)))
  have hn := P.log_abs_norm_pos5 l
  have hr := P.log_uniformizer_div_prime_nonneg l
  have hFactPos : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.apply_le_one _).1 (by simpa using abs_nat_cast_le_one hWitness N₀.factorial)
  have hN := Real.log_nonpos hFactPos.le hN1
  have hRDigitNonneg : 0 ≤ R l * logAbsNorm l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.alpha_le_one)) (mul_nonneg zero_le_three κ.z_nonneg)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.ramificationIndex l) := by
    rw [e, PrimeUniformizerData.ramificationIndex, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.place_uniformizer_pos l) (P.place_prime_pos l)), mul_comm]
  have all : logSupDividedDifferenceDet v b u 1 ≤ t * (P.ramificationIndex l + logAbsNorm l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.ramificationIndex l + logAbsNorm l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.place_prime_pos l), up, map_natCast (algebraMap F Qbar)] at this
      rw [this, P.log_uniformizer_div_prime_eq]; congr 1; ring
    have := hp2Spec a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have hMulNonneg := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have hMulNonnegT := mul_nonneg ht.le hRDigitNonneg
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log hFactPos (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases hMem166 : l ∈ S₀
  swap
  · have h1 := hS0Bound l hMem166 v ha
    have h2 := hAtom2.unit F P s r b u η v l hLevel31.points hmo ha h1
    have h3 : logSupDividedDifferenceDet v b u r ≤ t * P.ramificationIndex l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [dividedDifference4, hπ, (Real.exp_pos _).le]
      · rw [dividedDifference4, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (hWitness _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := hcBound l (Finset.mem_filter.2 ⟨hMem166, c1, c2⟩)
  obtain ⟨h3, hLogExp⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.natCast_eq_one_of_place_eq_one c2, _, ν l, _, by positivity, h3, hLogExp, ?_⟩
  have h4 : localContribution2 v (up q) = t * logAbsNorm l := by
    rw [localContribution2, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have hAlphaNonneg := mul_nonneg (sub_nonneg.2 (ν l).alpha_le_one) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have hMaxLe : max (t * P.ramificationIndex l) (logSupDividedDifferenceDet v b u 1 - (ν l).α * (t * logAbsNorm l)) ≤ t * P.ramificationIndex l + (1 - (ν l).α) * (t * logAbsNorm l) :=
    max_le (by linarith) (by linarith)
  have hMulLeLeft := mul_le_mul_of_nonneg_left hMaxLe hχ
  rw [SpreadIndex.rescalingBound] at h5
  rw [h4]
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
