/- Reading edition
Combines path-step estimates, covering and uniformization inputs to prove separated-set
and monodromy statements, and gives an explicit exponent dominating cubic and binomial
expressions in X.
-/

import P.AdditionalResults.C.CardinalityBoundsForPairs
import P.Siegel.S.SeparatedZeroSetsMonodromyStatements
import P.Siegel.S.SiegelComparisonAndSliceStatements
import P.Siegel.O.OverlapChainLengthEstimates
import P.Siegel.D.DiscChainEncodingProofs
import P.Siegel.S.SymplecticEntryBounds
import P.Siegel.P.ParameterSelectionInequalities
import P.Siegel.E.ElementaryExponentDominationLemmas
set_option autoImplicit false
noncomputable section
section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
theorem separated_sets_step_bound : ProductModelCriterion → DiagonalJoinBound := by
  intro hSum R₀ hR
  refine ⟨80804, GrowthBounds.le_E_one_of_Le hR (GrowthBounds.Le.of_le2 (by norm_num) (GrowthBounds.Le.add (GrowthBounds.Le.of_nat2 le_rfl) (GrowthBounds.Le.of_nat2 le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY hYBound30 hρ ht hk => ?_⟩
  have hOneLeInv : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have hDivEq8 : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have hEtaPos : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have hOneLe : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) hOneLeInv) hOneLeInv
      have hLogBound : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have hLineBound : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → RelChain (IsNearPair P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact hSum P a u η _ x k₁ hP hn hu hEtaPos (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := hSum P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) hEtaPos
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have hNetwork : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → IsNearPair P s s' := fun s s' hs hd => by
    refine near_of_dist_le_eleventh hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have hZeroFar : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, hJGap⟩ := card_avoiding_permutations_bound hP (fun p => p.im - t.im) η hEtaPos
  obtain ⟨i, hi, hIGap⟩ := card_avoiding_permutations_bound hP (fun p => p.re) η hEtaPos
  have hy := small j hj
  have hx := small i hi
  have hJNonneg : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy hJNonneg hJGap
  generalize 2 * i * η = x at hx x0 hIGap
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg hJNonneg]
  have hNormX : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have hTImBound := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : IsNearPair P t (t + y * I) := hNetwork _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := hLineBound (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using hJGap p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have hLine := hLineBound x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using hIGap p hp)
    (by linarith) (abs_le.2 ⟨by linarith [hTImBound.1], by linarith [hTImBound.2]⟩)
  have hPathZero : IsNearPair P 0 x := hNetwork _ _ hZeroFar (by rw [zero_sub, norm_neg, hNormX]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at hLine
  exact ((((chain_one_iff.2 s1).trans s2).trans (hLine.symm IsNearPair.symm)).trans (chain_one_iff.2 (hPathZero.symm _ _))).mono_of_refl hk₂
    (hNetwork _ _ hZeroFar (by rw [sub_self, norm_zero]; positivity))
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
theorem cover_path_monodromy_of_ingredients : AnalyticUniformization.hLambdaBounds → AnalyticUniformization.CoverIsCoveringMap → boundedWeightRealization → DiagonalJoinBound → BlockStatementFamily → PathChainDecomposition → CoverPathMonodromyBounds := by
  classical
  intro hSum8 hSepLemma move two hAuxStep hBaseStep R₀ hR
  obtain ⟨C, hCBound, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) hCBound)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY hYBound30 hρ hRhoAux ⟨q₀, hq₀⟩ hj => ?_⟩
  have hStruct : ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, hSepLemma g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := hBaseStep g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ valuation_condition_algebraic_iff S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [valuation_condition_algebraic_iff]
  let act := fiberMulAction hSum8 hc hH b o
  let el : valuation_condition_algebraic_iff S b o Set.univ → SubmoduleReindexing g := fun p => ⟨p.1.1, infDist p.1.1 (hPrimeCase h b o), fun t => (σ p.1 t).1⟩
  let r : valuation_condition_algebraic_iff S b o Set.univ → valuation_condition_algebraic_iff S b o Set.univ → Prop := fun p q =>
    IsNearPair (hPrimeCase h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : valuation_condition_algebraic_iff S b o Set.univ) s, RelChain (IsNearPair (hPrimeCase h b o)) k x.1.1 s →
      ∃ y : valuation_condition_algebraic_iff S b o Set.univ, y.1.1 = s ∧ RelChain r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, chain_zero_iff.1 hs, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball_infDist hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT0Card, -, hT0Cover⟩ := hRhoAux b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (valuation_condition_algebraic_iff S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : valuation_condition_algebraic_iff S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT0Card, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : valuation_condition_algebraic_iff S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := hAuxStep Γ (valuation_condition_algebraic_iff S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ squareThickening (hPrimeCase h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hYBound30 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' hStruct hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := hT0Cover q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨hFirstRel, G2⟩ := key
  have adj : ∀ x y, r x y → IntegralAdjoints (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, RelChain r k f₀ (γ • x) → RelChain IntegralAdjoints (k + 1) (el f₀) ((el x).map (act5 γ.1)) :=
    fun k γ x a => chain_succ_iff.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (hFirstRel.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : StepFiber g e => act5 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}
theorem bound_of_coefficient_gram : coefficientNorm2 → GramDeterminantBounds → SiegelQuadraticNormComparisons := by
  intro l1 hLemma g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ siegelProof g, ∀ x, 0 ≤ quadraticForm3 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : SubFamily g) (x : SymplecticIndex g → ℝ), repMatrix ℝ γ *ᵥ (repMatrix ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← repMatrix_mul2, mul_inv_cancel, repMatrix_one, one_mulVec]
  have hDataZ : ∀ (γ : SubFamily g) (B : ℝ), Control B (repMatrix ℝ γ) → Control B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg₀)
    refine GrowthBounds.real_le_E_of_le_E (GrowthBounds.real_le_E_succ_of_abs_le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => hodge_form_action_invariant hLemma γ τ hτ x, entryBound_period τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => entryBound_of_form_comparison l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hTauRel x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨hDataZ _ _ ?_, hDataZ _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hTauRel x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hTauRel x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change quadraticForm3 _ _ ≤ κ * quadraticForm3 _ _ ∧ quadraticForm3 _ _ ≤ κ * quadraticForm3 _ _
    rw [← hx γ x, hodge_form_action_invariant hLemma γ τ hτ, hodge_form_action_invariant hLemma γ τ' hτ']
    exact hE _
  · have e : hcLe2 τ' = J (Fin g) ℝ * extendModuli τ' := by
      unfold extendModuli
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine entryBound_J_mul2 _ _ (posDef_entry_bound_of_diag _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← hodge_form_single]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (hodge_form_single_le τ B h i) (by linarith))
  · refine entryBound_of_form_comparison l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : quadraticForm3 τ _ ≤ κ * quadraticForm3 τ' _ := (hE (repMatrix ℝ γ *ᵥ x)).2
    rw [e, hodge_form_action_invariant hLemma γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine entryBound_of_form_comparison l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← hodge_form_action_invariant hLemma γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
theorem bounded_constant_of_reduction_inputs : OrderDiscriminantBound → TorsionReductionRigidity → uniformDimensionWitnessBound → SmallParameterNonvanishing → GoodSliceBasePointExists := by
  classical
  intro hExistsPoly sep res hFinal R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, hNonzero⟩ := hFinal d h X hX hS h0
  obtain ⟨Z, hDataZ⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, hFirstBound4, hN1Bound, hN1Card, hN1Spec⟩ := parameter_power_inequalities X Z hX hDataZ
  obtain ⟨q, hqLower, hqUpper⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have hqPos : (0 : ℝ) < q := (Real.exp_pos _).trans_le hqLower
  have hqPosNat : 0 < q := by exact_mod_cast hqPos
  have hqNe : (q : ℂ) ≠ 0 := by exact_mod_cast hqPosNat.ne'
  have hqLeExp : (q : ℝ) ≤ Real.exp Z := hqUpper.trans (Real.exp_le_exp.2 (by linarith))
  have hOneLeExp : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have hBallProp : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ upperHalf,
      eval (upperRay (Real.exp (2 * Real.pi) / q) y u) (complexify2 h) ≠ 0 := by
    intro y hy u hu
    refine hNonzero y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ hqPos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hqLower (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : upperRay (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ hqNe]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using hOneLeExp
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos hqPos, hDataZ, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) hqUpper hqPos.le (Real.exp_pos _).le
  have hCenter := hBallProp _ (mem_ball_self hε) I (by simp [upperHalf])
  obtain ⟨hfin, D, hD0, hDBound, hD⟩ := hExistsPoly _ _ _ hCenter
  have hDegLe : ((complexify2 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, hoBound⟩ := exists_nat_point_nonvanishing D hD0
  have hoLeExp : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((complexify2 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans hDBound
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, hBallProp, hD, hoBound, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) hDegLe, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ hoBound (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-upperRay (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [hPrimeCase, complexify2]
  · obtain ⟨f, hf1, hf2, hfSpec⟩ := res _ h X Z q A (fun i => o i) hS hqPosNat hqLeExp fun i => ⟨hA i, by simpa using hoLeExp i⟩
    simp only [Int.cast_natCast, ← hb] at hfSpec
    have hfNe : f ≠ 0 := by
      rintro rfl
      have := hfSpec 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ hqNe) hCenter this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero hfNe)
      (Polynomial.natDegree_X_mul hfNe).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 hN1Bound)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ hN1Card) (by positivity))
      push_cast
      gcongr
    have hRootRel : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ hPrimeCase (complexify2 h) (upperRay (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, hfSpec, show eval _ (complexify2 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => hRootRel p p' (h7 p hp) (h7 p' hp')⟩
    · have := hRootRel p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact hCenter (by simpa [hPrimeCase] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 hN1Spec)))
  · have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hQNe : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hmLeQ : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 hFirstBound4)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) hOneLeExp
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  hQPos]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hQPos.le
    · rw [Real.exp_add, Real.exp_log  hQPos]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos hQPos, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) hQPos.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul hqLeExp (hoLeExp i) (by positivity) (by positivity)) hmLeQ (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 hQPos.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}
theorem explicit_exponent_dominates (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem approximable_reduction_holds : AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → AnalyticUniformization.recursive_bound_spec → ZeroEstimates → preservesIntegerVectors → CoverPathMonodromyBounds → heightComparison3 → BoundedFrobeniusPrime → periodicCurveStatement → algebraicPeriodicity → ApproximatingTranslateExists → InducedHomFamilyExists → GoodSliceBasePointExists → SiegelProductProjections → GradedFamilyAuxiliaryData → CoverReferencePointEquivalences := by
  classical
  intro hSum8 _ hRecBound hExpArith hMatrixCast short hCoordOne ch hLemma2 hMono hApproxSame ind bp hProjData hColumnBlocks g c₀ R₀ hR hg₀ hC0Le
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := explicit_exponent_dominates c₁ C c₀
  obtain ⟨_, -, hCoordG⟩ := hCoordOne g
  obtain ⟨_, -, E2⟩ := hCoordOne (g + g)
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) b₁)
    have hUpBound := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) b₂)
    have hC0Bound := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 2 hC0Le)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact hUpBound _
      | with_reducible exact hC0Bound _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun d e _ _ X h S Γ ρ hX hHeight hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, hFirstBound4⟩ := hc X hX
  have hF := hColumnBlocks g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, hNonzero, hD, ho, hfin, hnon, hcard, hsep, hSpec⟩ :=
    bp d h X hX hHeight (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hNonzero a (mem_ball_self hε) I I_mem_region
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hPowMono : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hValid, hc0, hR, hk, hBall, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hPowMono))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (hRecBound _ _ e _ S Γ hS hcon.nonempty _ hb)
    (hMatrixCast _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have hPowCube : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hCNonneg : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have hKBound : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hXBound : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hSumBound2 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at hKBound hXBound hSumBound2 n1
  generalize X ^ c = W at n1 hFirstBound4 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpMul : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hOnePow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hInitial := (pow_two_mul_three_and_sq_le_exp k 0 V hKBound (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, hWitness⟩ := hProjData g
  have han : ∀ j (D : Set (Point3 (g + g))), AnalyticOnNhd ℂ (blockComponent3 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = blockDiagPoint fun j => blockComponent3 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (hWitness v).1]
  have hm : ∀ p ∈ S, ∀ j, blockComponent3 j p.2.1 ∈ heightSubmodule g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, blockComponent3 j (act5 γ.1 p.2.1) = act5 (ρ j γ) (blockComponent3 j p.2.1) := fun p hp γ j => by
    have := ((hWitness _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (hWitness _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (blockComponent3 j p.2.1)) (sym (blockComponent3 j q.2.1)) := fun p hp q hq κ hκ =>
    ((hWitness _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨hA0, h₀⟩ := hBall 0 (mem_ball_self hValid.1)
  obtain ⟨ε', hε', hEpsApprox⟩ := hApproxSame _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hY2 := hNonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : upperRay r y I ∈ ball (upperRay r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hMonoLeft, hMonoRight⟩ := hMono _ d e _ S Γ X r y hS hH hO hY2
  obtain ⟨T₀, hT₀, hTS, hT0Spec⟩ := hO (upperRay r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, IsUpperRayLift S r y β ∧ β I = actFiber γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3⟩ := hEpsApprox _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hMonoLeft I I_mem_region _ (hS.exists_stabilize_of_monotone γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ hValid).1 a' hst).2.1
    rw [hc0, e0] at e2
    have hDivEq8 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) e3).2.2.2.1 γ
    rw [← sym_action_eq hSum8 γ _ (hH _ hq'), ← sym_action_eq hSum8 γ _ (hH _ hq)] at hDivEq8
    have hTrans := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.exists_stabilize_of_monotone γ hγ _ hq'))).2 _ hOnePow e2).2.2.1 3 _ zero_le_three hDivEq8
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.exists_stabilize_of_monotone γ hγ _ hq))).2 _ (by linarith) hTrans).2.1 _ hInitial
  choose β γ hγ hβ hBetaMem3 hMem55 using h1
  have h2 := fun i => (hMonoRight _ (hβ i)).2
  choose remaining_condition T hT hp0 hpX hper using h2
  have hM := fun i j => hLemma2 g (remaining_condition i) (fun u => blockComponent3 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analyticOnNhd_fst (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (blockComponent3 j (a₀.β 0)) ∈ siegelProof g := hm _ h₀
  have hsa : ∀ v ∈ heightSubmodule g, ∀ δ : SubFamily g, act2 δ.1 (sym v) ∈ siegelProof g := fun v hWitness δ => by
    rw [← sym_action_eq hSum8 δ v hWitness]
    exact ((hSum8 g).2.2.2 δ v hWitness).2.1
  have hMapValid : (a₀.map (blockComponent3 false)).IsAnalyticDisc :=
    (((ch _ 0 a₀ hValid).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, remaining_condition, fun i => ⟨T i, hT i⟩, _, a₀.map (blockComponent3 false), fun j => sym (blockComponent3 j (a₀.β 0)),
    ⟨hind, hr, hY2, hT₀, hβ, fun β' hβ' => ?_, hMonoLeft, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨hMapValid, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ hmLeQ hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I I_mem_region
    obtain ⟨δ, hδ, hmem⟩ := hT0Spec _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hMonoRight _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hBetaMem3, Equiv.symm_apply_apply, ← transform_mul hSum8 _ _ _ (hH _ hq), action_inv_action7 hSum8 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ hValid).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ hMapValid).1 _ s1).1).2.1 ((a₀.map (blockComponent3 false)).map (act5 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := hBall t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (hExpArith _ Unit IntegralAdjoints (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((hExpArith _ Unit IntegralAdjoints (fun _ _ => True) k 1 _ _ (a₀.map (blockComponent3 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (act5 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ hValid).1 _ hδ).2.1
    rw [hc0] at e2
    have e3 : Eqv (2 ^ k) (sym (blockComponent3 j (a₀.β 0))) (sym (blockComponent3 j (act5 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.exists_stabilize_of_monotone δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_action_eq hSum8 _ _ (hm _ h₀ j)] at e3
    exact (((hCoordG _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ hOnePow e3).2.1 _
      (le_trans (by linarith) (hInitial.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := hBall ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (hSpec m Q hQ hmLeQ)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := hSpec 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_action_eq hSum8 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 hFirstBound4)
  · have hI := (hβ i).2 I I_mem_region
    have e1 : Eqv (Real.exp V) (sym (blockComponent3 j (a₀.β 0))) (sym (blockComponent3 j (β i I).1)) := hE _ h₀ _ hI _ (hMem55 i) j
    have hSymMem : sym (blockComponent3 j (β i I).1) ∈ siegelProof g := hm _ hI j
    have hp := (pow_two_mul_three_and_sq_le_exp k (remaining_condition i) V hKBound (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ remaining_condition i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((hCoordG _ (hs₀ j)).2.2.2 _ hSymMem).2 _ hV1 e1
    have hOneLeExpSq : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((hCoordG _ hSymMem).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have e3 := (((hCoordG _ hSymMem).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have hDivEq8 := (((hCoordG _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ hOneLeExpSq (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le e3
      exact (((hCoordG _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le hOneLeExpSq hV1) hDivEq8).2.1 _ hVW
    · have e2 := (((hCoordG _ hSymMem).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((remaining_condition i : ℝ) - 2)]) hp)
      exact (((hCoordG _ (hs₀ j)).2.2.2 _ hb.1).2 _ hOneLeExpSq (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ hExpMul
end Siegel2.uniformHeightOrSubspace
end
