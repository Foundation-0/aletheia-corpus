/- Reading edition
Bounds tower heights, defines and proves an approximate congruence drop bound, constructs
coordinate maps for controlled bases, and combines these estimates to derive the local
drop minor bound.
-/

import P.SurfaceInequalities.D.DualSystemInjectiveSelection

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem pair_valuation_le_exp (T : AuxiliaryInputs) (h2 : BranchNormAgreement) : ForAllBranchFrames fun _ Ω _ _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω),
    ∀ η ∈ gaussSupNormUnitBall X β 2, ∀ a, β (pair2 X b (u a) η) ≤ Real.exp (logSupDividedDifferenceDet (valuationReal β) b u 1) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u η hη a
  obtain ⟨-, p1⟩ := T.val.pole Ω (valuationReal β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  obtain ⟨Λ, a1, a2⟩ := T.val.lattice6 Ω F X s b hb β.1 η hη.1
  rw [a2]
  refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
  have a3 : β.1 (Λ π) ≤ 1 := by
    exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB X β hg s b hb 2 two_pos _ hη.1)).trans
      (NNReal.coe_le_coe.mpr hη.2)
  rw [map_mul]
  refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
  have hPOneConst := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
  rwa [Matrix.det_unique] at hPOneConst

def ApproxCongruenceDropBound : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace) (w : Ω) (θ : ℝ), 0 ≤ θ → IsAdaptedModel X β M →
  S.IsStableDegreeData → P ⊆ S.positiveDegreeBranches → (∀ γ ∈ P, S.proximity2 γ ∉ P) → (∀ γ ∈ P, M.IsAdmissibleScale β γ w) →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) → (∀ η ∈ constrainedQuadraticSections X β M P w, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    FreeSplitConfiguration X β M P ∧ drop (spanGauge β (constrainedQuadraticSections X β M P w))
      (spanGauge β (constrainedQuadraticSections X β M P w) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η)) (X.R 2 0) ≤
        θ + logSupDividedDifferenceDet (valuationReal β) b u r - logSupDividedDifferenceDet (valuationReal β) b u 1

theorem approx_congruence_drop_bound (T : AuxiliaryInputs) (hL : SectionInterpolationProperties) (hc : CongruenceSubspaceRealization) (hd : DropBoundFromBranchNorms) : ApproxCongruenceDropBound := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P w θ hθ hM hS h1 h2 h3 hξ ho
  have li := hL L Ω F t₀ hB hg X β S M hM hS
  have nd : ∀ γ ∈ P, γ ∈ S.nodeSupport2 := fun γ h => (Finset.mem_filter.mp (h1 h)).1
  have hP : FreeSplitConfiguration X β.1 M P := ⟨hM, nd, fun γ => by
    obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, fun γ _ => by
    obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl P h1 h2 fun γ' => if γ' = γ then 1 else 0
    exact ⟨s, s1.1, s1.2, s2⟩⟩
  obtain ⟨S', M', P', p1, p2⟩ := hc L Ω F t₀ hB X β S M hM.pre P (fun _ => w) hP
    (fun γ h => ⟨nd γ h, fun h' => ((T.loc.skel L S).2.2.2.2.1 hS γ (nd γ h)).1.mp (h1 h) (h1 h')⟩) h3
  have e : constrainedQuadraticSections X β.1 M P w = splitQuadraticSections X β.1 M' P' := Set.ext fun φ => ((p2 φ).trans and_assoc).symm
  rw [e] at ho ⊢
  exact ⟨hP, hd L Ω F t₀ hB X β hg s b hb r u ξ S' M' P' θ hθ p1 hξ ho⟩

theorem local_drop_minor_bound (T : AuxiliaryInputs) (h2 : BranchNormAgreement) (hd : ApproxCongruenceDropBound) : LocalDropMinorBound := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.point_bound_inputs.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.point_bound_inputs.stability_of_bounds L Ω F t₀ hB hg C β
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ 1 _
    (T.val.pole Ω (valuationReal β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)).1 hM hS (by simp) (by simp) (by simp) hξ
    fun η hη a => hξ a η hη.1 ▸ pair_valuation_le_exp T h2 L Ω F t₀ hB C.X β hg s b hb r u η ⟨hη.1, hη.2.1⟩ a
  refine ⟨S, M, ∅, 1, hP, by simp, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * genus2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at h
  simpa using (mul_le_mul_of_nonneg_left h g2).trans (le_add_of_nonneg_right hε.le)

theorem exists_coordinate_map (T : AuxiliaryInputs) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] {X : Frame k K} {s : ℕ}
    {b : Fin s → k} (hb : GoodReductionData X b) {β : Valuation k ℝ≥0} {w n : ℕ} {e : Fin n → K} {δ : ℝ}
    (h : LocalCondition2 (valuationReal β) X b w e δ) : ∃ ρ : K →ₗ[k] Fin n → k, ∀ c, ρ (∑ j, c j • e j) = c := by
  have z := (T.val.orderBound6 k K X s b hb (valuationReal β) (fun _ => NNReal.coe_nonneg _) (by simp [valuationReal]) (by simp [valuationReal]) w 0
    (zero_mem _) 0).2.2
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun c hc => funext fun j => by
      have := (le_ciSup (Finite.bddAbove_range fun j => valuationReal β (c j)) j).trans (h.2 c).1
      rw [← Fintype.linearCombination_apply, hc, show maxPairwiseEqualityExponent (valuationReal β) X b w 0 = 0 by simpa [valuationReal] using z, mul_zero] at this
      exact (map_eq_zero β).mp (NNReal.coe_injective (this.antisymm (NNReal.coe_nonneg _))))
  exact ⟨ρ, fun c => LinearMap.congr_fun hρ c⟩

theorem le_exp_add_dim_iff {x : ℝ≥0} (hx : x ≠ 0) (y : ℝ≥0) (θ : ℝ) : y ≤ Real.exp (θ + size2 x) ↔ x * y ≤ Real.exp θ := by
  have c : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [Real.exp_add, size2, Real.exp_neg, Real.exp_log c, le_mul_inv_iff₀ c, mul_comm]

theorem combined_local_estimate (T : AuxiliaryInputs) (hMinorDom : ProductMinorDominates) (hb : IntegralSectionProperties) (hm : ExistsFiltrationData) (hs : IsShortOffDiagonal) (hS : Span) (hu : CongruenceLiftToHigherWeight)
    (h2 : BranchNormAgreement) (h4 : InfiniteDepthScaling) (h5 : ScaledQuadraticMultiplierMembership) (hd : ApproxCongruenceDropBound) : WeightedLocalDropBound := by
  intro g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, (2 * g - 2) * (4 * dim g 2 + 5 : ℕ), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hBSpec rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * genus2 Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (genus2 Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = localContribution2 (valuationReal β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < size2 (β.1 c) ∧ size2 (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := NormalizedPlace.exists_ne_zero_valuation_between hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have hBetaCPos : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp hBetaCPos).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt hBetaCPos).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → size2 x < size2 y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((negLog_le_iff hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, hKappaNeZero, hDeltaLtDimKappa, hDimKappaLt⟩ := mid δ (δ + η) (by linarith)
  have hBetaKappaLeOne : β.1 κ ≤ 1 := ((negLog_pos_iff hKappaNeZero).mp (hδ.trans_lt hDeltaLtDimKappa)).le
  have hBetaKappaMulExpLeOne : β.1 κ * Real.exp δ ≤ 1 :=
    ((le_exp_add_dim_iff hKappaNeZero ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b hBSpec w _ (G w) δ κ
    (by simp at hw; omega) hBetaKappaMulExpLeOne (hc.controlled_approx_of_same_point w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have hPreBound := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (negLog_pos_iff m0).mpr hE.small.2
  have hBetaPowProdNeZero : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', hKappaNeZero, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = size2 (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have hYEq : y = n * size2 (β.1 κ) + 2 * size2 (β.1 μ) := by
    rw [hy, neg_log_mul (pow_ne_zero _ hKappaNeZero) (pow_ne_zero _ m0), neg_log_pow, neg_log_pow]
    rfl
  have y2 : 0 ≤ y := hYEq ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans hDeltaLtDimKappa.le)) (by linarith)
  have pl := pair_valuation_le_exp T h2 L Ω F t₀ hB X β hg s b hBSpec r u
  have x1 := le_max_left θ (logSupDividedDifferenceDet (valuationReal β.1) b u 1 - α * τ)
  have hSubLeMax := le_max_right θ (logSupDividedDifferenceDet (valuationReal β.1) b u 1 - α * τ)
  have hAlphaMulYLe : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, hPBound, hPWSpec⟩ : ∃ (P : Finset S.ComponentPlace) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.IsAdmissibleScale β.1 γ w) ∧
      (∀ φ ∈ constrainedQuadraticSections X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (logSupDividedDifferenceDet (valuationReal β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, size2 (β.1 w) ^ 2 / M.branchLength γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = size2 (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.base23 E hE.filtration11
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.branchLength γ = size2 (β.1 (c γ)) := fun γ h => congrArg size2 (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := exists_coordinate_map T hBSpec (hc.controlled_approx_of_same_point 32 (by simp))
    have hν' : ν ≤ dim (genus2 Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, CoordinateConditions (valuationReal β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) hBetaKappaMulExpLeOne)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := exists_injective_selection_of_dual hMinorDom hl (hPreBound 32).2.2.1 ((hPreBound 2).2.2.2 30)
      (fun γ h => (negLog_pos_iff (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν hBetaKappaLeOne hE.small.2.le hm'
      (hn ▸ lt hBetaPowProdNeZero q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, hWNeZero, hMaxLtDimW, hDimWLt⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at hMaxLtDimW
    have hBetaWLtOne := (negLog_pos_iff hWNeZero).mp hMaxLtDimW.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have hMulSubLe : ∀ i : Fin ν, m i * (τ - y) ≤ M.branchLength (σ i) := fun i => by
      have := (negLog_le_iff (pow_ne_zero _ q0) (mul_ne_zero hBetaPowProdNeZero (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [neg_log_mul hBetaPowProdNeZero (c0 _ (σ2 i).1), neg_log_pow, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨hBetaWLtOne, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt hWNeZero (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, hMulSubLe i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (hPreBound 2).2.2.1 sub e (fun γ h => (e1 γ h).trans hBetaWLtOne.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have hKappaPowBound := LeadingSpaceStep.valuation_pow_le_one2 hBetaKappaLeOne (2 * dim (genus2 Ω F) 2)
      have hAuxAtTwo := (hPreBound 2).2.2.1 (smul_mem_integral_span hKappaPowBound (subset_integralSpan f1))
      have s2 := (sc 2 (by simp)).1
      have hOpResult := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ hBetaKappaLeOne (LeadingSpaceStep.valuation_pow_le_one2 hE.small.2.le 2) (by simp) sc
        ((hPreBound 2).2.2.2 30) hAuxAtTwo fun z hz => by
        obtain ⟨f, u1, hFBound, hFSpec⟩ := hu L Ω F t₀ hB hg X β S M hM hE.base23 E hE.filtration11
          (.range fun j : Fin (dim (genus2 Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (hPreBound 2).2.2.1 (smul_mem_integral_span (by simp) (subset_integralSpan (s2 j)))]) _ hAuxAtTwo
          (fun γ hγ => by
            have z0 : ∀ a ∈ gaussSupNormUnitBall X β.1 2, inBranchIdeal M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, zero_mem_integral_span, ?_⟩
              rw [sub_zero, z0 _ hAuxAtTwo, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' hKappaPowBound).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans hBetaWLtOne.le)).mp (e2 γ h))))
            obtain ⟨j, hJSpec, hPowLe⟩ := σ3 γ hγ (by simpa using h)
            have hOfPowPos := (pow_pos (pos_iff_ne_zero.mpr hKappaNeZero) _).trans_le hPowLe
            have hBetaQuotMulLeOne : β.1 (κ ^ (2 * dim (genus2 Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              LeadingSpaceStep.valuation_mul_le_one2 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hPowLe zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, smul_mem_integral_span hBetaQuotMulLeOne (subset_integralSpan (a := κ • G 2 j) ⟨j, by simp [hJSpec]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (hPreBound 2).2.2.1 (add_mem_integral_span (subset_integralSpan hAuxAtTwo) (smul_mem_integral_span (by rwa [β.1.map_neg]) (subset_integralSpan (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp hOfPowPos.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact add_mem_integral_span (integralSpan_mono_of_subset (fun _ h => subset_integralSpan (.inl h)) (sp f u1 hFBound))
          (smul_mem_integral_span (LeadingSpaceStep.valuation_pow_le_one2 hE.small.2.le 2) (integralSpan_mono_of_subset (fun _ h => subset_integralSpan (.inr h)) hFSpec))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ hAuxAtTwo.1)] at hOpResult
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (le_exp_add_dim_iff hBetaPowProdNeZero _ _).mpr (le_trans ?_ (hOpResult.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' hBetaKappaLeOne
          (show 4 + 2 * dim (genus2 Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((le_exp_add_dim_iff hWNeZero _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [hMaxLtDimW.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ hMaxLtDimW.1.le hDimWLt.le 2) (by positivity) (hMulSubLe i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b hBSpec r u ξ S M P w _ (by linarith) hM hE.base23 (p1.trans hE.filtration11.1)
    (fun γ h h' => (hE.filtration11.2 γ (hE.filtration11.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ hPBound
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have hYUpper : y ≤ n * (δ + η) + 2 * η := hYEq ▸ add_le_add (mul_le_mul_of_nonneg_left hDimKappaLt.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left hYUpper g2.le]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
