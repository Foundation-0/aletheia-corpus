/- Reading edition
Proves elementary polynomial inequalities bounded by (G + 3)³ and combines them with
Ackermann-type iterate estimates to assemble the size bookkeeping needed for the
derivative transfer reduction.
-/

import P.SpecialPoints.K.KernelBoundsAndSummableDomination

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.Z.Place2
open PureShimura2 PureShimura2.Z PureShimura2.Z.Place2 Matrix Complex MvPolynomial Filter Topology Metric PureShimura2.Datum2 PureShimura2.H PureShimura2.Z.logT
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance)
variable {s : ℕ} {w : smallCols s} {D : Datum2} {c : ThetaCoordinateChange D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma add_add_mul_le_cube (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma quintic_arith_bound (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma two_mul_sum_le_cube (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma hPeriod2 (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma hPeriod3 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma hMonoLeft (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma le_A_succ_of_le_cube (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (ad_cube_zero_real_cast h).trans_eq (A_succ j R).symm
lemma FieldInequalityAt {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((monotone_A2 j l).trans_eq (A_apply_A j k R))
lemma le_iterate_succ_of_le_cube {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := le_iterate_succ_of_le_A_nine g ((ad_cube_zero_real_cast h).trans (A_mono_left (by omega) _))
end
attribute [local irreducible] A
lemma le_iterate_nine_of_ackermann_bounds {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (monotone_A2 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := le_A_succ_of_le_cube (quintic_arith_bound (hs.trans (le_ack_iterate2 1 R)) a1 (hn.trans (le_ack_iterate2 1 R)))
  have hmLeA3 : m ≤ A 3 R := FieldInequalityAt hm (le_self_add.trans a2)
  have hLeA1 : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := ad_cube_zero_real_cast (two_mul_sum_le_cube hk hτ he)
  have hA1LeA4 : A 1 R ≤ A 4 R := A_mono_left (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((le_A_succ_of_le_cube (add_add_mul_le_cube (le_ack_iterate2 4 R) (a1.trans hA1LeA4) (FieldInequalityAt h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans hLeA1).trans hA1LeA4))).trans (A_le_of_ground_relation g (by omega) R)))
  refine ⟨(g.mono (le_iterate_succ_of_le_cube g (quintic_arith_bound (iterate_mono_left g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (iterate_mono_left g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (le_ack_iterate2 j _)
  have hPowLeA2 : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    le_A_succ_of_le_cube (hMonoLeft (Nat.add_le_add (le_add_self.trans (le_ack_iterate2 1 _)) (by omega)) (y 1) (scale2 (by omega) (by omega)))
  have hPowLeA4 : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (le_A_succ_of_le_cube (hMonoLeft (by omega) (y 3)
    ((scale2 (hPowLeA2.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (A_succ 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((A_le_of_ground_relation g h _).trans (iterate_mono_left (j := 1) g (by omega) _))
  exact (le_iterate_succ_of_le_cube g (hPeriod3 (up (by omega) (hmLeA3.trans (monotone_A2 3 le_self_add))) (up (by omega) (hLeA1.trans (monotone_A2 1 le_self_add)))
    (up (by omega) (hj.trans (le_A_succ_of_le_cube (hPeriod2 hPowLeA4)))) (up (by omega) (a1.trans (monotone_A2 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (iterate_mono_left g (by omega) _)

theorem of_auxiliary_inputs (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : ProjectiveThetaImageInvariance) (hTheta25 : ThetaDecayBeatsPolynomial) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (local_relation_propagation : LocalRelationPropagation) (level2 : uniformGeneralTypeBound) : AnalyticSideAssembly := by
  intro pow wn hExists17 tb aevalTower_aeval_scaled D C c F R hRSpec hInput p₁ hp₁ c₁ s X I n₁ hn1Spec hGraphData
  obtain ⟨-, sz, k, hSizeK, coordForm⟩ := hInput.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → IntegralBasisChange (embed2 (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ}, GradingRep M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (embed2 (C.θ 3) c₁ p ∘ I) ∧ HasCompatibleGaloisLift c z 𝒜 c₀ β (embed2 (C.θ 3) c₁ p ∘ I) ∧
        hBound6 c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L hANonneg11 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((base_of_canonical L C).model.ne p hp)
    have b : IntegralBasisChange (etaOfScale C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [IntegralBasisChange, show (etaOfScale C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (combinedCoords_level_three hANonneg11 c₁ p)]
      exact ⟨bas.1, fun j => ((level2 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, hfMem, hf⟩ := PureShimura2.Z.A.filteredWindow s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ self_mem_frameVariety hfMem
    obtain ⟨e, z, l, r⟩ := exists_chart_lift_at_base (c := c) exists_int_lift_of_reduction level2 L hANonneg11 hp p0 h (v.self_of_nhds self_mem_frameVariety).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := hInput.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, monoElt⟩ := ex hp₁ n₁ hGraphData l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have height_mul2 : z (embed2 (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := monoElt.2.1 ▸ v1
  obtain ⟨U, hUOpen, hLocalSpec6, hUSpec⟩ := local_relation_propagation D 3 _ _ _ three_pos dvd_rfl (first_index_card_le_two_pow_T C) c s _ I z c₁ p₁ hp₁ hGraphData monoElt.1 monoElt.2.1 n₁ monoElt.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ hUOpen
  have good : ∀ᶠ w in 𝓝 (embed2 (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.subspaceSlice U p₁) ∧
      coefficientSpace (embed2 (C.θ 3) c₁ p₁) I (fun w => embed2 (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    monoElt.1.eventually_analyticAt.and ((monoElt.1.continuousAt.eventually (c.op.1.mem_nhds height_mul2)).and (hLocalSpec6.eventually_nhds.and (monoElt.2.2.ev.and
      (((analyticAt_comp_pt hFinMod ((first_index_card_le_two_pow_T C).holomorphic c₁) monoElt.1 height_mul2).continuousAt.eventually_ne (by simpa only [monoElt.2.1, v2] using n₁)).and
        (((c.hAnalytic2.1 _ height_mul2).continuousAt.comp monoElt.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, monoElt.2.1, v2] using hn1Spec.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, w0⟩, hq0Spec⟩ := ((wn s c.N ρ (fun a w => D.idx5 (g a) (c.pt (z w))) z _
    (fun a => analyticAt_comp_pt hFinMod (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _) monoElt.1 height_mul2) monoElt.1 (chart_lift_fderiv_injective hFinMod (first_index_card_le_two_pow_T C) hp₁ n₁ monoElt) fun b h => ind b (hUSpec ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨hwAnalytic, height_mul2, hLocalSpec6, sc, p1, hwBound⟩, w0⟩, hwDense⟩ := den hGraphData.1 (hq0Spec.and ((analyticAt_wronskian analyticAt_const
    (analyticAt_sectionFamily (g := g) (P := P) (σ := σ) hFinMod cn hq0Spec.self_of_nhds.1 hq0Spec.self_of_nhds.2.1)).continuousAt.eventually_ne w0))
  obtain ⟨p, hPtEqP⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨hScLeft, hScRight⟩ := sc.2.self_of_nhds
  have hp := pt_mem_of_mem_domain height_mul2
  have hBijSymm := (c.bij.1 _ height_mul2).2.symm
  have hLocalAt := hLocalSpec6.self_of_nhds
  beta_reduce at hScLeft hScRight
  rw [hPtEqP] at hScLeft hScRight hp hBijSymm hLocalAt p1 hwBound
  subst hScRight
  obtain ⟨y2, bas⟩ := gen hGraphData hScLeft hwDense
  have re := eq_of_mutual_frame_membership hScLeft y2
  have monoElt : hBound6 c (C.θ 3) c₁ p I z := ⟨hwAnalytic, hBijSymm, by rw [coefficientSpace, combinedVector, re]; exact sc⟩
  have hSchemeEq : D.subspaceSlice U p₁ = D.subspaceSlice U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h hLocalAt.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h hLocalAt.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p hLocalAt s ρ ρ' σ P
  rw [hSchemeEq] at tb hLocalSpec6
  obtain ⟨T, hT, t0⟩ := (first_index_card_le_two_pow_T C).model.ratIndicator p hp
  obtain ⟨e, he, u₀, hu0Spec, hs, hu⟩ := hInput.mul
  obtain ⟨m, hm, hExists17⟩ := hExists17 s ρ
  obtain ⟨q, e', C', q0, hq, aevalTower_aeval_scaled⟩ := aevalTower_aeval_scaled D C c F R hRSpec hInput _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := firstStage_bounded (c₁ := c₁) hFinMod cn (first_index_card_le_two_pow_T C) hp hT hExists17 tb aevalTower_aeval_scaled
  obtain ⟨n1, two_mul_sum_le_cube⟩ := le_iterate_nine_of_ackermann_bounds (X := X) hRSpec (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp hwDense.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    hSizeK he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := exists_summable_growth_majorant cn hTheta25 coordForm hu0Spec hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J two_mul_sum_le_cube
  obtain ⟨M, a, 𝒜, hAFin, hFinSpec⟩ := hInput.fin q q0
  obtain ⟨L, hANonneg11⟩ := hAFin.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L hANonneg11
  have f1 := wronskianProduct_congr (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have hSumWeight := fun z' (b : hBound6 c (C.θ 3) c₁ p I z') γ => cutoff_congr (W := D.subspaceSlice U p) f1
    ((chart_lift_unique PureShimura2.Z.A.filteredWindow exists_int_lift_of_reduction (first_index_card_le_two_pow_T C) hp p1 bas monoElt b).fun_comp fun v => c.cd (act2 γ (c.pt v)))
  have hPtEq : ∀ z', hBound6 c (C.θ 3) c₁ p I z' → c.pt (z' (embed2 (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.level2 M, ∀ y ∈ D.X, blockMinGram D y ^ e * ‖(D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D δ) y)⁻¹ ^ (2 * e)‖ = blockMinGram D (act2 δ y) ^ e := fun δ d y o => by
    obtain ⟨boundConst, -, hAnalyticBound⟩ := EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (Lower.isAut_unipotent_real d) o
    rw [← hAnalyticBound, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 boundConst), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.level2 M => (⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩ : D.level2 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have hPowPos := fun γ : D.level2 M => pow_pos (gp _ (action_mem_domain2 γ.2 hp)).1 e
  have s1 := (hu0Spec.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (hPowPos γ).le) (fun γ => hu p hp ⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩) s1.summable
  obtain ⟨x, x1, hxSpec⟩ := eventually_deriv_bounded h ρ
  obtain ⟨δ, j, hj, nz⟩ := local_rules pow (a := fun γ : D.level2 M => indicatorOnRegion c (D.subspaceSlice U p) (firstStageValue (C.θ 3) g P σ T c₁ n) (actOnChart c γ z) (embed2 (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D δ⁻¹.1) (act2 γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * thetaGrowthWeight (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) hPowPos (fun γ => by
      have := norm_cutoff_mul_le K J.1 L hANonneg11 hFinSpec l (A := standard_statement s) analyticAt_const x1 (fun j _ => hxSpec.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show etaOfScale C M 𝒜 c₀ _ _ = _ from congrFun (combinedCoords_level_three hANonneg11 c₁ _) c₁, hPtEq z' b, embed2, div_self p1,
        show of (standard_statement s _) = 1 from Matrix.ext fun a b => by simp [standard_statement, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, weightFactor_invariant cn (first_index_card_le_two_pow_T C) coordForm (roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (hSumWeight z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [cutoff_congr (z := actOnChart c (1 : D.level2 M) z) (z' := z) f1 ((hwAnalytic.continuousAt.eventually (c.op.1.mem_nhds height_mul2)).mono fun w h =>
        (congrArg c.cd (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _)).trans (c.bij.1 _ h).2), indicatorOnRegion, if_pos hLocalSpec6, firstStageValue, hPtEqP]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n w0))
    (fun δ γ => (mu _ δ⁻¹.2 _ (action_mem_domain2 γ.2 hp)).trans (by rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.level2 M => hu p hp ⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj hu0Spec u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have hGpNonneg := (gp p hp).1.le
      have hNormLe : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * blockMinGram D p) := mul_le_mul c2 ((hInput.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have hPowNormLe := (pow_le_pow_right₀ (EntrywiseAnalyticAt.P.one_le_one_add_norm3 p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans hNormLe) R)
      rw [← mul_assoc, mul_pow] at hPowNormLe
      have hPowTrans := hPowNormLe.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hGpNonneg (gp p hp).2.1 he) (by positivity))
      rw [show act2 (1 : D.level2 M).1 p = p from EntrywiseAnalyticAt.P.arithmeticAction_one_apply p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hPowTrans (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', hJNext⟩ := dominated_translate J ⟨_, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, hAFin.mono n1, p0, wronskian_nonzero (kernel_bound_pow_mul K (ν := fun y => (D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * thetaGrowthWeight (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (act2 δ⁻¹.1 y) * blockMinGram D (act2 δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, hJNext y o⟩) j) J' L hANonneg11 hFinSpec p1 (two_mul_sum_le_cube _ hj) exists_int_lift_of_reduction level2 hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((analyticAt_wronskianProduct hFinMod cn (first_index_card_le_two_pow_T C) n z w a o).mul (((analyticAt_comp_pt hFinMod (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _) a o).inv
      (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (Lower.isAut_unipotent_real δ⁻¹.2) (pt_mem_of_mem_domain o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.level2 M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, weightFactor_invariant cn (first_index_card_le_two_pow_T C) coordForm (roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (hSumWeight z' b' γ))
    change indicatorOnRegion _ _ _ (actOnChart c γ z') _ = (indicatorOnRegion _ _ _ (actOnChart c γ z') _ * _) ^ _
    unfold indicatorOnRegion
    split_ifs
    · beta_reduce
      rw [(actOnChart_mem_domain γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, hPtEq z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end PureShimuraBounds2.Z.Place2
