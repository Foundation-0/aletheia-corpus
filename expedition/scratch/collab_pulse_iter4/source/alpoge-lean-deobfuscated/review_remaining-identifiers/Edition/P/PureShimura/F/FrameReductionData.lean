/- Reading edition
Defines the frame data bundling connected sets, generators, chains and equivalence bounds.
Shows invariance under conjugating the representation and reduces the main statement to
producing such frames from earlier analytic and monodromy inputs.
-/

import P.PureShimura.P.PeriodDomainEquivalence
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.Siegel.E.ElementaryExponentDominationLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt I_mem_region exists_pow_dominates_cubic_and_sum)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
variable {D : Datum2} {g : ActionDatum} {d e : Type} [Fintype d] [Fintype e]

structure FrameReduction (c₀ : ℕ) (R : pairConsistencyIndicator D g) (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) (A : Set Γ) (a : SubmoduleReindexing g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  cast_val_of_dvd : IsEquivariantSheetCover h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, sameValueAt 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticDisc ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, RelChain IntegralAdjoints k a (a.modularAction γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (act2 (R.ρ j γ).1 (R.pt j (a.β 0)))
  exists_scheme_bound_of_orthogonality : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.KernelTestBounds (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem action_conj_comm (α γ : D.level2 3) (y : Vec2 D.n ℝ) : act2 (α * γ * α⁻¹).1 (act2 α.1 y) = act2 α.1 (act2 γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, arithmeticAction_mul_apply, arithmeticAction_mul_apply, Subgroup.coe_inv, arithmetic_action_inv_apply2]
theorem isAut_unipotent_real (γ : D.level2 3) : IsAut2 D.L D.y₀ γ.1 := (((L.canonical_heights_holds3 D 3).1 γ.1).1 γ.2).1

def conjAction2 (α : Bool → D.level2 3) (R : pairConsistencyIndicator D g) : pairConsistencyIndicator D g where
  pt j v := act2 (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨arithmeticAction_mem_of_terms _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (action_conj_comm _ _ _).symm⟩
  hAnalytic2 j := by
    obtain ⟨c⟩ := chartBound_scale D
    obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends c.B.mulVecLin _).comp ((c.holomorphic _ (isAut_unipotent_real (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends F _).comp (R.hAnalytic2 j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (arithmeticAction_mem_of_terms _ (R.mem j v h).1)).2.2

theorem congr_four_iff {n : ℕ} {x : SquareMatrix n ℤ} : sameValueAt 4 x 1 ↔ ∃ z : SquareMatrix n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} {Y : ℝ}
theorem map_arithmeticAction2 (γ : D.level2 3) (h : D.TorsionMatrixCompatibility U y) : D.TorsionMatrixCompatibility (U.map (castMap2 γ.1).mulVecLin) (act2 γ.1 y) ∧
    D.partner (act2 γ.1 y) = (D.partner y).map (castMap2 γ.1).mulVecLin ∧ (D.IsMinimalLie U y → D.IsMinimalLie (U.map (castMap2 γ.1).mulVecLin) (act2 γ.1 y)) := by
  have := L.lie_domain_transport_by_isomorphism2 D D _ U y ((L.canonical_heights_holds3 D 3).2 _ (isAut_unipotent_real γ)) h
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at this
  exact ⟨this.1, this.2.2.2⟩
theorem bracketClosed_action (γ : D.level2 3) (h : IsSubalgebraAdmissible D U y) : IsSubalgebraAdmissible D (U.map (castMap2 γ.1).mulVecLin) (act2 γ.1 y) := by
  obtain ⟨a, b, -⟩ := map_arithmeticAction2 γ (L.compatible_of_admissible h.1)
  refine ⟨⟨a.1, a.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.harm.monoElt (L.cast_matrix_intertwines_ad (isAut_unipotent_real γ)) x x'⟩
theorem small_action (γ : D.level2 3) : Small2 D y Y → Small2 D (act2 γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := map_arithmeticAction2 γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.hgZero2 ℚ γ.1⁻¹ *ᵥ ·) (show L.hgZero2 ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.cast_integral_matrix_inv_products γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    PrimeFiltrationFamily.projection_level_map_aut (isAut_unipotent_real γ) h4, h5⟩

variable {c₀ : ℕ} {R : pairConsistencyIndicator D g} {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} {A : Set Γ} {a : SubmoduleReindexing g}
theorem FrameReduction.modularAction (P : FrameReduction c₀ R h S Γ A a Y) (α : Bool → D.level2 3) : FrameReduction c₀ (conjAction2 α R) h S Γ A a Y :=
  ⟨P.two, P.cast_val_of_dvd, fun γ m j => (congr_four_iff.1 (P.four γ m j)).elim fun z e => congr_four_iff.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (action_conj_comm _ _ _)).mpr (eqv_arithmeticAction (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.exists_scheme_bound_of_orthogonality m Q a1 a2 a3).imp fun _ ⟨⟨_, b1, b2, first_index_card_le_two_pow_T⟩, hSpec48⟩ =>
      ⟨⟨_, (bracketClosed_action (α false) ⟨b1, b2⟩).1, (bracketClosed_action (α false) ⟨b1, b2⟩).2, PrimeFiltrationFamily.projection_level_map_aut (isAut_unipotent_real _) first_index_card_le_two_pow_T⟩, hSpec48⟩⟩
theorem mem_weightPairs (c : IsEquivariantSheetCover h S Γ) {p : ParameterFiberPair g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ weightPairs R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (isBasedInDomain_of_compatible c p m)).1⟩
theorem FrameReduction.hRelation3 (P : FrameReduction c₀ R h S Γ A a Y) (weightedColumnBlocks : GradedFamilyAuxiliaryData) : TaggedIndex c₀ R Γ (weightPairs R S) A a Y :=
  ⟨P.two, weightedColumnBlocks D g R d e h S Γ P.cast_val_of_dvd.1 P.cast_val_of_dvd.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ mem_weightPairs P.cast_val_of_dvd.1 a⟩, P.ch, P.exists_scheme_bound_of_orthogonality⟩

theorem exists_local_disc_connecting_fiber (c : IsEquivariantSheetCover h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : StepFiber g e) (a : SubmoduleReindexing g), (b, q') ∈ S ∧ a.IsAnalyticDisc ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := exists_local_analytic_sections c (isBasedInDomain_of_compatible c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, hSigmaSpec, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, hSigmaSpec b (mem_ball_self hr), ⟨two_pos, analyticOnNhd_fst (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => isBasedInDomain_of_compatible c _ (hSigmaSpec _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem one_add_pow_le_exp {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def uniformHeightBound : Prop := ∀ (D : Datum2) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair g (Option d) e)) (Γ : Subgroup (SubFamily g)), 2 ≤ X → IsHeightBounded3 X h →
  MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, sameValueAt 4 (R.ρ j γ).1.1 1) → IsFiniteUpToGroup X S Γ →
  HasSubalgebraBound R c₀ X S → ∃ r y n β remaining_condition T A a, ParabolicData R (complexify2 h) S Γ X r y n β remaining_condition T ∧ FrameReduction c₀ R (complexify2 h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.level2 3, ‖act2 α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (act2 (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, HasTaggedMatrixLimit D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem zilber_pink2 (hRecursiveBound : FunctionalTranscendence.recursive_bound_spec) (bp : Siegel2.uniformHeightOrSubspace.UniformStatement) (ind : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists) (us : AnalyticDiscDistortionBound) (chartWithDiscriminant_holds : AnalyticDiscChainCover) (monoElt : algebraicPeriodicity) (periodStatement : periodicCurveStatement) (ch : BoundedFrobeniusPrime) : uniformHeightBound := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := chartWithDiscriminant_holds
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := cellsFromWires us D
  obtain ⟨c₄, periodStatement⟩ := periodStatement D
  obtain ⟨c, hc⟩ := exists_pow_dominates_cubic_and_sum c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX hGammaSpec hz hS hcon h4 hO hA => ?_⟩
  have hH := isBasedInDomain_of_compatible hS
  obtain ⟨n1, hIndexSpec⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, hPowNe, hD, ho, hfin, hnon, hcard, hsep, hSepBound⟩ :=
    bp d h X hX hGammaSpec (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hPowNe a (mem_ball_self hε) I I_mem_region
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hPowMono : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, ha0Spec, hc0, hR, hk, hBound, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hPowMono))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (hRecursiveBound _ _ e _ S Γ hS hcon.nonempty _ hb)
  have hPowCube : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, hKLeV, hV2, hV4, hVLast⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at hPowCube hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have hC4Nonneg : 0 ≤ c₄ * (2 * Z) := by positivity
    have hCZNonneg : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 hIndexSpec ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpMul : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hPowLeExp : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact one_add_pow_le_exp zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (act5 γ p.2.1) = act2 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', RelChain IntegralAdjoints k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ ha0Spec).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ ha0Spec).1 a' s).1.1).le) j
  obtain ⟨hA0, h₀⟩ := hBound 0 (mem_ball_self ha0Spec.1)
  obtain ⟨ε', hε', hEps⟩ := exists_local_disc_connecting_fiber hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hY := hPowNe y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : upperRay r y I ∈ ball (upperRay r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hMonoLeft, hMonoRight⟩ := monoElt _ d e _ S Γ X r y hS hO hY
  obtain ⟨T₀, hT₀, hTS, hT0Spec⟩ := hO (upperRay r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, IsUpperRayLift S r y β ∧ β I = actFiber γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', b1, b2, t, first_index_card_le_two_pow_T, hSpec48⟩ := hEps _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hMonoLeft I I_mem_region _ (hS.exists_stabilize_of_monotone γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have hRho := eqv_arithmeticAction (R.ρ j γ) (hf g R a'' b1 t first_index_card_le_two_pow_T j)
    rw [b2, hSpec48, ← hact _ hq', ← hact _ hq, ← e0] at hRho
    rw [e1]
    exact eqv_of_le (hm _ h₀ j) (hm _ (hS.exists_stabilize_of_monotone γ hγ _ hq) j) hPowLeExp (eqv_trans2 (by positivity) (by positivity) e2 hRho)
  choose β γ hγ hβ hBetaMem3 hMem55 using h1
  have h2 := fun i => (hMonoRight _ (hβ i)).2
  choose remaining_condition T hT hp0 hpX hper using h2
  have hM := fun i j => periodStatement (remaining_condition i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.hAnalytic2 j).comp (analyticOnNhd_fst (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, remaining_condition, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, hY, hT₀, hβ, fun β' hβ' => ?_, hMonoLeft, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨ha0Spec, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (hBound t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ hQLe hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I I_mem_region
    obtain ⟨δ, hδ, hmem⟩ := hT0Spec _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hMonoRight _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hBetaMem3, Equiv.symm_apply_apply, ← transform_mul _ _ _ (hH _ hq), action_inv_action7 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (act5 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact eqv_of_le (hs₀ j) (arithmeticAction_mem_of_terms _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (hPowLeExp.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := hBound ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (hSepBound m Q hQ hQLe)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := hSepBound 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 hIndexSpec)⟩
  · have hm2 := hm _ ((hβ i).2 I I_mem_region) j
    have hp : ((remaining_condition i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact one_add_pow_le_exp (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨eqv_of_le (hs₀ j) (arithmeticAction_mem_of_terms _ (hs₀ j)) hVW (eqv_trans2 (by positivity) hV0 (eqv_trans2 hV0 hV0 (hMem55 i j) (eqv_of_le hm2
      (arithmeticAction_mem_of_terms _ hm2) hp (hM i j).2.2.2.1)) (eqv_arithmeticAction _ (eqv_symm2 (hMem55 i j)))), fun b hb => eqv_of_le (hs₀ j) hb.1 hExpMul
      (eqv_trans2 hV0 hV0 (hMem55 i j) (eqv_of_le hm2 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end PureShimura2.FinitenessEstimates.encodedChartWitness
