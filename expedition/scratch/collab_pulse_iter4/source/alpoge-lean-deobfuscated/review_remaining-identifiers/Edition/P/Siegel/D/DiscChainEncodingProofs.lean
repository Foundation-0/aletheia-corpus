/- Reading edition
Builds a group action on fiber points and proves the disc chain encoding and bounded
monodromy chain statements by combining lifting, overlap relations and chain length
estimates.
-/

import P.Siegel.O.OverlapChainLengthEstimates
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)

theorem IsNearPair.mem_ball_infDist {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s t : ℂ} (h : IsNearPair P s t) :
    t ∈ ball s (infDist s P) := by
  have h0 := infDist_pos_of_not_mem hP hn h.1
  have h1 := h.2.2
  have h2 := min_le_left (infDist s P) (infDist t P)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  linarith

theorem disc_chain_encoding : DiscChainEncodingAssembly := by
  intro _ hExists uniq lift g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, p.1 ∉ hPrimeCase h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, 0 < infDist p.1 (hPrimeCase h b o) := fun p hp => infDist_pos_of_not_mem hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∃ β : ℂ → StepFiber g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (hPrimeCase h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (hPrimeCase h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have hClosed : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q → q ∈ valuation_condition_algebraic_iff S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.mem_ball_infDist hP hn)⟩
  have agree : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := hClosed p hp q hr
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.mem_ball_infDist hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have hSymm : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).mem_ball_infDist hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ ∈ Γ, (p.1, actFiber γ p.2) ∈ valuation_condition_algebraic_iff S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.exists_stabilize_of_monotone γ hγ _ hp.2⟩
  have hGroupAct : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ : SubFamily g,
      AnalyticOnNhd ℂ (fun t => actFiber γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    analyticAt_boxFactor hExists γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, actFiber γ p.2)) (fun t => actFiber γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (hGroupAct p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.exists_stabilize_of_monotone γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (actFiber γ) (h2 p hp).symm))
  have ok : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, (el p).IsAnalyticDisc := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨near_of_dist_le_eleventh hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨hSymm p hp q hr,
    ⟨ok p hp, ok q (hClosed p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.mem_ball_infDist hP hn)).trans (congrArg (actFiber γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (hGroupAct p hp γ t ht),
      fun t ht => hH _ (hc.exists_stabilize_of_monotone γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, hcSpec⟩
  have hu : ∀ t, c t ∈ valuation_condition_algebraic_iff S b o Set.univ := fun t => ⟨trivial, (hcSpec t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : UnitInterval =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ valuation_condition_algebraic_iff S b o A ∧ y ∈ valuation_condition_algebraic_iff S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have hPathCont : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    hPathCont.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t b1 b2 first_index_card_le_two_pow_T
  have hBoundAtS := near_of_dist_le_eleventh hP hn (hnot _ (hu s)) b1.le
  have hr : r (c s) (c t) :=
    ⟨hBoundAtS, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (hBoundAtS.mem_ball_infDist hP hn), first_index_card_le_two_pow_T⟩ ⟨(hu t).2, b2⟩ rfl)⟩
  exact ⟨.single ⟨hr, hcSpec s, hcSpec t⟩, .single ⟨hSymm _ (hu s) _ hr, hcSpec t, hcSpec s⟩⟩

theorem boxFactor_one (hSum8 : AnalyticUniformization.hLambdaBounds) {g : ℕ} {e : Type} {q : StepFiber g e} (hq : q.1 ∈ heightSubmodule g) : actFiber 1 q = q := by
  rw [actFiber, (hSum8 g).2.2.1 _ hq]
theorem boxFactor_mul (hSum8 : AnalyticUniformization.hLambdaBounds) {g : ℕ} {e : Type} {q : StepFiber g e} (hq : q.1 ∈ heightSubmodule g) (γ δ : SubFamily g) :
    actFiber (γ * δ) q = actFiber γ (actFiber δ q) := by
  rw [actFiber, actFiber, actFiber, ((hSum8 g).2.2.2 δ _ hq).2.2.2 γ]

@[reducible] def fiberMulAction (hSum8 : AnalyticUniformization.hLambdaBounds) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} (hc : IsEquivariantSheetCover h S Γ) (hH : IsBasedInDomain S) (b o : d → ℂ) :
    MulAction Γ (valuation_condition_algebraic_iff S b o Set.univ) where
  smul γ x := ⟨(x.1.1, actFiber γ.1 x.1.2), trivial, hc.exists_stabilize_of_monotone γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, actFiber 1 x.1.2) = x.1 by rw [boxFactor_one hSum8 (q := x.1.2) (hH _ x.2.2)])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, actFiber (γ.1 * δ.1) x.1.2) = (x.1.1, actFiber γ.1 (actFiber δ.1 x.1.2)) by
    rw [boxFactor_mul hSum8 (q := x.1.2) (hH _ x.2.2)])

theorem monodromy_bounded_chain : MonodromyBoundedChainAssembly := by
  classical
  intro hSum8 hSumAux _ move ⟨C, two⟩ hMoveAux hMoveBound
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY hNormY hρ hConjugates ⟨q₀, hq₀⟩ hj => ?_⟩
  have hStruct : ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, hSumAux g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := hMoveBound g d e h S Γ b o hc hH hP hn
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
  obtain ⟨T₀, hT0Card, -, hT0Cover⟩ := hConjugates b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (valuation_condition_algebraic_iff S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : valuation_condition_algebraic_iff S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT0Card, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : valuation_condition_algebraic_iff S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := hMoveAux Γ (valuation_condition_algebraic_iff S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ squareThickening (hPrimeCase h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hNormY hρ hx hk₀)) ?_ ?_ rfl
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
