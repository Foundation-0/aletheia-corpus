import ZilberPink.Siegel.ShortGeneratorsPunctures.Part03
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

theorem IsShortStepOff.mem_ball {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s t : ℂ} (h : IsShortStepOff P s t) :
    t ∈ ball s (infDist s P) := by
  have h0 := infDist_pos' hP hn h.1
  have h1 := h.2.2
  have h2 := min_le_left (infDist s P) (infDist t P)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  linarith

theorem SH1_holds : LocalLiftsOnDiscsOfParts := by
  intro _ j3 uniq lift g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ partOverLine S b o Set.univ, p.1 ∉ zer h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ partOverLine S b o Set.univ, 0 < infDist p.1 (zer h b o) := fun p hp => infDist_pos' hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ partOverLine S b o Set.univ, ∃ β : ℂ → Fib g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (zer h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (zer h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have rq : ∀ p ∈ partOverLine S b o Set.univ, ∀ q, r p q → q ∈ partOverLine S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.mem_ball hP hn)⟩
  have agree : ∀ p ∈ partOverLine S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := rq p hp q hr
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.mem_ball hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have sy : ∀ p ∈ partOverLine S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).mem_ball hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ partOverLine S b o Set.univ, ∀ γ ∈ Γ, (p.1, actF γ p.2) ∈ partOverLine S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.stable γ hγ _ hp.2⟩
  have an : ∀ p ∈ partOverLine S b o Set.univ, ∀ γ : Sp g,
      AnalyticOnNhd ℂ (fun t => actF γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    analyticAt_actF₂ j3 γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ partOverLine S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, actF γ p.2)) (fun t => actF γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (an p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.stable γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (actF γ) (h2 p hp).symm))
  have ok : ∀ p ∈ partOverLine S b o Set.univ, (el p).ok := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨isShortStepOff_of_norm_sub_le_infDist hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨sy p hp q hr,
    ⟨ok p hp, ok q (rq p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.mem_ball hP hn)).trans (congrArg (actF γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (an p hp γ t ht),
      fun t ht => hH _ (hc.stable γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, hcm⟩
  have hu : ∀ t, c t ∈ partOverLine S b o Set.univ := fun t => ⟨trivial, (hcm t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : PathInterval =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ partOverLine S b o A ∧ y ∈ partOverLine S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have c3 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    c3.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t b1 b2 b3
  have hop := isShortStepOff_of_norm_sub_le_infDist hP hn (hnot _ (hu s)) b1.le
  have hr : r (c s) (c t) :=
    ⟨hop, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (hop.mem_ball hP hn), b3⟩ ⟨(hu t).2, b2⟩ rfl)⟩
  exact ⟨.single ⟨hr, hcm s, hcm t⟩, .single ⟨sy _ (hu s) _ hr, hcm t, hcm s⟩⟩

theorem actF_one (j2 : AxSchanuelOnArc.J2) {g : ℕ} {e : Type} {q : Fib g e} (hq : q.1 ∈ HS g) : actF 1 q = q := by
  rw [actF, (j2 g).2.2.1 _ hq]
theorem actF_mul (j2 : AxSchanuelOnArc.J2) {g : ℕ} {e : Type} {q : Fib g e} (hq : q.1 ∈ HS g) (γ δ : Sp g) :
    actF (γ * δ) q = actF γ (actF δ q) := by
  rw [actF, actF, actF, ((j2 g).2.2.2 δ _ hq).2.2.2 γ]

@[reducible] def lineFiberAction (j2 : AxSchanuelOnArc.J2) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (Tot g d e)} {Γ : Subgroup (Sp g)} (hc : IsCov h S Γ) (hH : InSiegelHalfSpace S) (b o : d → ℂ) :
    MulAction Γ (partOverLine S b o Set.univ) where
  smul γ x := ⟨(x.1.1, actF γ.1 x.1.2), trivial, hc.stable γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, actF 1 x.1.2) = x.1 by rw [actF_one j2 (q := x.1.2) (hH _ x.2.2)])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, actF (γ.1 * δ.1) x.1.2) = (x.1.1, actF γ.1 (actF δ.1 x.1.2)) by
    rw [actF_mul j2 (q := x.1.2) (hH _ x.2.2)])

theorem shortGenerators_holds : ShortGeneratorsOfParts := by
  classical
  intro j2 c2d _ move ⟨C, two⟩ sm sh1
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY hnY hρ horb ⟨q₀, hq₀⟩ hj => ?_⟩
  have cv : Cv h S := ⟨fun p hp => (hc.mem p hp).1, c2d g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := sh1 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ partOverLine S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [partOverLine]
  let act := lineFiberAction j2 hc hH b o
  let el : partOverLine S b o Set.univ → El g := fun p => ⟨p.1.1, infDist p.1.1 (zer h b o), fun t => (σ p.1 t).1⟩
  let r : partOverLine S b o Set.univ → partOverLine S b o Set.univ → Prop := fun p q =>
    IsShortStepOff (zer h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : partOverLine S b o Set.univ) s, Steps (IsShortStepOff (zer h b o)) k x.1.1 s →
      ∃ y : partOverLine S b o Set.univ, y.1.1 = s ∧ Steps r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, steps_zero.1 hs, steps_zero.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := steps_succ.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball hP hn)⟩, rfl, steps_succ.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT1, -, hT3⟩ := horb b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (partOverLine S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : partOverLine S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT1, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : partOverLine S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := sm Γ (partOverLine S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ thick (zer h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hnY hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' cv hP hsep (fun s _ t ht h0 => ?_)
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
    obtain ⟨γ, hγ, a⟩ := hT3 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨G1, G2⟩ := key
  have adj : ∀ x y, r x y → Adj (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, Steps r k f₀ (γ • x) → Steps Adj (k + 1) (el f₀) ((el x).map (actV γ.1)) :=
    fun k γ x a => steps_succ.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (G1.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : Fib g e => actV γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

end SiegelZilberPink.SiegelHeightBound
