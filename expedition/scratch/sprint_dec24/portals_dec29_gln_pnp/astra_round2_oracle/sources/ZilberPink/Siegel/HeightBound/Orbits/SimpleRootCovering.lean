import ZilberPink.Siegel.HeightBound.EquationStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.I
open Filter Topology Polynomial
open SiegelZilberPink.AxSchanuelOnArc
variable {g : ℕ} {μ d e : Type} [Fintype μ] [Fintype d] [Fintype e]

theorem lift (ca : AxSchanuelOnArc.C1a) (jg : AxSchanuelOnArc.J2g) (U : Unif g μ)
    (hs : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = actV γ v) {v₀} (h : v₀ ∈ U.Ω) :
    ∃ ψ : (μ → ℂ) → SymmetricCoordinateSpace g, AnalyticAt ℂ ψ (U.x v₀) ∧ (∀ᶠ v in 𝓝 v₀, ψ (U.x v) = v) ∧
      ∀ᶠ y in 𝓝 (U.x v₀), (∃ v ∈ U.Ω, U.x v = y) → ψ y ∈ U.Ω ∧ U.x (ψ y) = y := by
  let Q : SeparableEquationSystem μ (μ ⊕ Empty) := ⟨fun j => X - C (j.elim MvPolynomial.X Empty.elim), 1, one_ne_zero,
    fun j => by rw [leadingCoeff_X_sub_C], fun j => ⟨0, 1, by simp⟩⟩
  have hQ : ∀ v ∈ U.Ω, Sol U Q (U.x v) (v, Empty.elim) := fun v hv =>
    ⟨by simp [Q], hv, by rintro (j | ⟨⟨⟩⟩); simp [evP, Q]⟩
  obtain ⟨σ, s1, -, s2⟩ := ca g μ μ Empty U Q _ _ (hQ v₀ h)
  have k : ∀ᶠ v in 𝓝 v₀, (σ (U.x v)).1 = v := by
    filter_upwards [((U.an v₀ h).continuousAt.prodMk (continuousAt_id.prodMk
      continuousAt_const)).eventually s2, U.isOpen.mem_nhds h] with v h1 h2
    exact (congrArg Prod.fst (h1 (hQ v h2))).symm
  refine ⟨fun y => (σ y).1, analyticAt_fst.comp s1, k, ?_⟩
  obtain ⟨K, K1, K2, K3⟩ := U.proper _ (isCompact_closedBall (U.x v₀) 1)
  have := K2.eventually_forall_of_forall_eventually (x₀ := U.x v₀)
    (P := fun y v => U.x v = y → (σ y).1 ∈ U.Ω ∧ U.x (σ y).1 = y) fun v hv => by
      by_cases h0 : U.x v = U.x v₀
      · obtain ⟨γ, hγ, rfl⟩ := hs v (K1 hv) v₀ h h0
        filter_upwards [continuousAt_snd.eventually ((((jg g v).2 γ (U.detDenominatorNeZero γ hγ v
          (K1 hv))).1.continuousAt.eventually k).and (U.isOpen.mem_nhds (K1 hv)))] with z hz e
        obtain ⟨a, b⟩ := U.stable γ hγ _ hz.2
        rw [← e, ← b, hz.1]
        exact ⟨a, rfl⟩
      · exact ((((U.an v (K1 hv)).continuousAt.comp_of_eq (continuousAt_snd (p := (U.x v₀, v)))
          rfl).ne_iff_eventually_ne continuousAt_fst).1 h0).mono fun z h1 h2 => (h1 h2).elim
  filter_upwards [Metric.closedBall_mem_nhds _ one_pos, this] with y y1 y2
  rintro ⟨v, hv, rfl⟩
  obtain ⟨γ, hγ, h⟩ := K3 v hv y1
  exact y2 _ h (U.stable γ hγ v hv).2

omit [Fintype d] [Fintype e] in
theorem simple (Q : SeparableEquationSystem d e) {w} (h : MvPolynomial.eval w Q.h ≠ 0) {k y} (hy : evP (Q.P k) w y = 0) :
    evP (derivative (Q.P k)) w y ≠ 0 := fun h0 => h (by
  obtain ⟨u, v, e⟩ := Q.sep k
  have := congrArg (evP · w y) e
  simp only [evP] at hy h0 this
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, eval_add, eval_mul, eval_mul, hy, h0,
    mul_zero, mul_zero, add_zero, map_C, eval_C] at this
  exact this.symm)

omit [Fintype d] in
theorem exists_finset_roots_card_le_pow (Q : SeparableEquationSystem d e) {Y} (hY : ∀ k, (Q.P k).natDegree ≤ Y) (w) : ∃ F : Finset (e → ℂ),
    F.card ≤ Y ^ Fintype.card e ∧ (MvPolynomial.eval w Q.h ≠ 0 →
      ∀ s : e → ℂ, (∀ k, evP (Q.P k) w (s k) = 0) → s ∈ F) := by
  classical
  refine ⟨Fintype.piFinset fun k => ((Q.P k).map (MvPolynomial.eval w)).roots.toFinset,
    (Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ _ fun k _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hY k)))),
    fun h s hs => Fintype.mem_piFinset.2 fun k => Multiset.mem_toFinset.2
      ((mem_roots fun h0 => simple Q h (hs k) ?_).2 (hs k))⟩
  rw [evP, ← derivative_map, h0, derivative_zero, eval_zero]

structure Bas (Q : SeparableEquationSystem d e) (𝒞 : Set ((d → ℂ) × (e → ℂ))) : Prop where
  cl : IsClosed 𝒞
  root : ∀ p ∈ 𝒞, ∀ k, evP (Q.P k) p.1 (p.2 k) = 0
  op : ∀ p ∈ 𝒞, ∀ W ∈ 𝓝 p.2, ∀ᶠ w in 𝓝 p.1, ∃ s ∈ W, (w, s) ∈ 𝒞
  bd : ∀ w₀, ∃ K, IsCompact K ∧ ∀ᶠ w in 𝓝 w₀, ∀ s, (w, s) ∈ 𝒞 → s ∈ K

variable {Q : SeparableEquationSystem d e} {𝒞 : Set ((d → ℂ) × (e → ℂ))}

theorem Bas.branch (b : Bas Q 𝒞) (c0 : AxSchanuelOnArc.C0) {p} (hp : p ∈ 𝒞) (h : MvPolynomial.eval p.1 Q.h ≠ 0) :
    ∃ y : (d → ℂ) → e → ℂ, AnalyticAt ℂ y p.1 ∧ (∀ᶠ q in 𝓝 p, q ∈ 𝒞 → q.2 = y q.1) ∧
      ∀ᶠ w in 𝓝 p.1, (w, y w) ∈ 𝒞 := by
  choose y y1 _ _ y2 using fun k => c0 d (Q.P k) p.1 (p.2 k) (b.root p hp k) (simple Q h (b.root p hp k))
  have k : ∀ᶠ q in 𝓝 p, q ∈ 𝒞 → q.2 = fun k => y k q.1 := (eventually_all.2 fun k => ((by fun_prop :
    Continuous fun q : (d → ℂ) × (e → ℂ) => (q.1, q.2 k)).tendsto p).eventually (y2 k)).mono
      fun q h1 h2 => funext fun k => h1 k (b.root q h2 k)
  refine ⟨fun w k => y k w, analyticAt_pi_iff.2 y1, k, ?_⟩
  obtain ⟨A, hA, B, hB, s⟩ := mem_nhds_prod_iff.1 k
  filter_upwards [hA, b.op p hp B hB] with w h1 ⟨t, h2, h3⟩
  exact (s (Set.mk_mem_prod h1 h2) h3 : t = _) ▸ h3

theorem Bas.inj (b : Bas Q 𝒞) (c0 : AxSchanuelOnArc.C0) (x : (d → ℂ) × (e → ℂ)) (h : MvPolynomial.eval x.1 Q.h ≠ 0) :
    ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ 𝒞) := by
  by_cases hx : x ∈ 𝒞
  · obtain ⟨y, -, k, -⟩ := b.branch c0 hx h
    exact ⟨_, k, fun p hp q hq e => Prod.ext e (by rw [hp.1 hp.2, hq.1 hq.2, e])⟩
  · exact ⟨_, b.cl.isOpen_compl.mem_nhds hx, fun p hp => (hp.1 hp.2).elim⟩

theorem Bas.cover (b : Bas Q 𝒞) (c0 : AxSchanuelOnArc.C0) (ca : AxSchanuelOnArc.C1a) (jg : AxSchanuelOnArc.J2g) (U : Unif g μ) {Γ : Subgroup (Sp g)}
    (hΓ : Γ ≤ U.Γ) (hs : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, v' = actV γ v)
    {h : MvPolynomial d ℂ} {a : ℕ} (hh : Q.h = h ^ (a + 1)) (xs : (e → ℂ) → μ → ℂ)
    (hx : ∀ p ∈ 𝒞, MvPolynomial.eval p.1 h ≠ 0 → AnalyticAt ℂ xs p.2 ∧ ∃ v ∈ U.Ω, U.x v = xs p.2) :
    IsCov h {p : Tot g d e | MvPolynomial.eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ U.Ω ∧
      U.x p.2.1 = xs p.2.2} Γ := by
  have lf := fun v₀ => lift ca jg U (fun v a v' a' e => (hs v a v' a' e).imp fun γ h => ⟨hΓ h.1, h.2⟩)
    (v₀ := v₀)
  have h1 : ∀ {w}, MvPolynomial.eval w h ≠ 0 → MvPolynomial.eval w Q.h ≠ 0 := fun h0 => by
    rw [hh, map_pow]; exact pow_ne_zero _ h0
  refine ⟨fun h0 => Q.ne (by simp [hh, h0]), fun p hp => ⟨hp.1, fun γ hγ => U.detDenominatorNeZero γ (hΓ hγ) _ hp.2.2.1⟩,
    fun γ hγ p hp => ⟨hp.1, hp.2.1, (U.stable γ (hΓ hγ) _ hp.2.2.1).imp_right (·.trans hp.2.2.2)⟩,
    fun w₀ h0 => ?_, fun p hp => ?_⟩
  · obtain ⟨F, -, hF⟩ := exists_finset_roots_card_le_pow Q (fun k => Finset.le_sup (f := fun k => (Q.P k).natDegree)
      (Finset.mem_univ k)) w₀
    have fin : {s | (w₀, s) ∈ 𝒞}.Finite := F.finite_toSet.subset fun s h => hF (h1 h0) s (b.root _ h)
    have : ∀ s, (w₀, s) ∈ 𝒞 → ∃ σ : (d → ℂ) → Fib g e, (∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ σ w ∧
        MvPolynomial.eval w h ≠ 0 ∧ (w, (σ w).2) ∈ 𝒞 ∧ (σ w).1 ∈ U.Ω ∧ U.x (σ w).1 = xs (σ w).2) ∧
        ∀ᶠ q in 𝓝 (w₀, s), q ∈ 𝒞 → q.2 = (σ q.1).2 := fun s hs => by
      obtain ⟨y, y1, y2, y3⟩ := b.branch c0 hs (h1 h0)
      obtain ⟨x1, v, hv, x2⟩ := hx _ hs h0
      obtain ⟨ψ, p1, -, p2⟩ := lf v hv
      obtain rfl : s = y w₀ := y2.self_of_nhds hs
      rw [x2] at p1 p2
      refine ⟨fun w => (ψ (xs (y w)), y w), ?_, y2⟩
      filter_upwards [((p1.comp_of_eq (x1.comp_of_eq y1 rfl) rfl).prod y1).eventually_analyticAt,
        (MvPolynomial.continuous_eval h).continuousAt.eventually_ne h0, y3,
        (x1.comp_of_eq y1 rfl).continuousAt.eventually p2] with w a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4 (hx _ a3 a2).2⟩
    choose! σ s1 s2 using this
    obtain ⟨K, K1, K2⟩ := b.bd w₀
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 ((fin.eventually_all.2 s1).and (K2.and
      (K1.eventually_forall_of_forall_eventually (P := fun w t => (w, t) ∈ 𝒞 →
        ∃ s, (w₀, s) ∈ 𝒞 ∧ t = (σ s w).2) fun s _ => by
        by_cases hs : (w₀, s) ∈ 𝒞
        · exact (s2 s hs).mono fun q h1 h2 => ⟨s, hs, h1 h2⟩
        · exact mem_of_superset (b.cl.isOpen_compl.mem_nhds hs) fun q h1 h2 => (h1 h2).elim)))
    refine ⟨r, hr, _, fin.image σ, Set.forall_mem_image.2 fun s hs => ⟨fun w hw => ((H w hw).1 s hs).1,
      fun w hw => ((H w hw).1 s hs).2⟩, fun p hp hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H _ hw
    obtain ⟨s, a4, a5⟩ := a3 _ (a2 _ hp.2.1) hp.2.1
    obtain ⟨-, -, -, a6, a7⟩ := a1 s a4
    obtain ⟨γ, hγ, e⟩ := hs _ a6 _ hp.2.2.1 (by rw [a7, hp.2.2.2, a5])
    exact ⟨γ, hγ, _, ⟨s, a4, rfl⟩, Prod.ext e a5⟩
  · obtain ⟨W, w1, w2⟩ := b.inj c0 (p.1, p.2.2) (h1 hp.1)
    obtain ⟨ψ, -, p1, -⟩ := lf _ hp.2.2.1
    refine ⟨_, (((by fun_prop : Continuous fun q : Tot g d e => (q.1, q.2.2)).tendsto p).eventually w1).and
      (((by fun_prop : Continuous fun q : Tot g d e => q.2.1).tendsto p).eventually p1),
      fun q hq q' hq' e => ?_⟩
    have : q.2.2 = q'.2.2 := (Prod.ext_iff.1 (w2 ⟨hq.2.1, hq.1.2.1⟩ ⟨hq'.2.1, hq'.1.2.1⟩ e)).2
    exact Prod.ext e (Prod.ext (by rw [← hq.2.2, hq.1.2.2.2, this, ← hq'.1.2.2.2, hq'.2.2]) this)

theorem full (c2 : AxSchanuelOnArc.C2a) (jg : AxSchanuelOnArc.J2g) {h : MvPolynomial d ℂ} {S : Set (Tot g d e)} {Γ} (c : IsCov h S Γ) {p}
    (hp : p ∈ S) : ∃ Γ₁ ≤ Γ, IsCov h (connectedComponentIn S p) Γ₁ ∧ ∀ γ ∈ Γ,
      ∀ q ∈ connectedComponentIn S p, (q.1, actF γ q.2) ∈ connectedComponentIn S p → γ ∈ Γ₁ := by
  have sub := connectedComponentIn_subset S p
  have p0 := mem_connectedComponentIn hp
  have j := fun γ hγ q hq => (jg g _).2 γ ((c.mem q (sub hq)).2 γ hγ)
  have key : ∀ γ ∈ Γ, ∀ q ∈ connectedComponentIn S p, (q.1, actF γ q.2) ∈ connectedComponentIn S p →
      ∀ r ∈ connectedComponentIn S p, (r.1, actF γ r.2) ∈ connectedComponentIn S p :=
    fun γ hγ q hq h r hr => (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image
      (fun r : Tot g d e => (r.1, actF γ r.2)) fun r hr => (continuousAt_fst.prodMk
        (((j γ hγ r hr).1.continuousAt.comp_of_eq continuousAt_snd.fst rfl).prodMk
          continuousAt_snd.snd)).continuousWithinAt).subset_connectedComponentIn ⟨q, hq, rfl⟩
      (Set.forall_mem_image.2 fun r hr => c.stable γ hγ r (sub hr)) ⟨r, hr, rfl⟩)
  obtain ⟨Γ₀, h0, c0⟩ := c2 g d e h S Γ c p hp
  refine ⟨
    { carrier := {γ ∈ Γ | (p.1, actF γ p.2) ∈ connectedComponentIn S p}
      one_mem' := ⟨Γ.one_mem, by rw [actF, (jg g _).1]; exact p0⟩
      mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by
        rw [actF, ((j b hb.1 p p0).2.2.2 a).2]; exact key a ha.1 p p0 ha.2 _ hb.2⟩
      inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, key _ (Γ.inv_mem ha.1) _ ha.2 (by
        simp only [actF]
        rw [← ((j a ha.1 p p0).2.2.2 a⁻¹).2, inv_mul_cancel, (jg g _).1]
        exact p0) p p0⟩ }, fun γ h => h.1, ⟨c.ne, fun q hq => ⟨(c0.mem q hq).1, fun γ hγ =>
      (c.mem q (sub hq)).2 γ hγ.1⟩, fun γ hγ => key γ hγ.1 p p0 hγ.2, fun w hw => ?_, c0.inj⟩,
    fun γ hγ q hq h => ⟨hγ, key γ hγ q hq h p p0⟩⟩
  obtain ⟨r, hr, 𝓑, b1, b2, b3⟩ := c0.loc w hw
  exact ⟨r, hr, 𝓑, b1, b2, fun q hq h => (b3 q hq h).imp fun γ h => ⟨⟨h0 h.1, c0.stable γ h.1 p p0⟩, h.2⟩⟩

end SiegelZilberPink.SiegelHeightBound.I
