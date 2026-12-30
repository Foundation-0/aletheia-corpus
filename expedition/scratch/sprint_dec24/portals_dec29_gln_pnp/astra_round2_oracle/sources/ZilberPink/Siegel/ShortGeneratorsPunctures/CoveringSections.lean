import ZilberPink.Siegel.HeightBound.ShortGeneratorStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

section
variable {X Y : Type} {r : X → X → Prop} {k m : ℕ} {a b c : X}
theorem steps_zero : Steps r 0 a b ↔ a = b :=
  ⟨fun ⟨_, h0, h1, _⟩ => h0.symm.trans h1, fun h => ⟨fun _ => a, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
theorem steps_succ : Steps r (k + 1) a c ↔ ∃ b, Steps r k a b ∧ r b c := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    exact ⟨x k, ⟨x, h0, rfl, fun i hi => h2 i (by omega)⟩, h1 ▸ h2 k (by omega)⟩
  · rintro ⟨b, ⟨x, h0, h1, h2⟩, h3⟩
    refine ⟨fun i => if i ≤ k then x i else c, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases h : i < k
    · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
    · obtain rfl : i = k := by omega
      simpa [h1] using h3
theorem steps_one : Steps r 1 a b ↔ r a b := by simp [steps_succ, steps_zero]
theorem Steps.pad (hkm : k ≤ m) (hb : r b b) (h : Steps r k a b) : Steps r m a b := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact steps_succ.2 ⟨b, ih, hb⟩
theorem Steps.trans (h : Steps r k a b) (h' : Steps r m b c) : Steps r (k + m) a c := by
  induction m generalizing c with
  | zero => exact steps_zero.1 h' ▸ h
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := steps_succ.1 h'
    exact steps_succ.2 ⟨y, ih h1, h2⟩
theorem Steps.symm (hs : ∀ x y, r x y → r y x) (h : Steps r k a b) : Steps r k b a := by
  induction k generalizing b with
  | zero => exact steps_zero.2 (steps_zero.1 h).symm
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := steps_succ.1 h
    rw [add_comm]
    exact (steps_one.2 (hs _ _ h2)).trans (ih h1)
theorem Steps.map {r' : Y → Y → Prop} (f : X → Y) (hf : ∀ x y, r x y → r' (f x) (f y)) (h : Steps r k a b) :
    Steps r' k (f a) (f b) := by
  obtain ⟨x, h0, h1, h2⟩ := h
  exact ⟨fun i => f (x i), congrArg f h0, congrArg f h1, fun i hi => hf _ _ (h2 i hi)⟩
theorem Steps.flat (h : Steps (Steps r k) m a b) : Steps r (m * k) a b := by
  induction m generalizing b with
  | zero => rw [zero_mul]; exact steps_zero.2 (steps_zero.1 h)
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := steps_succ.1 h
    rw [Nat.succ_mul]
    exact (ih h1).trans h2
theorem steps_refl (hb : r b b) : Steps r k b b := (steps_zero.2 rfl).pad (Nat.zero_le _) hb
end

theorem chainOperations_holds : ChainOperations := fun _ _ _ _ _ _ _ _ _ =>
  ⟨Steps.pad, Steps.trans, Steps.symm, steps_one.symm, Steps.map, Steps.flat⟩

theorem assembled_statement_holds : SvarcMilnorGeneratorsOfParts := by
  classical
  intro _ G X _ _ r F Th T k f₀ hr hs hi hF hTh hj hT h0
  set A := Steps r (2 * k + 1) with hA
  have Ar : ∀ x, A x x := fun x => steps_refl (hr x)
  have As : ∀ x y, A x y → A y x := fun x y h => h.symm hs
  have Ai : ∀ (γ : G) x y, A x y → A (γ • x) (γ • y) := fun γ x y h => h.map _ (hi γ)
  have ind : ∀ Q : X → Prop, Q f₀ → (∀ f ∈ F, ∀ f' ∈ F, Q f → A f f' → Q f') → ∀ f ∈ F, Q f := by
    intro Q q0 qs f hf
    have : ∀ x, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ Th ∧ y ∈ Th) f₀ x →
        ∀ f ∈ F, Steps r k x f → Q f := by
      intro x hx
      induction hx with
      | refl => exact fun f hf h => qs _ h0 _ hf q0 (h.pad (by omega) (hr _))
      | tail _ h2 ih =>
        intro f hf h
        obtain ⟨f1, hf1, h1⟩ := hTh _ h2.2.1
        refine qs _ hf1 _ hf (ih _ hf1 h1) ?_
        have := ((h1.symm hs).trans (steps_one.2 h2.1)).trans h
        rwa [show k + 1 + k = 2 * k + 1 by ring] at this
    exact this f (hj _ h0 _ hf) f hf (steps_refl (hr _))
  let B : ℕ → X → Prop := fun j f => ∃ γ : G, Steps A j f₀ (γ • f)
  have Bm : ∀ j f, B j f → B (j + 1) f := fun j f ⟨γ, h⟩ => ⟨γ, h.pad (by omega) (Ar _)⟩
  have Bi : ∀ j (γ : G) f, B j (γ • f) ↔ B j f := fun j γ f =>
    ⟨fun ⟨δ, h⟩ => ⟨δ * γ, by rwa [mul_smul]⟩, fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have B0 : ∀ j, B j f₀ := fun j => ⟨1, by rw [one_smul]; exact steps_refl (Ar _)⟩
  have grow : ∀ j, (∀ f ∈ F, B j f) ∨ j + 1 ≤ (T.filter (B j)).card := by
    intro j
    induction j with
    | zero =>
      obtain ⟨γ, hγ⟩ := hT _ h0
      exact Or.inr (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hγ, (Bi _ _ _).2 (B0 _)⟩⟩)
    | succ j ih =>
      rcases ih with ih | ih
      · exact Or.inl fun f hf => Bm _ _ (ih f hf)
      by_cases hc : ∀ f ∈ F, B (j + 1) f → B j f
      · refine Or.inl fun f hf => Bm _ _ (ind (B j) (B0 _) ?_ f hf)
        rintro f _ f' hf' ⟨γ, h⟩ ha
        exact hc _ hf' ⟨γ, steps_succ.2 ⟨_, h, Ai γ _ _ ha⟩⟩
      · push Not at hc
        obtain ⟨f, hf, h1, h2⟩ := hc
        obtain ⟨γ, hγ⟩ := hT _ hf
        refine Or.inr (lt_of_le_of_lt ih (Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩))
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, Bm _ _ (Finset.mem_filter.1 ht).2⟩
        · exact h2 ((Bi _ _ _).1 (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hγ, (Bi _ _ _).2 h1⟩))).2)
  have all : ∀ f ∈ F, B T.card f := (grow T.card).resolve_right fun h => by
    have := Finset.card_filter_le T (B T.card)
    omega
  refine ⟨?_, fun f hf => ?_⟩
  · rw [eq_top_iff]
    intro γ _
    have := ind (fun y => ∀ γ' : G, Steps A T.card f₀ (γ' • y) → γ'⁻¹ ∈ Submonoid.closure
      {γ : G | Steps r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)}) ?_ ?_ (γ • f₀) (hF _ _ h0) γ⁻¹
      (by rw [inv_smul_smul]; exact steps_refl (Ar _))
    · simpa using this
    · intro γ' h
      refine Submonoid.subset_closure (Steps.flat ?_)
      have := (h.map _ (Ai γ'⁻¹)).symm As
      rw [inv_smul_smul] at this
      exact this.pad (by omega) (Ar _)
    · intro f hf f' _ ih ha γ' h
      obtain ⟨γ₁, h1⟩ := all f hf
      rw [show γ'⁻¹ = γ₁⁻¹ * (γ₁ * γ'⁻¹) by group]
      refine mul_mem (ih _ h1) (Submonoid.subset_closure (Steps.flat ?_))
      have h2 := (h.map _ (Ai (γ₁ * γ'⁻¹))).symm As
      rw [mul_smul γ₁ γ'⁻¹ (γ' • f'), inv_smul_smul] at h2
      have := (h1.trans (steps_one.2 (Ai γ₁ _ _ ha))).trans h2
      rwa [show T.card + 1 + T.card = 2 * T.card + 1 by ring] at this
  · obtain ⟨γ, h⟩ := all f hf
    exact ⟨γ, Steps.flat (h.pad (by omega) (Ar _))⟩

def lineRestriction {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) h
theorem eval_lineRestriction {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) (t : ℂ) :
    (lineRestriction h b o).eval t = eval (b + t • o) h := by
  unfold lineRestriction
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i))) h = _
  congr 2
  funext i
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl
theorem lineRestriction_ne_zero {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    lineRestriction h b o ≠ 0 := fun h0 => hb (by
  have := eval_lineRestriction h b o 0
  rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact this.symm)
theorem zer_eq_roots_lineRestriction {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    zer h b o = ((lineRestriction h b o).roots.toFinset : Set ℂ) := by
  ext t
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (lineRestriction_ne_zero hb o), Polynomial.IsRoot, eval_lineRestriction]
  rfl
theorem lineZeros_finite {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    (zer h b o).Finite := zer_eq_roots_lineRestriction hb o ▸ Finset.finite_toSet _

theorem ZLb_holds : ZLb := by
  intro d _ D b w r hD
  constructor
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hfin := lineZeros_finite hx.2 (y - x)
    let γ : ℝ → ℝ → d → ℂ := fun s t => x + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * I) • (y - x)
    have hγ : Continuous fun z : ℝ × ℝ => γ z.1 z.2 := by simp only [γ]; fun_prop
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ ball w r := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      have := (convex_ball w r).add_smul_sub_mem hx.1 hy.1 ht
      simpa [γ] using this
    obtain ⟨s, hs, hs'⟩ := ((infinite_of_mem_nhds (0 : ℝ) hev).sdiff
      (hfin.image fun p => p.im / (p.re * (1 - p.re)))).nonempty
    refine ⟨γ s '' Set.Icc 0 1, ?_, ⟨0, by simp, by simp [γ]⟩, ⟨1, by simp, by simp [γ]⟩,
      isPreconnected_Icc.image _ (hγ.comp (Continuous.prodMk_right s)).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hs t ht, fun h0 => ?_⟩
    have t0 : t ≠ 0 := by rintro rfl; exact hx.2 (by simpa [γ] using h0)
    have t1 : 1 - t ≠ 0 := by
      intro h1
      obtain rfl : t = 1 := by linarith
      exact hy.2 (by simpa [γ] using h0)
    refine hs' ⟨(t : ℂ) + (s * (t * (1 - t)) : ℝ) * I, ?_, ?_⟩
    · show eval _ D = 0
      rw [← h0]; congr 2; simp only [γ]; abel
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, add_re, mul_re, mul_zero, mul_one, add_zero,
        zero_add, sub_zero]
      exact mul_div_cancel_right₀ _ (mul_ne_zero t0 t1)
  · obtain ⟨x0, hx0⟩ : ∃ x0, eval x0 D ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hD (MvPolynomial.funext fun x => by simpa using hc x)
    intro z
    have hd := (lineZeros_finite hx0 (z - b - x0)).countable.dense_compl ℝ 1
    have := map_mem_closure (f := fun t : ℂ => b + (x0 + t • (z - b - x0))) (t := {x | eval (x - b) D ≠ 0})
      (by fun_prop) hd (fun t ht => by simpa [zer] using ht)
    simpa using this

theorem analyticAt_actF₂ (j3 : AxSchanuelOnArc.J3) {g : ℕ} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : Sp g)
    {σ : E → Fib g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ HS g) :
    AnalyticAt ℂ (fun y => actF γ (σ y)) x :=
  ((((j3 g).2.2 γ).1 _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem cov_sec (j3 : AxSchanuelOnArc.J3) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (Tot g d e)} {Γ : Subgroup (Sp g)} (hc : IsCov h S Γ) (hH : InSiegelHalfSpace S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → Fib g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => actF γ (σ x), fun x hx => analyticAt_actF₂ j3 γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.stable γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

end SiegelZilberPink.SiegelHeightBound
