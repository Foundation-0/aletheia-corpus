/- Reading edition
Develops k-step chains of a relation, including the zero, successor, transitivity,
symmetry and flattening rules. It studies polynomials restricted to complex lines, whose
finite zero sets are roots, and constructs local analytic sections.
-/

import P.Siegel.M.MonodromyConnectivityStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)

section
variable {X Y : Type} {r : X → X → Prop} {k m : ℕ} {a b c : X}
theorem chain_zero_iff : RelChain r 0 a b ↔ a = b :=
  ⟨fun ⟨_, h0, h1, _⟩ => h0.symm.trans h1, fun h => ⟨fun _ => a, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
theorem chain_succ_iff : RelChain r (k + 1) a c ↔ ∃ b, RelChain r k a b ∧ r b c := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    exact ⟨x k, ⟨x, h0, rfl, fun i hi => h2 i (by omega)⟩, h1 ▸ h2 k (by omega)⟩
  · rintro ⟨b, ⟨x, h0, h1, h2⟩, h3⟩
    refine ⟨fun i => if i ≤ k then x i else c, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases h : i < k
    · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
    · obtain rfl : i = k := by omega
      simpa [h1] using h3
theorem chain_one_iff : RelChain r 1 a b ↔ r a b := by simp [chain_succ_iff, chain_zero_iff]
theorem RelChain.mono_of_refl (hkm2 : k ≤ m) (hb : r b b) (h : RelChain r k a b) : RelChain r m a b := by
  induction m, hkm2 using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact chain_succ_iff.2 ⟨b, ih, hb⟩
theorem RelChain.trans (h : RelChain r k a b) (h' : RelChain r m b c) : RelChain r (k + m) a c := by
  induction m generalizing c with
  | zero => exact chain_zero_iff.1 h' ▸ h
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := chain_succ_iff.1 h'
    exact chain_succ_iff.2 ⟨y, ih h1, h2⟩
theorem RelChain.symm (hs : ∀ x y, r x y → r y x) (h : RelChain r k a b) : RelChain r k b a := by
  induction k generalizing b with
  | zero => exact chain_zero_iff.2 (chain_zero_iff.1 h).symm
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := chain_succ_iff.1 h
    rw [add_comm]
    exact (chain_one_iff.2 (hs _ _ h2)).trans (ih h1)
theorem RelChain.map {r' : Y → Y → Prop} (f : X → Y) (hf : ∀ x y, r x y → r' (f x) (f y)) (h : RelChain r k a b) :
    RelChain r' k (f a) (f b) := by
  obtain ⟨x, h0, h1, h2⟩ := h
  exact ⟨fun i => f (x i), congrArg f h0, congrArg f h1, fun i hi => hf _ _ (h2 i hi)⟩
theorem RelChain.flat (h : RelChain (RelChain r k) m a b) : RelChain r (m * k) a b := by
  induction m generalizing b with
  | zero => rw [zero_mul]; exact chain_zero_iff.2 (chain_zero_iff.1 h)
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := chain_succ_iff.1 h
    rw [Nat.succ_mul]
    exact (ih h1).trans h2
theorem chain_refl_of_refl (hb : r b b) : RelChain r k b b := (chain_zero_iff.2 rfl).mono_of_refl (Nat.zero_le _) hb
end

theorem chain_field_results : ZeroEstimates := fun _ _ _ _ _ _ _ _ _ =>
  ⟨RelChain.mono_of_refl, RelChain.trans, RelChain.symm, chain_one_iff.symm, RelChain.map, RelChain.flat⟩

theorem assemble_height_transfer : mainImplication := by
  classical
  intro _ G X _ _ r F hF2 T k f₀ hr hs hi hF hTLeH hj hT h0
  set A := RelChain r (2 * k + 1) with hA
  have hARefl : ∀ x, A x x := fun x => chain_refl_of_refl (hr x)
  have As : ∀ x y, A x y → A y x := fun x y h => h.symm hs
  have isAlgebraicAlongCurve : ∀ (γ : G) x y, A x y → A (γ • x) (γ • y) := fun γ x y h => h.map _ (hi γ)
  have ind : ∀ Q : X → Prop, Q f₀ → (∀ f ∈ F, ∀ f' ∈ F, Q f → A f f' → Q f') → ∀ f ∈ F, Q f := by
    intro Q q0 qs f hf
    have : ∀ x, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ hF2 ∧ y ∈ hF2) f₀ x →
        ∀ f ∈ F, RelChain r k x f → Q f := by
      intro x hx
      induction hx with
      | refl => exact fun f hf h => qs _ h0 _ hf q0 (h.mono_of_refl (by omega) (hr _))
      | tail _ h2 ih =>
        intro f hf h
        obtain ⟨f1, hf1, h1⟩ := hTLeH _ h2.2.1
        refine qs _ hf1 _ hf (ih _ hf1 h1) ?_
        have := ((h1.symm hs).trans (chain_one_iff.2 h2.1)).trans h
        rwa [show k + 1 + k = 2 * k + 1 by ring] at this
    exact this f (hj _ h0 _ hf) f hf (chain_refl_of_refl (hr _))
  let B : ℕ → X → Prop := fun j f => ∃ γ : G, RelChain A j f₀ (γ • f)
  have hBSucc : ∀ j f, B j f → B (j + 1) f := fun j f ⟨γ, h⟩ => ⟨γ, h.mono_of_refl (by omega) (hARefl _)⟩
  have hBSmul : ∀ j (γ : G) f, B j (γ • f) ↔ B j f := fun j γ f =>
    ⟨fun ⟨δ, h⟩ => ⟨δ * γ, by rwa [mul_smul]⟩, fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have hBBase : ∀ j, B j f₀ := fun j => ⟨1, by rw [one_smul]; exact chain_refl_of_refl (hARefl _)⟩
  have hBDichotomy : ∀ j, (∀ f ∈ F, B j f) ∨ j + 1 ≤ (T.filter (B j)).card := by
    intro j
    induction j with
    | zero =>
      obtain ⟨γ, hγ⟩ := hT _ h0
      exact Or.inr (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hγ, (hBSmul _ _ _).2 (hBBase _)⟩⟩)
    | succ j ih =>
      rcases ih with ih | ih
      · exact Or.inl fun f hf => hBSucc _ _ (ih f hf)
      by_cases hc : ∀ f ∈ F, B (j + 1) f → B j f
      · refine Or.inl fun f hf => hBSucc _ _ (ind (B j) (hBBase _) ?_ f hf)
        rintro f _ f' hf' ⟨γ, h⟩ ha
        exact hc _ hf' ⟨γ, chain_succ_iff.2 ⟨_, h, isAlgebraicAlongCurve γ _ _ ha⟩⟩
      · push Not at hc
        obtain ⟨f, hf, h1, h2⟩ := hc
        obtain ⟨γ, hγ⟩ := hT _ hf
        refine Or.inr (lt_of_le_of_lt ih (Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩))
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, hBSucc _ _ (Finset.mem_filter.1 ht).2⟩
        · exact h2 ((hBSmul _ _ _).1 (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hγ, (hBSmul _ _ _).2 h1⟩))).2)
  have all : ∀ f ∈ F, B T.card f := (hBDichotomy T.card).resolve_right fun h => by
    have := Finset.card_filter_le T (B T.card)
    omega
  refine ⟨?_, fun f hf => ?_⟩
  · rw [eq_top_iff]
    intro γ _
    have := ind (fun y => ∀ γ' : G, RelChain A T.card f₀ (γ' • y) → γ'⁻¹ ∈ Submonoid.closure
      {γ : G | RelChain r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)}) ?_ ?_ (γ • f₀) (hF _ _ h0) γ⁻¹
      (by rw [inv_smul_smul]; exact chain_refl_of_refl (hARefl _))
    · simpa using this
    · intro γ' h
      refine Submonoid.subset_closure (RelChain.flat ?_)
      have := (h.map _ (isAlgebraicAlongCurve γ'⁻¹)).symm As
      rw [inv_smul_smul] at this
      exact this.mono_of_refl (by omega) (hARefl _)
    · intro f hf f' _ ih ha γ' h
      obtain ⟨γ₁, h1⟩ := all f hf
      rw [show γ'⁻¹ = γ₁⁻¹ * (γ₁ * γ'⁻¹) by group]
      refine mul_mem (ih _ h1) (Submonoid.subset_closure (RelChain.flat ?_))
      have h2 := (h.map _ (isAlgebraicAlongCurve (γ₁ * γ'⁻¹))).symm As
      rw [mul_smul γ₁ γ'⁻¹ (γ' • f'), inv_smul_smul] at h2
      have := (h1.trans (chain_one_iff.2 (isAlgebraicAlongCurve γ₁ _ _ ha))).trans h2
      rwa [show T.card + 1 + T.card = 2 * T.card + 1 by ring] at this
  · obtain ⟨γ, h⟩ := all f hf
    exact ⟨γ, RelChain.flat (h.mono_of_refl (by omega) (hARefl _))⟩

def linePolynomial3 {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) h
theorem linePolynomial_eval {d : Type} (h : MvPolynomial d ℂ) (b o : d → ℂ) (t : ℂ) :
    (linePolynomial3 h b o).eval t = eval (b + t • o) h := by
  unfold linePolynomial3
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i))) h = _
  congr 2
  funext i
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl
theorem linePolynomial_ne_zero {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    linePolynomial3 h b o ≠ 0 := fun h0 => hb (by
  have := linePolynomial_eval h b o 0
  rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact this.symm)
theorem lineZeroSet_eq_roots {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    hPrimeCase h b o = ((linePolynomial3 h b o).roots.toFinset : Set ℂ) := by
  ext t
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (linePolynomial_ne_zero hb o), Polynomial.IsRoot, linePolynomial_eval]
  rfl
theorem lineZeroSet_finite {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (o : d → ℂ) :
    (hPrimeCase h b o).Finite := lineZeroSet_eq_roots hb o ▸ Finset.finite_toSet _

theorem complement_connected_dense : BallComplementPreconnectedDense := by
  intro d _ D b w r hD
  constructor
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hfin := lineZeroSet_finite hx.2 (y - x)
    let γ : ℝ → ℝ → d → ℂ := fun s t => x + ((t : ℂ) + (s * (t * (1 - t)) : ℝ) * I) • (y - x)
    have hγ : Continuous fun z : ℝ × ℝ => γ z.1 z.2 := by simp only [γ]; fun_prop
    have hEventuallyBall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ ball w r := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      refine hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      have := (convex_ball w r).add_smul_sub_mem hx.1 hy.1 ht
      simpa [γ] using this
    obtain ⟨s, hs, hs'⟩ := ((infinite_of_mem_nhds (0 : ℝ) hEventuallyBall).sdiff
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
    have hd := (lineZeroSet_finite hx0 (z - b - x0)).countable.dense_compl ℝ 1
    have := map_mem_closure (f := fun t : ℂ => b + (x0 + t • (z - b - x0))) (t := {x | eval (x - b) D ≠ 0})
      (by fun_prop) hd (fun t ht => by simpa [hPrimeCase] using ht)
    simpa using this

theorem analyticAt_boxFactor (hStep53 : AnalyticUniformization.hJCube) {g : ℕ} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : SubFamily g)
    {σ : E → StepFiber g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ heightSubmodule g) :
    AnalyticAt ℂ (fun y => actFiber γ (σ y)) x :=
  ((((hStep53 g).2.2 γ).1 _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem exists_local_analytic_sections (hStep53 : AnalyticUniformization.hJCube) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} (hc : IsEquivariantSheetCover h S Γ) (hH : IsBasedInDomain S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → StepFiber g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => actFiber γ (σ x), fun x hx => analyticAt_boxFactor hStep53 γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.exists_stabilize_of_monotone γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

end Siegel2.uniformHeightOrSubspace
