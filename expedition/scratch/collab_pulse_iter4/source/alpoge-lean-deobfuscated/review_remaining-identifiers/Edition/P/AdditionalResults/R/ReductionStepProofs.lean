/- Reading edition
Proves auxiliary steps of the reduction, including leading part properties, germ vanishing
ideals being prime, algebraic relations between analytic germs, and a bound on the number
of relevant prime ideals by a degree power.
-/

import Mathlib
import P.AdditionalResults.M.ModularPointCountReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.PointCountReduction.ReductionStepProofs

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.PointCountReduction

theorem eval_eq_of_eq_on_vars2 {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem eventually_eq_of_finite_values {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra hNonzero
  exact h2 ⟨h1, hNonzero⟩

theorem coeff_degreeOf_aeval_eq_eval_leading {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (c : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (leadingPartIn j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold leadingPartIn
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem eq_of_update_zero_eq {ι : Type} [DecidableEq ι] (j : ι) {μ ν : ι →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem leadingPart_ne_zero {ι : Type} [DecidableEq ι] (j : ι) {G : MvPolynomial ι ℂ} (hG : G ≠ 0) :
    leadingPartIn j G ≠ 0 := by
  have hNonzero : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨maxExponent, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support hNonzero (fun μ => μ j)
  have hd : maxExponent j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : maxExponent ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial _ _ => p.coeff (Finsupp.update maxExponent j 0)) h0
  unfold leadingPartIn at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single maxExponent, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine eq_of_update_zero_eq j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem leadingPart_vars_subset_erase {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (leadingPartIn j G).vars ⊆ G.vars.erase j := by
  unfold leadingPartIn
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem leadingPart_totalDegree_le {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (leadingPartIn j G).totalDegree ≤ G.totalDegree := by
  unfold leadingPartIn
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

theorem analyticAt_eval2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def germVanishingIdeal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem mem_germVanishingIdeal_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ germVanishingIdeal φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem germVanishingIdeal_isPrime {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (germVanishingIdeal φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [mem_germVanishingIdeal_iff] at h
    obtain ⟨v, hWitness⟩ := h.exists
    simp at hWitness
  · intro F G hFG
    rw [mem_germVanishingIdeal_iff] at hFG ⊢
    rw [mem_germVanishingIdeal_iff]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have hBallNhds : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have hAnalyticF : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v hWitness => analyticAt_eval2 F (hball v hWitness).1
    have hAnalyticG : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v hWitness => analyticAt_eval2 G (hball v hWitness).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset hBallNhds fun v hWitness => ?_
      by_contra hG
      have hEventuallyNe : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (hAnalyticG v hWitness).continuousAt.eventually_ne hG
      have hEvalZero39 : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [hEventuallyNe, Metric.isOpen_ball.mem_nhds hWitness] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have hEqOn7 := hAnalyticF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected hWitness hEvalZero39
      exact hF (Filter.mem_of_superset hBallNhds fun u hu => hEqOn7 hu)

theorem exists_relation_of_algebraic_germs {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := germVanishingIdeal φ 0
  have hIp : I.IsPrime := germVanishingIdeal_isPrime hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have hMkZero : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have hAevalMk : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have hEvalSubst : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← hAevalMk, MvPolynomial.aeval_rename]
    rfl
  let xGen : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have hTranscendental : Transcendental ℂ xGen := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval xGen p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, hMkZero, mem_germVanishingIdeal_iff] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have hIndepSingleton : M.Indep {xGen} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 hTranscendental
  have hConcentrated : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {xGen} := by
    intro c j R hc hR hSpec
    by_cases hcs : c = xGen
    · rw [hcs]
      exact M.subset_closure {xGen} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {xGen}) := by
      intro hc2
      let gg : Fin 2 → (insert c {xGen} : Set A) := ![⟨xGen, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro firstIdx secondIdx h
        fin_cases firstIdx <;> fin_cases secondIdx
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := hc2.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {xGen} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {xGen} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, hEvalSubst, hMkZero, mem_germVanishingIdeal_iff]
        refine hSpec.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have hcAlgebraic : IsAlgebraic (Algebra.adjoin ℂ (id '' {xGen})) c := by
      by_contra h
      exact hnot ⟨hIndepSingleton, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at hcAlgebraic
    exact hcAlgebraic
  have hα := hConcentrated α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := hConcentrated β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have hIndepAlphaBeta : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, hEvalSubst, hMkZero, mem_germVanishingIdeal_iff] at hH
    by_contra hContra7
    exact hcon H hContra7 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have hNonzero : α ≠ β := fun h => by
    have := hIndepAlphaBeta.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have hIndepPair : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact hIndepAlphaBeta.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [hIndepPair.eRk_eq_encard, Set.encard_pair hNonzero]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {xGen}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {xGen} := M.eRk_closure_eq _
      _ ≤ ({xGen} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem analyticAt_linearMap_comp {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAt_coord_apply_of_normed {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {bigN ℓ : ℕ} (j : Fin bigN)
    {u : W → X bigN ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAt_linearMap_comp ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin bigN → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this
theorem aeval_aeval_comp3 {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem eval_aeval_comp2 {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact aeval_aeval_comp3 ψ z P

theorem eq_zero_of_vanishing_on_affine_param {ι : Type} [DecidableEq ι] {k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {indices : Fin k → ι}
    (hinj : Function.Injective indices) (center3 base : ι → ℂ) {param2 : (Fin k → ℂ) → ι → ℂ}
    (hIndexJ : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      param2 v (indices i) = center3 (indices i) + ((T' : ℝ) : ℂ) * (base (indices i) + v i))
    {F : MvPolynomial ι ℂ} (hVarsSub2 : F.vars ⊆ Finset.univ.image indices)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (param2 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → ι → ℂ := fun v e =>
    if h : ∃ i, indices i = e then center3 e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (indices i) = center3 (indices i) + ((T' : ℝ) : ℂ) * (base (indices i) + v i) := by
    intro v i
    have h : ∃ i', indices i' = indices i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have hAgreeOnIndices : ∀ (a b : ι → ℂ), (∀ i, a (indices i) = b (indices i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply eval_eq_of_eq_on_vars2
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hVarsSub2 he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply analyticAt_eval2
    intro e
    by_cases h : ∃ i, indices i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have hEventually29 : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hIndexJ, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact hAgreeOnIndices _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hEventually29
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have hTNeZero : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (indices i) - center3 (indices i)) / ((T' : ℝ) : ℂ) - base (indices i)
  have hva : ∀ i, a (indices i) = w va (indices i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (indices i) - center3 (indices i)) hTNeZero
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [hAgreeOnIndices a (w va) hva]
  exact hz (Set.mem_univ va)

theorem prime_count_le_degree_pow (hC : ModularFiniteness.B.primeCountBound) {ι : Type} [Fintype ι] [DecidableEq ι] (hJ8 : Finset ι)
    (δ : ℕ) (hδ : 1 ≤ δ) (G : ι → MvPolynomial ι ℂ)
    (hG : ∀ j, j ∉ hJ8 → G j ≠ 0 ∧ (G j).vars ⊆ insert j hJ8 ∧ (G j).totalDegree ≤ δ)
    (Ps : Finset (Ideal (MvPolynomial ι ℂ)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ hJ8 → G j ∈ P) ∧
      ∀ F : MvPolynomial ι ℂ, F.vars ⊆ hJ8 → F ∈ P → F = 0) :
    Ps.card ≤ δ ^ (Fintype.card ι) := by
  have hG' : ∀ j, j ∉ hJ8 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑hJ8 : Set ι)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC ι hJ8 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial ι ℂ))) ⊆ ModularFiniteness.B.transversePrimes hJ8 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [ModularFiniteness.B.transversePrimes, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial ι ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (ModularFiniteness.B.transversePrimes hJ8 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card ι - hJ8.card) := hcard
    _ ≤ δ ^ (Fintype.card ι) := Nat.pow_le_pow_right hδ (Nat.sub_le _ _)

section frame

variable {M : ImportedModel} {T : ℕ → ℝ} {S : SetSequence M.K 0} {g : IntegerMatrixFamily M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Frame2 : ReductionData2 M}

theorem analyticAt_transport {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : Frame2.Spec T S g Λ Pm)
    (m : ℕ) {u : W → X Frame2.bigN Frame2.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => Frame2.basePoint11 m (u s) e) w := by
  have hFrameCoordAffine : (fun s => Frame2.basePoint11 m (u s) e) =
      fun s => (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (Frame2.eg e) :=
    funext fun s => hF.applyEq m _ e
  rw [hFrameCoordAffine]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_coord_apply_of_normed _ hu))

theorem curve_eq_emb_of_fibre_const (hF : Frame2.Spec T S g Λ Pm) :
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, ContinuousAt y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x) ∧
        Frame2.basePoint11 m (y s) = Frame2.basePoint11 m (Frame2.emb m x) ∧ Frame2.zeta m (y s) = Frame2.zeta m (Frame2.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = Frame2.emb m x := by
  filter_upwards [hF.torsion_card_eq_of_base_change] with m hm
  intro x hx y hy hy0 hEventually29
  have hx' : Frame2.emb m x ∈ Frame2.xLeft S m := by
    unfold ReductionData2.xLeft
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Frame2.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), hEventually29] with s hs1 hSqrtLe4
  exact hs1 hSqrtLe4.1 hSqrtLe4.2.1 hSqrtLe4.2.2.1 hSqrtLe4.2.2.2

theorem exists_algebraic_relation_in_param (hF : Frame2.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (indices : Fin k → M.ι) (hinj : Function.Injective indices) (y : ℂ → X Frame2.bigN Frame2.ℓ)
    (v : Fin k → ℂ)
    (hEventually4 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image indices → (Pm j m).vars ⊆ insert j (Finset.univ.image indices) ∧
      MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, Frame2.basePoint11 m (y s) e] P = 0 := by
  classical
  set hJ8 := Finset.univ.image indices with hJNonneg
  set c := Frame2.basePoint11 m (Frame2.emb m x) with hc
  have hcx : c = hBoxCompat (g m x) := by rw [hc, hF.firstMem m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, indices i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (indices i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', indices i' = indices i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have hIndexJ : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ hJ8, Frame2.basePoint11 m (y s) e' = c e' + β e' * s := by
    filter_upwards [hEventually4] with s hs
    intro e' hMemVars
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hMemVars
    rw [hc, hF.applyEq, hF.applyEq, hs.2 i, hβ]
    ring
  by_cases he : e ∈ hJ8
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [hIndexJ] with s hs
      simp [hs e he]
  · obtain ⟨hVarsSub2, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_aeval_comp3, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← coeff_degreeOf_aeval_eq_eval_leading, h1, Polynomial.coeff_zero]
    · filter_upwards [hEventually4, hIndexJ] with s hs hJs
      rw [eval_aeval_comp2]
      obtain ⟨i0, hEmbed6⟩ := hF.embedding2 e
      rw [← hs.1 i0, hEmbed6]
      apply eval_eq_of_eq_on_vars2
      intro e' hMemVars
      rcases Finset.mem_insert.1 (hVarsSub2 hMemVars) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem zeta_eventually_const_of_not_growth (hF : Frame2.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (indices : Fin k → M.ι) (hinj : Function.Injective indices) (Θ : (Fin k → ℂ) → X Frame2.bigN Frame2.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (hThetaZero2 : Θ 0 = Frame2.emb m x)
    (hThetaEventually : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Frame2.f i m (Θ v) = 0) ∧
      Frame2.h m (Θ v) = Frame2.h m (Frame2.emb m x) ∧
      ∀ i, (Θ v).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image indices → (Pm j m).vars ⊆ insert j (Finset.univ.image indices) ∧
      MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0)
    (hDecomp12 : ∃ (zeta7 : Fin M.K → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Frame2.zeta m x = zeta7 + projMap3 x)
    (hLocalLift : ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, AnalyticAt ℂ y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Frame2.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Frame2.basePoint11 m (y s) e, Frame2.basePoint11 m (y s) e'] H = 0) →
      hasAlgebraicDeformation M m x.1)
    (hnA : ¬ hasAlgebraicDeformation M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Frame2.zeta m (Θ v) = x.1 := by
  obtain ⟨zeta7, projMap3, hζ⟩ := hDecomp12
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and hThetaEventually)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), Frame2.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, hWitness, hVectorSpec⟩ := hex
  let y : ℂ → X Frame2.bigN Frame2.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs hWitness ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = Frame2.emb m x := by simp [y, hThetaZero2]
  have hSmulTendstoZero : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have hEventually4 := hSmulTendstoZero.eventually hThetaEventually
  have hZeroMemBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine hLocalLift y (hyA 0 hZeroMemBall) hy0 (hEventually4.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro hZetaEq7
    have hZetaAnalytic : AnalyticOnNhd ℂ (fun s => Frame2.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => Frame2.zeta m (y s)) = fun s => zeta7 + projMap3 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_linearMap_comp projMap3 (hyA s hs))
    have hEqOn7 := hZetaAnalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected hZeroMemBall hZetaEq7
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply hVectorSpec
    have := hEqOn7 h1
    simpa [y] using this
  · intro e e'
    have hEventuallyEquations : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + s * v i := by
      filter_upwards [hEventually4] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := exists_algebraic_relation_in_param hF m x hx k indices hinj y v hEventuallyEquations hLc e
    obtain ⟨Q, hQ, hQe⟩ := exists_algebraic_relation_in_param hF m x hx k indices hinj y v hEventuallyEquations hLc e'
    exact exists_relation_of_algebraic_germs (analyticAt_transport hF m (hyA 0 hZeroMemBall) e) (analyticAt_transport hF m (hyA 0 hZeroMemBall) e') hP hQ hPe hQe

theorem germ_ideal_kernel_props (hM : M.withinBounds) (hF : Frame2.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (indices : Fin k → M.ι) (hinj : Function.Injective indices) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X Frame2.bigN Frame2.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (hThetaZero2 : Θ 0 = Frame2.emb m x)
    (hThetaEventually : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Frame2.f i m (Θ v) = 0) ∧
      Frame2.h m (Θ v) = Frame2.h m (Frame2.emb m x) ∧
      ∀ i, (Θ v).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + v i)
    (hZetaEq7 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Frame2.zeta m (Θ v) = x.1)
    (hInj5 : ∀ᶠ x'' in 𝓝 (Frame2.emb m x), (∀ i, Frame2.f i m x'' = 0) →
      Frame2.h m x'' = Frame2.h m (Frame2.emb m x) → M.UniformPowerComparison m (Frame2.basePoint11 m x'') (Frame2.zeta m x'')) :
    (germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image indices →
      F ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0) ∧
    (∀ F ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0,
      MvPolynomial.eval (hBoxCompat (g m x)) F = 0) := by
  refine ⟨germVanishingIdeal_isPrime fun e => analyticAt_transport hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, hEmbed6⟩ := hF.embedding2 e
    rw [mem_germVanishingIdeal_iff]
    filter_upwards [hThetaEventually] with v hWitness
    show MvPolynomial.eval (Frame2.basePoint11 m (Θ v)) (Pm e m) = 0
    rw [← hEmbed6]
    exact hWitness.1 i0
  · intro F hEvalZero39 hVars
    refine eq_zero_of_vanishing_on_affine_param hTm hinj (fun e => (Frame2.hStepAux5 m e : ℂ)) (fun e => (Frame2.emb m x).1 (Frame2.eg e))
      ?_ hEvalZero39 hVars
    filter_upwards [hThetaEventually] with v hWitness
    intro i
    show Frame2.basePoint11 m (Θ v) (indices i) = (Frame2.hStepAux5 m (indices i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((Frame2.emb m x).1 (Frame2.eg (indices i)) + v i)
    rw [hF.applyEq, hWitness.2.2 i]
  · intro l
    rw [mem_germVanishingIdeal_iff]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (Frame2.emb m x)) := by
      rw [← hThetaZero2]
      exact hΘ.continuousAt.tendsto
    filter_upwards [hThetaEventually, hZetaEq7, ht.eventually hInj5] with v hWitness hz hA
    have hR := hM.eval_relations_eq_zero m _ _ (hA hWitness.1 hWitness.2.1) l
    rw [hz] at hR
    exact hR
  · intro F hVars
    have h0 : MvPolynomial.eval (Frame2.basePoint11 m (Θ 0)) F = 0 := (mem_germVanishingIdeal_iff.1 hVars).self_of_nhds
    rw [hThetaZero2, hF.firstMem m x hx] at h0
    exact h0

end frame

theorem no_bad_subdatum_holds : ModularFiniteness.PointCountReduction.NoBadSubdatum := by
  intro hMain27 M T S g Λ Pm Frame2 k indices hT hTendsto17 hF hLc S' hS' hSpecialLinear2 hExistsE
  set hJ8 := Finset.univ.image indices with hJNonneg
  have hEventuallyVars : ∀ᶠ m in PointCountHypotheses, ∀ j : M.ι, j ∉ hJ8 → ((Pm j m).vars ⊆ insert j hJ8 ∧
      ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ hJ8
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := hSpecialLinear2
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := ((hMain27 M T S g Λ Pm Frame2 hF).and (hTendsto17.and (hEventuallyVars.and
    (hExistsE.and (hcard.and (curve_eq_emb_of_fibre_const hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hMem67 := hS' m hx'
  unfold ReductionData2.xLeft at hMem67
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hMem67
  obtain ⟨y, hyA, hy0, hYCondition, hEventually4⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := Frame2.basePoint11 m (Frame2.emb m x) with hc
  have hcx : c = hBoxCompat (g m x) := by rw [hc, hF.firstMem m x hx]
  have hEventuallyCoordsOnJ : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ hJ8, Frame2.basePoint11 m (y u) e = c e := by
    filter_upwards [hEventually4] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.applyEq, hF.applyEq]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have hCoordEventuallyEq : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), Frame2.basePoint11 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ hJ8
    · exact hEventuallyCoordsOnJ.mono fun u hu => hu e he
    · obtain ⟨hVarsSub2, hlc⟩ := h3 e he
      have hLeadingCoeff := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with hQDef
      have hQ : Q ≠ 0 := by
        intro h0
        apply hLeadingCoeff
        rw [← hcx, ← coeff_degreeOf_aeval_eq_eval_leading, ← hQDef, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => Frame2.basePoint11 m (y u) e) 0 := by
        have : (fun u => Frame2.basePoint11 m (y u) e) =
            fun u => (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (Frame2.eg e) :=
          funext fun u => hF.applyEq m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have hEventuallyRoot : ∀ᶠ u in 𝓝 (0 : ℂ), Frame2.basePoint11 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [hEventually4, hEventuallyCoordsOnJ] with u hu hIndexJ
        obtain ⟨i0, hEmbed6⟩ := hF.embedding2 e
        have h0 : MvPolynomial.eval (Frame2.basePoint11 m (y u)) (Pm e m) = 0 := by
          rw [← hEmbed6]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, hQDef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_eq_of_eq_on_vars2
        intro i hi
        rcases Finset.mem_insert.1 (hVarsSub2 hi) with h | h
        · subst h
          simp
        · by_cases hEq37 : i = e
          · subst hEq37
            simp
          · simp only [if_neg hEq37, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (hIndexJ i h).symm
      have := eventually_eq_of_finite_values hφc (Polynomial.finite_setOfPred_isRoot hQ) hEventuallyRoot
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have hEventuallyFrameEq : ∀ᶠ u in 𝓝 (0 : ℂ), Frame2.basePoint11 m (y u) = Frame2.basePoint11 m (Frame2.emb m x) := by
    filter_upwards [Filter.eventually_all.2 hCoordEventuallyEq] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact hEventually4.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have hCurveConclusion := h6 x hx y hyc hy0 ((hEventually4.and (hEventuallyFrameEq.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.decompMem m x hx]⟩)
    apply hYCondition
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => Frame2.emb m x) hCurveConclusion]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, hEventuallyFrameEq.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem polynomial_relations_on_subdatum_holds : ModularFiniteness.PointCountReduction.relationOrLeadingPartsDichotomy := by
  intro hFiniteCover M T S g k hJ8 hT hTendsto17 hSpecialLinear2 hPointCondition hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := hPointCondition
  let polyCondition : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j hJ8 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) G = 0
  let coordPoly : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ hJ8 ∧ ∃ G, polyCondition j m G then h.2.choose else 0
  have hEventuallyPolyCondition : ∀ j, j ∉ hJ8 → ∀ᶠ m in PointCountHypotheses, polyCondition j m (coordPoly j m) := by
    intro j hj
    have hIndexJ : hasRelationOfDegree δ S g (insert j hJ8) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine hIndexJ.mono fun m hm => ?_
    have hh : j ∉ hJ8 ∧ ∃ G, polyCondition j m G := ⟨hj, hm⟩
    simp only [coordPoly, dif_pos hh]
    exact hh.2.choose_spec
  have hDegBound22 : ∀ e m, (coordPoly e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ hJ8 ∧ ∃ G, polyCondition e m G
    · simp only [coordPoly, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [coordPoly, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → FinsetSequence (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ hJ8 →
        MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (coordPoly j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ hJ8 ∧
        MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (coordPoly j m)) = 0
  have hcov : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ hJ8 → MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (coordPoly j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, hSubsetGrowth, hF⟩ := hFiniteCover (X M.K 0) T hT.1 S (Option M.ι) F hSpecialLinear2 hcov
  refine ⟨S', hsub, hSubsetGrowth, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨coordPoly, δ, hδ, hDegBound22, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ hJ8
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ hJ8 ∧ ∃ G, polyCondition e m G) := fun h => h.1 he
        simp only [coordPoly, dif_neg hh, map_zero]
      · exact (hEventuallyPolyCondition e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (hEventuallyPolyCondition j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ hJ8
    · exfalso
      have hSubsetEmpty : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [hSubsetEmpty] at hSubsetGrowth
      exact not_largeFamily_empty T hT.1 hSubsetGrowth
    · refine ⟨δ, (hEventuallyPolyCondition j hj).mono fun m hm => ?_⟩
      refine ⟨leadingPartIn j (coordPoly j m), leadingPart_ne_zero j hm.1, ?_, (leadingPart_totalDegree_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := leadingPart_vars_subset_erase j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem subdatum_pullback_holds : ModularFiniteness.PointCountReduction.SubdatumPullback := by
  intro hC hMain27 hFiniteCover M T S g Λ Pm Frame2 k indices δ hM hk hinj hT hTendsto17 hF hLc hδ hDegBound22 S' hS' hSpecialLinear2 hExistsE
  classical
  set hJ8 := Finset.univ.image indices with hJNonneg
  have hEventuallyVars : ∀ᶠ m in PointCountHypotheses, ∀ j : M.ι, j ∉ hJ8 → ((Pm j m).vars ⊆ insert j hJ8 ∧
      ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ hJ8
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.cardLe3
  have hz' : ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin M.K → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Frame2.zeta m x = zeta7 + projMap3 x :=
    hz.mono fun m hm => by
      obtain ⟨zeta7, projMap3, h1, -⟩ := hm
      exact ⟨zeta7, projMap3, h1⟩
  let shiftMap : ℕ → X Frame2.bigN Frame2.ℓ → (Fin k → ℂ) → X Frame2.bigN Frame2.ℓ := fun m x' =>
    if h : ModularFiniteness.GL.hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices) m x' then h.choose else fun _ => x'
  let pc : ℕ → X Frame2.bigN Frame2.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    germVanishingIdeal (fun v => Frame2.basePoint11 m (shiftMap m x' v)) 0
  have hPullSubsetS : boundedSubdatumEmbedding (Frame2.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have hEventuallyPullCondition : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.pull S S' m,
      (pc m (Frame2.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (Frame2.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ hJ8 → F ∈ pc m (Frame2.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (Frame2.emb m x)) ∧
      (∀ F ∈ pc m (Frame2.emb m x), MvPolynomial.eval (hBoxCompat (g m x)) F = 0) := by
    filter_upwards [hMain27 M T S g Λ Pm Frame2 hF, hTendsto17, hEventuallyVars, hExistsE, hF.encode, hz'] with m h1 h2 h3 h4 h5 h6
    intro x hx
    obtain ⟨hxS, hFilterProp⟩ := Finset.mem_filter.1 hx
    have hEmbeddedPointCondition : ModularFiniteness.GL.hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices) m (Frame2.emb m x) := h4 _ hFilterProp
    have hΘ : shiftMap m (Frame2.emb m x) = hEmbeddedPointCondition.choose := by simp only [shiftMap, dif_pos hEmbeddedPointCondition]
    have hs := hEmbeddedPointCondition.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, hShiftCondition, hShiftSpec⟩ := hs
    have hEventuallyShiftEquations : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Frame2.f i m (shiftMap m (Frame2.emb m x) v) = 0) ∧
        Frame2.h m (shiftMap m (Frame2.emb m x) v) = Frame2.h m (Frame2.emb m x) ∧
        ∀ i, (shiftMap m (Frame2.emb m x) v).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + v i :=
      hShiftSpec.mono fun v hWitness => ⟨hWitness.1, hWitness.2.1, fun i => by
        have := congrFun hWitness.2.2 i
        simpa using this⟩
    have hPolyVarsAndCoeff : ∀ j, j ∉ hJ8 → (Pm j m).vars ⊆ insert j hJ8 ∧
        MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have hZetaEq7 := zeta_eventually_const_of_not_growth hF m x hxS k indices hinj (shiftMap m (Frame2.emb m x)) hA hShiftCondition hEventuallyShiftEquations hPolyVarsAndCoeff h6
      (h1 x hxS) (h2 x hxS).2
    have hx' : Frame2.emb m x ∈ Frame2.xLeft S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact germ_ideal_kernel_props hM hF m x hxS k indices hinj hTm (shiftMap m (Frame2.emb m x)) hA hShiftCondition hEventuallyShiftEquations hZetaEq7
      (h5 _ hx')
  have hne' : ∀ᶠ m in PointCountHypotheses, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hSpecialLinear2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (Frame2.pull S S' m).image fun x => pc m (Frame2.emb m x)
  have hcard : ∀ᶠ m in PointCountHypotheses, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [hEventuallyPullCondition, hEventuallyVars, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have hMem67 := hS' m hx'
    unfold ReductionData2.xLeft at hMem67
    obtain ⟨x0, hxZeroMem, -⟩ := Finset.mem_image.1 hMem67
    refine prime_count_le_degree_pow hC hJ8 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, hDegBound22 j m⟩
      intro h0
      have hPolyZero : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 hxZeroMem
      rw [hPolyZero]
      simp [leadingPartIn]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F hEvalZero39 hVars => hp3 F hEvalZero39 hVars⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (Frame2.emb m x))) K
  let colorClass : Fin (K + 1) → FinsetSequence (X M.K 0) := fun i m =>
    (Frame2.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.pull S S' m, ∃ i, x ∈ colorClass i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hPullGrowth : EventuallyPowerLowerBound T (Frame2.pull S S') := by
    obtain ⟨η, hη, hc⟩ := hSpecialLinear2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (Frame2.pull S S' m).image (Frame2.emb m) := by
      intro x' hx'
      have hMem67 := hS' m hx'
      unfold ReductionData2.xLeft at hMem67
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hMem67
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, hColorGrowth, hFi⟩ :=
    hFiniteCover (X M.K 0) T hT.1 (Frame2.pull S S') (Fin (K + 1)) colorClass hPullGrowth hcov
  have hEventuallyNonempty : ∀ᶠ m in PointCountHypotheses, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hColorGrowth
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, hColorGrowth, ?_, ?_⟩
  · filter_upwards [hEventuallyPullCondition, hTendsto17, hcard, hEventuallyNonempty] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have hpZeroMemPull := hsub m hp0
    have hxS := hPullSubsetS m hxP
    have hpZeroMemS := hPullSubsetS m hpZeroMemPull
    have hPcMemList : pc m (Frame2.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (Frame2.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hpZeroMemPull)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ hPcMemList), min_eq_left (hlt _ hm0)] at c1 c2
    have hPcEqBase : pc m (Frame2.emb m x) = pc m (Frame2.emb m (p0 m)) :=
      (List.idxOf_inj hPcMemList).1 (c1.trans c2.symm)
    obtain ⟨hBaseRCondition, -⟩ := hR _ hpZeroMemS
    obtain ⟨hXRCondition, hRSpec⟩ := hR x hxS
    refine ⟨?_, hRSpec⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 hXRCondition hBaseRCondition fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [hPcEqBase] at hmem
    exact (hm _ hpZeroMemPull).2.2.2.2 _ hmem
  · filter_upwards [hEventuallyNonempty] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem eventually_nonempty_of_large {α : Type} {T : ℕ → ℝ} {S : FinsetSequence α} (hT : ModularFiniteness.GL.baseMultiplicity T) (hB : EventuallyPowerLowerBound T S) :
    ∀ᶠ m in PointCountHypotheses, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem subfamily_trans {α : Type} {S₁ S₂ S₃ : FinsetSequence α} (h₁ : boundedSubdatumEmbedding S₁ S₂) (h₂ : boundedSubdatumEmbedding S₂ S₃) :
    boundedSubdatumEmbedding S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem splitActions_mono {M : ImportedModel} {S S' : SetSequence M.K 0} {g : IntegerMatrixFamily M} (h : IsRegularResolution M S g) (hs : boundedSubdatumEmbedding S' S) :
    IsRegularResolution M S' g :=
  eventuallyOn_of_subfamily h hs

theorem hasRelationOfDegree_mono {M : ImportedModel} {δ : ℕ} {S S' : SetSequence M.K 0} {g : IntegerMatrixFamily M} {J : Finset M.ι}
    (h : hasRelationOfDegree δ S g J) (hs : boundedSubdatumEmbedding S' S) : hasRelationOfDegree δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem hasRelationOfDegree_degree_mono {M : ImportedModel} {δ δ' : ℕ} {S : SetSequence M.K 0} {g : IntegerMatrixFamily M} {J : Finset M.ι}
    (h : hasRelationOfDegree δ S g J) (hd : δ ≤ δ') : hasRelationOfDegree δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem relationsOnAllSubsets_mono {M : ImportedModel} {k : ℕ} {S S' : SetSequence M.K 0} {g : IntegerMatrixFamily M} (h : relationsOnAllSubsets S g k)
    (hs : boundedSubdatumEmbedding S' S) : relationsOnAllSubsets S' g k := by
  obtain ⟨δ, hδ, hIndexJ⟩ := h
  exact ⟨δ, hδ, fun J hJMem => hasRelationOfDegree_mono (hIndexJ J hJMem) hs⟩

theorem leadingPartsNonvanishing_mono {M : ImportedModel} {S S' : SetSequence M.K 0} {g : IntegerMatrixFamily M}
    {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {hJ8 : Finset M.ι} (h : leadingPartsNonvanishing S g Pm hJ8)
    (hs : boundedSubdatumEmbedding S' S) : leadingPartsNonvanishing S' g Pm hJ8 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem not_hasAlgebraicRelation_empty {M : ImportedModel} {T : ℕ → ℝ} {S : SetSequence M.K 0} {g : IntegerMatrixFamily M} (hT : ModularFiniteness.GL.baseMultiplicity T)
    (hB : EventuallyPowerLowerBound T S) (h : HasDegreeBound S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hGNonneg, hGBound, -, hGTail⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_of_large hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hGBound)
  have hz := hGTail x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hGNonneg
  rw [hC, hz, map_zero]

theorem relationRankStepFromTools_holds : ModularFiniteness.PointCountReduction.relationRankStepFromTools := by
  intro slotDegree hStabilizerProjEq pf pc n1 hExistsEstimate hExistsVector hComp hAOneLe hExistsRefinement hOneLeG hLogTwoLt hExistsLocalVector M T hM fr S g k hJ8 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := hOneLeG pf M T S g hJ8.card hJ8 hT hR hB hK rfl
  have hR1 := splitActions_mono hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hDegBound22, hDegLe29, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos hJ8.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact not_hasAlgebraicRelation_empty hT hB1 hrel
    · exact h0
  obtain ⟨reducedBounds, hsAux, hBSq, hMFourth⟩ := n1 M.K T S1 hB1
  have hRangeS1 := splitActions_mono hR1 hsAux
  obtain ⟨refinedSet, Frame2, hRefinedSubset, hSixthIterBound, hF⟩ := fr reducedBounds g hT hRangeS1 hBSq hMFourth Pm δ hDegBound22
    (fun e => eventuallyOn_of_subfamily (hDegLe29 e) hsAux)
  have hRangeT := splitActions_mono hRangeS1 hRefinedSubset
  have hRefinedSubsetSOne : boundedSubdatumEmbedding refinedSet S1 := subfamily_trans hRefinedSubset hsAux
  have hRefinedSubsetS : boundedSubdatumEmbedding refinedSet S := subfamily_trans hRefinedSubsetSOne hs1
  let indices : Fin hJ8.card → M.ι := fun i => ((hJ8.equivFin.symm i : hJ8) : M.ι)
  have hJi : Function.Injective indices := Subtype.val_injective.comp hJ8.equivFin.symm.injective
  have hIndicesImageEq : Finset.univ.image indices = hJ8 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (hJ8.equivFin.symm i).2
    · intro he
      exact ⟨hJ8.equivFin ⟨e, he⟩, by simp [indices]⟩
  have hPolyRelationOnImage : leadingPartsNonvanishing refinedSet g Pm (Finset.univ.image indices) := by
    rw [hIndicesImageEq]
    exact leadingPartsNonvanishing_mono hlc hRefinedSubsetSOne
  obtain ⟨estimate, hInt, hEstimateBound⟩ := hExistsEstimate M T refinedSet g (ModularFiniteness.GL.Loc T reducedBounds) Pm Frame2 hT hF
  obtain ⟨S', hs', hB', hex⟩ := slotDegree Frame2.bigN Frame2.ℓ Frame2.add7 Frame2.numRelations hJ8.card T hT.1 (Frame2.xLeft refinedSet) (estimate hSixthIterBound)
    hF.base Frame2.f hF.filtration3 hF.definable Frame2.h hF.rankLe (Frame2.eg ∘ indices) (hF.egInjective.comp hJi)
    (hInt hJ8.card indices)
  obtain ⟨hps, hPullBound⟩ := hEstimateBound S' hs' hB'
  have hpS : boundedSubdatumEmbedding (Frame2.pull refinedSet S') S := subfamily_trans hps hRefinedSubsetS
  have hmax : ∀ v, v ∈ ModularFiniteness.GL.Loc T (Frame2.pull refinedSet S') → v ∉ ModularFiniteness.GL.Loc T reducedBounds → False := by
    intro v hWitness hvMem10
    rw [hMFourth _ (subfamily_trans hps hRefinedSubset) hPullBound] at hWitness
    exact hvMem10 hWitness
  rcases hex with hw | ⟨hRel15, hrel⟩ | ⟨hRel19, hEq52, hConcentrated⟩ | h4 | ⟨hRel15, h5⟩
  ·
    obtain ⟨v, hvMem10, hWitness⟩ := hExistsVector M T refinedSet g (ModularFiniteness.GL.Loc T reducedBounds) Pm Frame2 hT hF S' hs' hw
    exact (hmax v hWitness hvMem10).elim
  ·
    refine ⟨Frame2.pull refinedSet S', hpS, hPullBound, hRel15, Or.inl ?_⟩
    have h2 := hLogTwoLt M T refinedSet g (ModularFiniteness.GL.Loc T reducedBounds) Pm Frame2 hT hF hJ8.card indices hJi S' hs' hrel
    rwa [hIndicesImageEq] at h2
  ·
    obtain ⟨v, hvMem10, hWitness⟩ := hExistsLocalVector M T refinedSet g (ModularFiniteness.GL.Loc T reducedBounds) Pm Frame2 hT hF hEq52.symm hRel19 S' hs' hConcentrated
    exact (hmax v hWitness hvMem10).elim
  ·
    exact (hAOneLe hComp M T refinedSet g (ModularFiniteness.GL.Loc T reducedBounds) Pm Frame2 hJ8.card indices hT hRangeT hF hPolyRelationOnImage S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', hgRefine, hR'', hC''⟩ := hExistsRefinement hStabilizerProjEq hComp pf M T refinedSet g (ModularFiniteness.GL.Loc T reducedBounds) Pm Frame2
      hJ8.card indices δ hM hRel15 hJi hT hRangeT hF hPolyRelationOnImage hδ hDegBound22 S' hs' hB' h5
    exact ⟨S'', subfamily_trans hs'' hpS, hgRefine, hRel15, Or.inr ⟨g', hR'', hC''⟩⟩

theorem local_uniformization : ModularFiniteness.PointCountReduction.LocalUniformization := by
  intro M T hL S g hT hR hB
  classical
  have h0 : ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M), IsRegularResolution M S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M), IsRegularResolution M S g → EventuallyPowerLowerBound T S →
      relationsOnAllSubsets S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : SetSequence M.K 0) (δ : ℕ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, hasRelationOfDegree δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subfamily_refl S, hB, le_rfl, by simp⟩
        · intro J hJNotMem _ ih2 hc
          obtain ⟨S1, deltaOne, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨hFirstBound, hSqrtLe4, hThirdBound, -, hLastBound⟩ := hL S1 g (k + 1) J hT (splitActions_mono hR hs1) hB1
            (relationsOnAllSubsets_mono hK hs1) (hc J (Finset.mem_insert_self J hJNotMem))
          rcases hLastBound with ⟨bound, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨hFirstBound, max deltaOne bound, subfamily_trans hSqrtLe4 hs1, hThirdBound, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact hasRelationOfDegree_degree_mono hrel (le_max_right _ _)
            · exact hasRelationOfDegree_degree_mono (hasRelationOfDegree_mono (hr1 J' hJ') hSqrtLe4) (le_max_left _ _)
          · exact (h0 hFirstBound g' hR' hThirdBound (ModularFiniteness.PointCountReduction.relationsOnAllSubsets_zero_of_constant hFirstBound g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hIndexJ => (Finset.mem_powersetCard.mp hIndexJ).2)
      exact ih S' g (splitActions_mono hR hs') hB'
        ⟨δ, hδ, fun J hIndexJ => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIndexJ⟩)⟩
  exact key (Fintype.card M.ι) S g hR hB (ModularFiniteness.PointCountReduction.relationsOnAllSubsets_top S g)

end

end ModularFiniteness.PointCountReduction.ReductionStepProofs
