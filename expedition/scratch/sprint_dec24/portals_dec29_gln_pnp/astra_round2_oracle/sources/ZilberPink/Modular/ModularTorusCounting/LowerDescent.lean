import Mathlib
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount.DescLower

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount

theorem eval_eq_of_vars {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem eventually_eq_of_finite {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra hne
  exact h2 ⟨h1, hne⟩

theorem lc_coeff {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (c : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (lcIn j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold lcIn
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

theorem update_inj_of_eq {ι : Type} [DecidableEq ι] (j : ι) {μ ν : ι →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem lcIn_ne_zero {ι : Type} [DecidableEq ι] (j : ι) {G : MvPolynomial ι ℂ} (hG : G ≠ 0) :
    lcIn j G ≠ 0 := by
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨μ0, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support hne (fun μ => μ j)
  have hd : μ0 j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : μ0 ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial _ _ => p.coeff (Finsupp.update μ0 j 0)) h0
  unfold lcIn at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ0, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine update_inj_of_eq j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem vars_lcIn {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (lcIn j G).vars ⊆ G.vars.erase j := by
  unfold lcIn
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

theorem totalDegree_lcIn_le {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (lcIn j G).totalDegree ≤ G.totalDegree := by
  unfold lcIn
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

theorem analyticAt_mvPolynomial_eval₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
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

def germIdeal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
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

theorem mem_germIdeal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ germIdeal φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem germIdeal_prime {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (germIdeal φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [mem_germIdeal] at h
    obtain ⟨v, hv⟩ := h.exists
    simp at hv
  · intro F G hFG
    rw [mem_germIdeal] at hFG ⊢
    rw [mem_germIdeal]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have hBn : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have hanF : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v hv => analyticAt_mvPolynomial_eval₂ F (hball v hv).1
    have hanG : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v hv => analyticAt_mvPolynomial_eval₂ G (hball v hv).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset hBn fun v hv => ?_
      by_contra hG
      have hGc : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (hanG v hv).continuousAt.eventually_ne hG
      have hFv : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [hGc, Metric.isOpen_ball.mem_nhds hv] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have hEq := hanF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected hv hFv
      exact hF (Filter.mem_of_superset hBn fun u hu => hEq hu)

theorem alg_dep {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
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
  let I := germIdeal φ 0
  have hIp : I.IsPrime := germIdeal_prime hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have hmk : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have hmkX : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have hren : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← hmkX, MvPolynomial.aeval_rename]
    rfl
  let σ0 : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have htr : Transcendental ℂ σ0 := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval σ0 p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, hmk, mem_germIdeal] at hp0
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
  have hind1 : M.Indep {σ0} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 htr
  have hcl : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {σ0} := by
    intro c j R hc hR hRe
    by_cases hcs : c = σ0
    · rw [hcs]
      exact M.subset_closure {σ0} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {σ0}) := by
      intro hin
      let gg : Fin 2 → (insert c {σ0} : Set A) := ![⟨σ0, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro i1 i2 h
        fin_cases i1 <;> fin_cases i2
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := hin.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {σ0} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {σ0} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, hren, hmk, mem_germIdeal]
        refine hRe.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have hal : IsAlgebraic (Algebra.adjoin ℂ (id '' {σ0})) c := by
      by_contra h
      exact hnot ⟨hind1, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at hal
    exact hal
  have hα := hcl α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := hcl β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have hfam : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, hren, hmk, mem_germIdeal] at hH
    by_contra hH0
    exact hcon H hH0 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have hne : α ≠ β := fun h => by
    have := hfam.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have hind2 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact hfam.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [hind2.eRk_eq_encard, Set.encard_pair hne]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {σ0}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {σ0} := M.eRk_closure_eq _
      _ ≤ ({σ0} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem analyticAt_linearMap_comp₃ {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAt_fst_coord_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {Nt ℓ : ℕ} (j : Fin Nt)
    {u : W → X Nt ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAt_linearMap_comp₃ ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin Nt → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this
theorem aeval_aeval_comp {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem eval_aeval_comp {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact aeval_aeval_comp ψ z P

theorem germ_J0_zero {ι : Type} [DecidableEq ι] {k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {J0e : Fin k → ι}
    (hinj : Function.Injective J0e) (G0 base : ι → ℂ) {Θg : (Fin k → ℂ) → ι → ℂ}
    (hJ : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      Θg v (J0e i) = G0 (J0e i) + ((T' : ℝ) : ℂ) * (base (J0e i) + v i))
    {F : MvPolynomial ι ℂ} (hvars : F.vars ⊆ Finset.univ.image J0e)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (Θg v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → ι → ℂ := fun v e =>
    if h : ∃ i, J0e i = e then G0 e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (J0e i) = G0 (J0e i) + ((T' : ℝ) : ℂ) * (base (J0e i) + v i) := by
    intro v i
    have h : ∃ i', J0e i' = J0e i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have hagree : ∀ (a b : ι → ℂ), (∀ i, a (J0e i) = b (J0e i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply eval_eq_of_vars
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hvars he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply analyticAt_mvPolynomial_eval₂
    intro e
    by_cases h : ∃ i, J0e i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have hev : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hJ, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact hagree _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hev
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have hT'c : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (J0e i) - G0 (J0e i)) / ((T' : ℝ) : ℂ) - base (J0e i)
  have hva : ∀ i, a (J0e i) = w va (J0e i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (J0e i) - G0 (J0e i)) hT'c
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [hagree a (w va) hva]
  exact hz (Set.mem_univ va)

theorem card_primes_le_pow_card (hC : ZilberPinkModular.B.CommonPrimesBound) {ι : Type} [Fintype ι] [DecidableEq ι] (J0 : Finset ι)
    (δ : ℕ) (hδ : 1 ≤ δ) (G : ι → MvPolynomial ι ℂ)
    (hG : ∀ j, j ∉ J0 → G j ≠ 0 ∧ (G j).vars ⊆ insert j J0 ∧ (G j).totalDegree ≤ δ)
    (Ps : Finset (Ideal (MvPolynomial ι ℂ)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ J0 → G j ∈ P) ∧
      ∀ F : MvPolynomial ι ℂ, F.vars ⊆ J0 → F ∈ P → F = 0) :
    Ps.card ≤ δ ^ (Fintype.card ι) := by
  have hG' : ∀ j, j ∉ J0 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑J0 : Set ι)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC ι J0 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial ι ℂ))) ⊆ ZilberPinkModular.B.commonPrimes J0 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [ZilberPinkModular.B.commonPrimes, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial ι ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (ZilberPinkModular.B.commonPrimes J0 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card ι - J0.card) := hcard
    _ ≤ δ ^ (Fintype.card ι) := Nat.pow_le_pow_right hδ (Nat.sub_le _ _)

section frame

variable {M : Model} {T : ℕ → ℝ} {S : Seq M.K 0} {g : Chc M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Fr : Frm M}

theorem analyticAt_gOf_entry {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : Fr.Spec T S g Λ Pm)
    (m : ℕ) {u : W → X Fr.Nt Fr.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => Fr.gOf m (u s) e) w := by
  have ee : (fun s => Fr.gOf m (u s) e) =
      fun s => (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (Fr.eg e) :=
    funext fun s => hF.g_aff m _ e
  rw [ee]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_coord_comp _ hu))

theorem g4b (hF : Fr.Spec T S g Λ Pm) :
    ∀ᶠ m in Hy, ∀ x ∈ S m, ∀ y : ℂ → X Fr.Nt Fr.ℓ, ContinuousAt y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x) ∧
        Fr.gOf m (y s) = Fr.gOf m (Fr.emb m x) ∧ Fr.zeta m (y s) = Fr.zeta m (Fr.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = Fr.emb m x := by
  filter_upwards [hF.rigid] with m hm
  intro x hx y hy hy0 hev
  have hx' : Fr.emb m x ∈ Fr.ModelFrameCoordinatePoints S m := by
    unfold Frm.ModelFrameCoordinatePoints
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Fr.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), hev] with s hs1 hs2
  exact hs1 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2

theorem rel_entry (hF : Fr.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (J0e : Fin k → M.ι) (hinj : Function.Injective J0e) (y : ℂ → X Fr.Nt Fr.ℓ)
    (v : Fin k → ℂ)
    (hyev : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image J0e → (Pm j m).vars ⊆ insert j (Finset.univ.image J0e) ∧
      MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, Fr.gOf m (y s) e] P = 0 := by
  classical
  set J0 := Finset.univ.image J0e with hJ0
  set c := Fr.gOf m (Fr.emb m x) with hc
  have hcx : c = cZ (g m x) := by rw [hc, hF.g_at m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, J0e i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (J0e i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', J0e i' = J0e i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have hJ : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ J0, Fr.gOf m (y s) e' = c e' + β e' * s := by
    filter_upwards [hyev] with s hs
    intro e' he'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he'
    rw [hc, hF.g_aff, hF.g_aff, hs.2 i, hβ]
    ring
  by_cases he : e ∈ J0
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [hJ] with s hs
      simp [hs e he]
  · obtain ⟨hvars, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_aeval_comp, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← lc_coeff, h1, Polynomial.coeff_zero]
    · filter_upwards [hyev, hJ] with s hs hJs
      rw [eval_aeval_comp]
      obtain ⟨i0, hi0⟩ := hF.gen_poly e
      rw [← hs.1 i0, hi0]
      apply eval_eq_of_vars
      intro e' he'
      rcases Finset.mem_insert.1 (hvars he') with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem zeta_const (hF : Fr.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (J0e : Fin k → M.ι) (hinj : Function.Injective J0e) (Θ : (Fin k → ℂ) → X Fr.Nt Fr.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (hΘ0 : Θ 0 = Fr.emb m x)
    (hΘev : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Fr.f i m (Θ v) = 0) ∧
      Fr.h m (Θ v) = Fr.h m (Fr.emb m x) ∧
      ∀ i, (Θ v).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image J0e → (Pm j m).vars ⊆ insert j (Finset.univ.image J0e) ∧
      MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0)
    (hzaff : ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Fr.zeta m x = ζ0 + Lz x)
    (hG4m : ∀ y : ℂ → X Fr.Nt Fr.ℓ, AnalyticAt ℂ y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Fr.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Fr.gOf m (y s) e, Fr.gOf m (y s) e'] H = 0) →
      HasModelAnalyticArc M m x.1)
    (hnA : ¬ HasModelAnalyticArc M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Fr.zeta m (Θ v) = x.1 := by
  obtain ⟨ζ0, Lz, hζ⟩ := hzaff
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and hΘev)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), Fr.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, hv, hzv⟩ := hex
  let y : ℂ → X Fr.Nt Fr.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs hv ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = Fr.emb m x := by simp [y, hΘ0]
  have hlin : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have hyev := hlin.eventually hΘev
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine hG4m y (hyA 0 h0mem) hy0 (hyev.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro hzc
    have hzA : AnalyticOnNhd ℂ (fun s => Fr.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => Fr.zeta m (y s)) = fun s => ζ0 + Lz (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_linearMap_comp₃ Lz (hyA s hs))
    have hEq := hzA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h0mem hzc
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply hzv
    have := hEq h1
    simpa [y] using this
  · intro e e'
    have hyev' : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + s * v i := by
      filter_upwards [hyev] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := rel_entry hF m x hx k J0e hinj y v hyev' hLc e
    obtain ⟨Q, hQ, hQe⟩ := rel_entry hF m x hx k J0e hinj y v hyev' hLc e'
    exact alg_dep (analyticAt_gOf_entry hF m (hyA 0 h0mem) e) (analyticAt_gOf_entry hF m (hyA 0 h0mem) e') hP hQ hPe hQe

theorem point_prime (hM : M.Ok) (hF : Fr.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (J0e : Fin k → M.ι) (hinj : Function.Injective J0e) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X Fr.Nt Fr.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (hΘ0 : Θ 0 = Fr.emb m x)
    (hΘev : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Fr.f i m (Θ v) = 0) ∧
      Fr.h m (Θ v) = Fr.h m (Fr.emb m x) ∧
      ∀ i, (Θ v).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + v i)
    (hzc : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Fr.zeta m (Θ v) = x.1)
    (henc : ∀ᶠ x'' in 𝓝 (Fr.emb m x), (∀ i, Fr.f i m x'' = 0) →
      Fr.h m x'' = Fr.h m (Fr.emb m x) → M.Rl m (Fr.gOf m x'') (Fr.zeta m x'')) :
    (germIdeal (fun v => Fr.gOf m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image J0e →
      F ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0) ∧
    (∀ F ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0,
      MvPolynomial.eval (cZ (g m x)) F = 0) := by
  refine ⟨germIdeal_prime fun e => analyticAt_gOf_entry hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, hi0⟩ := hF.gen_poly e
    rw [mem_germIdeal]
    filter_upwards [hΘev] with v hv
    show MvPolynomial.eval (Fr.gOf m (Θ v)) (Pm e m) = 0
    rw [← hi0]
    exact hv.1 i0
  · intro F hFv hFm
    refine germ_J0_zero hTm hinj (fun e => (Fr.g0 m e : ℂ)) (fun e => (Fr.emb m x).1 (Fr.eg e))
      ?_ hFv hFm
    filter_upwards [hΘev] with v hv
    intro i
    show Fr.gOf m (Θ v) (J0e i) = (Fr.g0 m (J0e i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((Fr.emb m x).1 (Fr.eg (J0e i)) + v i)
    rw [hF.g_aff, hv.2.2 i]
  · intro l
    rw [mem_germIdeal]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (Fr.emb m x)) := by
      rw [← hΘ0]
      exact hΘ.continuousAt.tendsto
    filter_upwards [hΘev, hzc, ht.eventually henc] with v hv hz hA
    have hR := hM.R_zero m _ _ (hA hv.1 hv.2.1) l
    rw [hz] at hR
    exact hR
  · intro F hFm
    have h0 : MvPolynomial.eval (Fr.gOf m (Θ 0)) F = 0 := (mem_germIdeal.1 hFm).self_of_nhds
    rw [hΘ0, hF.g_at m x hx] at h0
    exact h0

end frame

theorem modelConstantOnArc_holds : ZilberPinkModular.MixedModularTorusCount.ModelConstantOnArc := by
  intro hG4 M T S g Λ Pm Fr k J0e hT hRun hF hLc S' hS' hBig hEx
  set J0 := Finset.univ.image J0e with hJ0
  have hLc' : ∀ᶠ m in Hy, ∀ j : M.ι, j ∉ J0 → ((Pm j m).vars ⊆ insert j J0 ∧
      ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := hBig
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := ((hG4 M T S g Λ Pm Fr hF).and (hRun.and (hLc'.and
    (hEx.and (hcard.and (g4b hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hx'S := hS' m hx'
  unfold Frm.ModelFrameCoordinatePoints at hx'S
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hx'S
  obtain ⟨y, hyA, hy0, hyd, hyev⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := Fr.gOf m (Fr.emb m x) with hc
  have hcx : c = cZ (g m x) := by rw [hc, hF.g_at m x hx]
  have hJev : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ J0, Fr.gOf m (y u) e = c e := by
    filter_upwards [hyev] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.g_aff, hF.g_aff]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have hent : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), Fr.gOf m (y u) e = c e := by
    intro e
    by_cases he : e ∈ J0
    · exact hJev.mono fun u hu => hu e he
    · obtain ⟨hvars, hlc⟩ := h3 e he
      have hlcx := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with hQdef
      have hQ : Q ≠ 0 := by
        intro h0
        apply hlcx
        rw [← hcx, ← lc_coeff, ← hQdef, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => Fr.gOf m (y u) e) 0 := by
        have : (fun u => Fr.gOf m (y u) e) =
            fun u => (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (Fr.eg e) :=
          funext fun u => hF.g_aff m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have hroot : ∀ᶠ u in 𝓝 (0 : ℂ), Fr.gOf m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [hyev, hJev] with u hu hJ
        obtain ⟨i0, hi0⟩ := hF.gen_poly e
        have h0 : MvPolynomial.eval (Fr.gOf m (y u)) (Pm e m) = 0 := by
          rw [← hi0]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, hQdef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_eq_of_vars
        intro i hi
        rcases Finset.mem_insert.1 (hvars hi) with h | h
        · subst h
          simp
        · by_cases hie : i = e
          · subst hie
            simp
          · simp only [if_neg hie, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (hJ i h).symm
      have := eventually_eq_of_finite hφc (Polynomial.finite_setOfPred_isRoot hQ) hroot
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have hgc : ∀ᶠ u in 𝓝 (0 : ℂ), Fr.gOf m (y u) = Fr.gOf m (Fr.emb m x) := by
    filter_upwards [Filter.eventually_all.2 hent] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact hyev.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have hyy := h6 x hx y hyc hy0 ((hyev.and (hgc.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.z_at m x hx]⟩)
    apply hyd
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => Fr.emb m x) hyy]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, hgc.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem L1c_holds : ZilberPinkModular.MixedModularTorusCount.L1c := by
  intro hPIG M T S g k J0 hT hRun hBig hState hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := hState
  let Prp : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j J0 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) G = 0
  let Gm : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ J0 ∧ ∃ G, Prp j m G then h.2.choose else 0
  have hGm : ∀ j, j ∉ J0 → ∀ᶠ m in Hy, Prp j m (Gm j m) := by
    intro j hj
    have hJ : HasRelationOfDegreeLe δ S g (insert j J0) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine hJ.mono fun m hm => ?_
    have hh : j ∉ J0 ∧ ∃ G, Prp j m G := ⟨hj, hm⟩
    simp only [Gm, dif_pos hh]
    exact hh.2.choose_spec
  have hdeg : ∀ e m, (Gm e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ J0 ∧ ∃ G, Prp e m G
    · simp only [Gm, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [Gm, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → SeqOf (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ J0 →
        MvPolynomial.eval (cZ (g m x)) (lcIn j (Gm j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ J0 ∧
        MvPolynomial.eval (cZ (g m x)) (lcIn j (Gm j m)) = 0
  have hcov : ∀ᶠ m in Hy, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ J0 → MvPolynomial.eval (cZ (g m x)) (lcIn j (Gm j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, hBig', hF⟩ := hPIG (X M.K 0) T hT.1 S (Option M.ι) F hBig hcov
  refine ⟨S', hsub, hBig', ?_⟩
  cases o with
  | none =>
    right
    refine ⟨Gm, δ, hδ, hdeg, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ J0
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ J0 ∧ ∃ G, Prp e m G) := fun h => h.1 he
        simp only [Gm, dif_neg hh, map_zero]
      · exact (hGm e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (hGm j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ J0
    · exfalso
      have hS'e : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [hS'e] at hBig'
      exact not_big_empty T hT.1 hBig'
    · refine ⟨δ, (hGm j hj).mono fun m hm => ?_⟩
      refine ⟨lcIn j (Gm j m), lcIn_ne_zero j hm.1, ?_, (totalDegree_lcIn_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := vars_lcIn j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem L1b_holds : ZilberPinkModular.MixedModularTorusCount.L1b := by
  intro hC hG4 hPIG M T S g Λ Pm Fr k J0e δ hM hk hinj hT hRun hF hLc hδ hdeg S' hS' hBig hEx
  classical
  set J0 := Finset.univ.image J0e with hJ0
  have hLc' : ∀ᶠ m in Hy, ∀ j : M.ι, j ∉ J0 → ((Pm j m).vars ⊆ insert j J0 ∧
      ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.zeta_aff
  have hz' : ∀ᶠ m in Hy, ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Fr.zeta m x = ζ0 + Lz x :=
    hz.mono fun m hm => by
      obtain ⟨ζ0, Lz, h1, -⟩ := hm
      exact ⟨ζ0, Lz, h1⟩
  let Θc : ℕ → X Fr.Nt Fr.ℓ → (Fin k → ℂ) → X Fr.Nt Fr.ℓ := fun m x' =>
    if h : ZilberPinkModular.GL.Exit5 Fr.f Fr.h (Fr.eg ∘ J0e) m x' then h.choose else fun _ => x'
  let pc : ℕ → X Fr.Nt Fr.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    germIdeal (fun v => Fr.gOf m (Θc m x' v)) 0
  have hpullS : IsSubsequenceOfSets (Fr.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have hpt : ∀ᶠ m in Hy, ∀ x ∈ Fr.pull S S' m,
      (pc m (Fr.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (Fr.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ J0 → F ∈ pc m (Fr.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (Fr.emb m x)) ∧
      (∀ F ∈ pc m (Fr.emb m x), MvPolynomial.eval (cZ (g m x)) F = 0) := by
    filter_upwards [hG4 M T S g Λ Pm Fr hF, hRun, hLc', hEx, hF.encode, hz'] with m h1 h2 h3 h4 h5 h6
    intro x hx
    obtain ⟨hxS, hxS'⟩ := Finset.mem_filter.1 hx
    have hE5 : ZilberPinkModular.GL.Exit5 Fr.f Fr.h (Fr.eg ∘ J0e) m (Fr.emb m x) := h4 _ hxS'
    have hΘ : Θc m (Fr.emb m x) = hE5.choose := by simp only [Θc, dif_pos hE5]
    have hs := hE5.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, hA0, hAev⟩ := hs
    have hAev' : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Fr.f i m (Θc m (Fr.emb m x) v) = 0) ∧
        Fr.h m (Θc m (Fr.emb m x) v) = Fr.h m (Fr.emb m x) ∧
        ∀ i, (Θc m (Fr.emb m x) v).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + v i :=
      hAev.mono fun v hv => ⟨hv.1, hv.2.1, fun i => by
        have := congrFun hv.2.2 i
        simpa using this⟩
    have hLcx : ∀ j, j ∉ J0 → (Pm j m).vars ⊆ insert j J0 ∧
        MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have hzc := zeta_const hF m x hxS k J0e hinj (Θc m (Fr.emb m x)) hA hA0 hAev' hLcx h6
      (h1 x hxS) (h2 x hxS).2
    have hx' : Fr.emb m x ∈ Fr.ModelFrameCoordinatePoints S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact point_prime hM hF m x hxS k J0e hinj hTm (Θc m (Fr.emb m x)) hA hA0 hAev' hzc
      (h5 _ hx')
  have hne' : ∀ᶠ m in Hy, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hBig
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (Fr.pull S S' m).image fun x => pc m (Fr.emb m x)
  have hcard : ∀ᶠ m in Hy, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [hpt, hLc', hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have hx'S := hS' m hx'
    unfold Frm.ModelFrameCoordinatePoints at hx'S
    obtain ⟨x0, hx0S, -⟩ := Finset.mem_image.1 hx'S
    refine card_primes_le_pow_card hC J0 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, hdeg j m⟩
      intro h0
      have h0' : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 hx0S
      rw [h0']
      simp [lcIn]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F hFv hFm => hp3 F hFv hFm⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (Fr.emb m x))) K
  let Fc : Fin (K + 1) → SeqOf (X M.K 0) := fun i m =>
    (Fr.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in Hy, ∀ x ∈ Fr.pull S S' m, ∃ i, x ∈ Fc i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hBigPull : Big T (Fr.pull S S') := by
    obtain ⟨η, hη, hc⟩ := hBig
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (Fr.pull S S' m).image (Fr.emb m) := by
      intro x' hx'
      have hx'S := hS' m hx'
      unfold Frm.ModelFrameCoordinatePoints at hx'S
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hx'S
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, hBig'', hFi⟩ :=
    hPIG (X M.K 0) T hT.1 (Fr.pull S S') (Fin (K + 1)) Fc hBigPull hcov
  have hne'' : ∀ᶠ m in Hy, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hBig''
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, hBig'', ?_, ?_⟩
  · filter_upwards [hpt, hRun, hcard, hne''] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have hp0P := hsub m hp0
    have hxS := hpullS m hxP
    have hp0S := hpullS m hp0P
    have hmx : pc m (Fr.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (Fr.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hp0P)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ hmx), min_eq_left (hlt _ hm0)] at c1 c2
    have hsame : pc m (Fr.emb m x) = pc m (Fr.emb m (p0 m)) :=
      (List.idxOf_inj hmx).1 (c1.trans c2.symm)
    obtain ⟨hgood0, -⟩ := hR _ hp0S
    obtain ⟨hgoodx, hnAx⟩ := hR x hxS
    refine ⟨?_, hnAx⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 hgoodx hgood0 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [hsame] at hmem
    exact (hm _ hp0P).2.2.2.2 _ hmem
  · filter_upwards [hne''] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem big_nonempty {α : Type} {T : ℕ → ℝ} {S : SeqOf α} (hT : ZilberPinkModular.GL.TT T) (hB : Big T S) :
    ∀ᶠ m in Hy, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem subS_trans' {α : Type} {S₁ S₂ S₃ : SeqOf α} (h₁ : IsSubsequenceOfSets S₁ S₂) (h₂ : IsSubsequenceOfSets S₂ S₃) :
    IsSubsequenceOfSets S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem run_sub {M : Model} {S S' : Seq M.K 0} {g : Chc M} (h : Run M S g) (hs : IsSubsequenceOfSets S' S) :
    Run M S' g :=
  on_sub h hs

theorem hasRelationOfDegreeLe_of_subseq {M : Model} {δ : ℕ} {S S' : Seq M.K 0} {g : Chc M} {J : Finset M.ι}
    (h : HasRelationOfDegreeLe δ S g J) (hs : IsSubsequenceOfSets S' S) : HasRelationOfDegreeLe δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem hasRelationOfDegreeLe_mono₂ {M : Model} {δ δ' : ℕ} {S : Seq M.K 0} {g : Chc M} {J : Finset M.ι}
    (h : HasRelationOfDegreeLe δ S g J) (hd : δ ≤ δ') : HasRelationOfDegreeLe δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem stateK_sub {M : Model} {k : ℕ} {S S' : Seq M.K 0} {g : Chc M} (h : StateK S g k)
    (hs : IsSubsequenceOfSets S' S) : StateK S' g k := by
  obtain ⟨δ, hδ, hJ⟩ := h
  exact ⟨δ, hδ, fun J hJc => hasRelationOfDegreeLe_of_subseq (hJ J hJc) hs⟩

theorem modelLeadingCoeffCondition_of_subseq {M : Model} {S S' : Seq M.K 0} {g : Chc M}
    {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {J0 : Finset M.ι} (h : ModelLeadingCoeffCondition S g Pm J0)
    (hs : IsSubsequenceOfSets S' S) : ModelLeadingCoeffCondition S' g Pm J0 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem not_hasBoundedDegreeRelation_empty {M : Model} {T : ℕ → ℝ} {S : Seq M.K 0} {g : Chc M} (hT : ZilberPinkModular.GL.TT T)
    (hB : Big T S) (h : HasBoundedDegreeRelation S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hG0, hGv, -, hGz⟩, ⟨x, hx⟩⟩ := (hδ.and (big_nonempty hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp hGv)
  have hz := hGz x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hG0
  rw [hC, hz, map_zero]

theorem relationOrConstantChoiceOfTower_holds : ZilberPinkModular.MixedModularTorusCount.RelationOrConstantChoiceOfTower := by
  intro tw com pf pc n1 g3p g3w g4 l1a l1b l1c l2u l3u M T hM fr S g k J0 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := l1c pf M T S g J0.card J0 hT hR hB hK rfl
  have hR1 := run_sub hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hdeg, hvan, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos J0.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact not_hasBoundedDegreeRelation_empty hT hB1 hrel
    · exact h0
  obtain ⟨S4, hs4, hB4, hM4⟩ := n1 M.K T S1 hB1
  have hR4 := run_sub hR1 hs4
  obtain ⟨S6, Fr, hs6, hB6, hF⟩ := fr S4 g hT hR4 hB4 hM4 Pm δ hdeg
    (fun e => on_sub (hvan e) hs4)
  have hR6 := run_sub hR4 hs6
  have hs61 : IsSubsequenceOfSets S6 S1 := subS_trans' hs6 hs4
  have hs6S : IsSubsequenceOfSets S6 S := subS_trans' hs61 hs1
  let J0e : Fin J0.card → M.ι := fun i => ((J0.equivFin.symm i : J0) : M.ι)
  have hJi : Function.Injective J0e := Subtype.val_injective.comp J0.equivFin.symm.injective
  have hJim : Finset.univ.image J0e = J0 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (J0.equivFin.symm i).2
    · intro he
      exact ⟨J0.equivFin ⟨e, he⟩, by simp [J0e]⟩
  have hlc6 : ModelLeadingCoeffCondition S6 g Pm (Finset.univ.image J0e) := by
    rw [hJim]
    exact modelLeadingCoeffCondition_of_subseq hlc hs61
  obtain ⟨hBx, hInt, hpull⟩ := g3p M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF
  obtain ⟨S', hs', hB', hex⟩ := tw Fr.Nt Fr.ℓ Fr.na Fr.ℓ1 J0.card T hT.1 (Fr.ModelFrameCoordinatePoints S6) (hBx hB6)
    hF.base Fr.f hF.gen_inF hF.gen_zero Fr.h hF.ℓ1_le (Fr.eg ∘ J0e) (hF.indexMap_injective.comp hJi)
    (hInt J0.card J0e)
  obtain ⟨hps, hpB⟩ := hpull S' hs' hB'
  have hpS : IsSubsequenceOfSets (Fr.pull S6 S') S := subS_trans' hps hs6S
  have hmax : ∀ v, v ∈ ZilberPinkModular.GL.Loc T (Fr.pull S6 S') → v ∉ ZilberPinkModular.GL.Loc T S4 → False := by
    intro v hv hvn
    rw [hM4 _ (subS_trans' hps hs6) hpB] at hv
    exact hvn hv
  rcases hex with hw | ⟨hk1, hrel⟩ | ⟨hl0, hl1, hcl⟩ | h4 | ⟨hk1, h5⟩
  ·
    obtain ⟨v, hvn, hv⟩ := g3w M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF S' hs' hw
    exact (hmax v hv hvn).elim
  ·
    refine ⟨Fr.pull S6 S', hpS, hpB, hk1, Or.inl ?_⟩
    have h2 := l2u M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF J0.card J0e hJi S' hs' hrel
    rwa [hJim] at h2
  ·
    obtain ⟨v, hvn, hv⟩ := l3u M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF hl1.symm hl0 S' hs' hcl
    exact (hmax v hv hvn).elim
  ·
    exact (l1a g4 M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr J0.card J0e hT hR6 hF hlc6 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', hB'', hR'', hC''⟩ := l1b com g4 pf M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr
      J0.card J0e δ hM hk1 hJi hT hR6 hF hlc6 hδ hdeg S' hs' hB' h5
    exact ⟨S'', subS_trans' hs'' hpS, hB'', hk1, Or.inr ⟨g', hR'', hC''⟩⟩

theorem L4_holds : ZilberPinkModular.MixedModularTorusCount.L4 := by
  intro M T hL S g hT hR hB
  classical
  have h0 : ∀ (S : Seq M.K 0) (g : Chc M), Run M S g → Big T S → StateK S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : Seq M.K 0) (g : Chc M), Run M S g → Big T S →
      StateK S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : Seq M.K 0) (δ : ℕ), IsSubsequenceOfSets S' S ∧ Big T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, HasRelationOfDegreeLe δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subS_refl S, hB, le_rfl, by simp⟩
        · intro J 𝒥' _ ih2 hc
          obtain ⟨S1, δ1, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨S2, hs2, hB2, -, hor⟩ := hL S1 g (k + 1) J hT (run_sub hR hs1) hB1
            (stateK_sub hK hs1) (hc J (Finset.mem_insert_self J 𝒥'))
          rcases hor with ⟨δ2, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨S2, max δ1 δ2, subS_trans' hs2 hs1, hB2, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact hasRelationOfDegreeLe_mono₂ hrel (le_max_right _ _)
            · exact hasRelationOfDegreeLe_mono₂ (hasRelationOfDegreeLe_of_subseq (hr1 J' hJ') hs2) (le_max_left _ _)
          · exact (h0 S2 g' hR' hB2 (ZilberPinkModular.MixedModularTorusCount.constState0 S2 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hJ => (Finset.mem_powersetCard.mp hJ).2)
      exact ih S' g (run_sub hR hs') hB'
        ⟨δ, hδ, fun J hJ => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩)⟩
  exact key (Fintype.card M.ι) S g hR hB (ZilberPinkModular.MixedModularTorusCount.stateK_top S g)

end

end ZilberPinkModular.MixedModularTorusCount.DescLower
