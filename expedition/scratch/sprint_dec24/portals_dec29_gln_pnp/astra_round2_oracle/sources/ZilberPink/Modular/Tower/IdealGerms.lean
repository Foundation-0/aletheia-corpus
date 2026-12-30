import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.F4Int

noncomputable section

open Filter Topology

abbrev SeriesSpace₂ (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma analyticAt_linearMap_finiteDimensional {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma analyticAt_linearEquiv_pi {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using analyticAt_linearMap_finiteDimensional B.toLinearMap x

lemma analyticAt_pi_proj {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma analyticAt_linearEquiv_coord {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : SeriesSpace₂ r p N) :
    AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (analyticAt_pi_proj i _).comp ((analyticAt_linearEquiv_pi A _).comp h1)

lemma zeroInitialCoords_zero {N : ℕ} (t : Fin N → ℂ) : zeroInitialCoords 0 t = t := by
  funext i
  simp [zeroInitialCoords]

abbrev RemainingCoordinates (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def ToRemainingCoordinates {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : SeriesSpace₂ r p N) :
    Option (RemainingCoordinates r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def OfRemainingCoordinates {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (RemainingCoordinates r p N k) → ℂ) :
    SeriesSpace₂ r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma toRemainingCoordinates_none {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : SeriesSpace₂ r p N) : ToRemainingCoordinates A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma ofRemainingCoordinates_toRemainingCoordinates {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : SeriesSpace₂ r p N) : OfRemainingCoordinates A k (ToRemainingCoordinates A k hk w) = (w.1, w.2.1, A.symm (zeroInitialCoords k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [ToRemainingCoordinates, zeroInitialCoords, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma ofRemainingCoordinates_line {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    OfRemainingCoordinates (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (ej N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (ej N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, ej]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, ej]

lemma toRemainingCoordinates_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    ToRemainingCoordinates A k hk (0 : SeriesSpace₂ r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [ToRemainingCoordinates]

lemma ofRemainingCoordinates_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    OfRemainingCoordinates (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma analyticAt_toRemainingCoordinates {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : SeriesSpace₂ r p N) : AnalyticAt ℂ (ToRemainingCoordinates A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => ToRemainingCoordinates A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => ToRemainingCoordinates A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => A w.2.2 ⟨k, hk⟩) x
    exact analyticAt_linearEquiv_coord A _ x
  · show AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => w.1 a) x
    exact (analyticAt_pi_proj a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => w.2.1 b) x
    exact (analyticAt_pi_proj b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => A w.2.2 i.1) x
    exact analyticAt_linearEquiv_coord A _ x

lemma analyticAt_ofRemainingCoordinates {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (RemainingCoordinates r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => OfRemainingCoordinates (r := r) (p := p) A k v) v0 := by
  simp only [OfRemainingCoordinates]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => analyticAt_pi_proj _ _
  · exact AnalyticAt.pi fun b => analyticAt_pi_proj _ _
  · refine (analyticAt_linearEquiv_pi A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact analyticAt_pi_proj _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact analyticAt_pi_proj _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma div_step (hW : WeierstrassDivision) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : SeriesSpace₂ r p N → ℂ) (hP : AnalyticAt ℂ P 0) (hPd : Dep A k P)
    (hline : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (ej N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : SeriesSpace₂ r p N → ℂ, AnalyticAt ℂ g 0 → Dep A k g →
      ∃ (h : SeriesSpace₂ r p N → ℂ) (R : Fin μ → SeriesSpace₂ r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ Dep A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have hord : analyticOrderAt
      (fun u : ℂ => (P ∘ OfRemainingCoordinates A k) (fun o : Option (RemainingCoordinates r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply hline
    filter_upwards [h] with u hu
    simpa [ofRemainingCoordinates_line] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp hord
  refine ⟨μ, fun g hg hgd => ?_⟩
  have hPa' : AnalyticAt ℂ (P ∘ OfRemainingCoordinates A k) 0 := hP.comp_of_eq (analyticAt_ofRemainingCoordinates A k 0) (ofRemainingCoordinates_zero A k)
  have hga' : AnalyticAt ℂ (g ∘ OfRemainingCoordinates A k) 0 := hg.comp_of_eq (analyticAt_ofRemainingCoordinates A k 0) (ofRemainingCoordinates_zero A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (RemainingCoordinates r p N k) (P ∘ OfRemainingCoordinates A k) μ hPa' hμ.symm (g ∘ OfRemainingCoordinates A k) hga'
  have hT1 : Tendsto (ToRemainingCoordinates A k hk) (𝓝 (0 : SeriesSpace₂ r p N)) (𝓝 0) := by
    have := (analyticAt_toRemainingCoordinates A k hk (0 : SeriesSpace₂ r p N)).continuousAt.tendsto
    rwa [toRemainingCoordinates_zero] at this
  have heq1 := heq.comp_tendsto hT1
  have hs : AnalyticAt ℂ (fun w : SeriesSpace₂ r p N => fun y => ToRemainingCoordinates A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (analyticAt_pi_proj (some y) _).comp (analyticAt_toRemainingCoordinates A k hk 0)
  refine ⟨h ∘ ToRemainingCoordinates A k hk, fun i w => R i (fun y => ToRemainingCoordinates A k hk w (some y)),
    hh.comp_of_eq (analyticAt_toRemainingCoordinates A k hk 0) (toRemainingCoordinates_zero A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [toRemainingCoordinates_zero])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => ToRemainingCoordinates A k hk w (some y)) =
      R i (fun y => ToRemainingCoordinates A k hk (w.1, w.2.1, A.symm (zeroInitialCoords (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (zeroInitialCoords (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [zeroInitialCoords]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, hPd] with w h1 h2 h3
    simp only [Function.comp_apply, ofRemainingCoordinates_toRemainingCoordinates, toRemainingCoordinates_none] at h1
    rw [h2, h1, ← h3]
    rfl

def InAnalyticIdealNearZero {r p N s : ℕ} (P : Fin s → SeriesSpace₂ r p N → ℂ) (g : SeriesSpace₂ r p N → ℂ) : Prop :=
  ∃ H : Fin s → SeriesSpace₂ r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma InAnalyticIdealNearZero.congr {r p N s : ℕ} {P : Fin s → SeriesSpace₂ r p N → ℂ} {g g' : SeriesSpace₂ r p N → ℂ}
    (h : InAnalyticIdealNearZero P g) (e : g =ᶠ[𝓝 0] g') : InAnalyticIdealNearZero P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma InAnalyticIdealNearZero.zero {r p N s : ℕ} {P : Fin s → SeriesSpace₂ r p N → ℂ} : InAnalyticIdealNearZero P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma InAnalyticIdealNearZero.add {r p N s : ℕ} {P : Fin s → SeriesSpace₂ r p N → ℂ} {g1 g2 : SeriesSpace₂ r p N → ℂ}
    (h1 : InAnalyticIdealNearZero P g1) (h2 : InAnalyticIdealNearZero P g2) : InAnalyticIdealNearZero P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, hH1, e1⟩ := h1
  obtain ⟨H2, hH2, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (hH1 j).fun_add (hH2 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma InAnalyticIdealNearZero.mul_left {r p N s : ℕ} {P : Fin s → SeriesSpace₂ r p N → ℂ} {a g : SeriesSpace₂ r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : InAnalyticIdealNearZero P g) : InAnalyticIdealNearZero P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma InAnalyticIdealNearZero.gen {r p N s : ℕ} (P : Fin s → SeriesSpace₂ r p N → ℂ) (j0 : Fin s) : InAnalyticIdealNearZero P (P j0) :=
  ⟨fun j _ => if j = j0 then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma InAnalyticIdealNearZero.sum {r p N s : ℕ} {P : Fin s → SeriesSpace₂ r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → SeriesSpace₂ r p N → ℂ) (h : ∀ i, InAnalyticIdealNearZero P (g i)) : InAnalyticIdealNearZero P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, InAnalyticIdealNearZero P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (InAnalyticIdealNearZero.zero : InAnalyticIdealNearZero P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma span_up (hW : WeierstrassDivision) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → SeriesSpace₂ r p N → ℂ) (hT : TowGerm A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → SeriesSpace₂ r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : SeriesSpace₂ r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → SeriesSpace₂ r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ Dep A k (φ γ)) ∧
        InAnalyticIdealNearZero P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [zeroInitialCoords_zero]
    · exact InAnalyticIdealNearZero.zero.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro hks
    have hks' : k < s := by omega
    have hkN : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, hsp⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := div_step hW A k hkN (P ⟨k, hks'⟩) (hT.2 ⟨k, hks'⟩).1
      (hT.2 ⟨k, hks'⟩).2.1 (hT.2 ⟨k, hks'⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, hkN⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((analyticAt_linearEquiv_coord A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := hsp Φ hΦ
    choose hq R hhq hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : InAnalyticIdealNearZero P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ))) := by
      refine InAnalyticIdealNearZero.sum _ fun γ => InAnalyticIdealNearZero.mul_left (hM γ) ?_
      refine (InAnalyticIdealNearZero.mul_left (hhq γ) (InAnalyticIdealNearZero.gen P ⟨k, hks'⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, hkN⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, hkN⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem F4span_of (hW : WeierstrassDivision) : F4span := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, hsp⟩ := span_up hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := hsp Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma analyticAt_mvPolynomial_int_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma analytic_auxiliary_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ab : Fin n × Fin n => F ab.1 ab.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun ab : Fin n × Fin n => F ab.1 ab.2 w) i).symm
  have hfun : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ab : Fin n × Fin n => F ab.1 ab.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [hfun]
  exact analyticAt_mvPolynomial_int_eval ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun ab w => F ab.1 ab.2 w) x
    (fun ab => hF ab.1 ab.2)

open Matrix in
theorem towerGermIntegrality_of_span (h4 : F4span) : TowerGermIntegrality := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, hsp⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := hsp (fun _ => 1) analyticAt_const
  choose φ H hφ hH hΦM using fun γ => hsp (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨analytic_auxiliary_germ φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have hall : ∀ᶠ w in 𝓝 (0 : SeriesSpace₂ r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (zeroInitialCoords s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact hall.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr hΦM] with w hw1 hwM hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, hwM γ]
      simp [hP]
    have hdet : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have hev : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact hdet
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at hev
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact hev

theorem towerGermIntegrality_of_weierstrassDivision (hW : WeierstrassDivision) : TowerGermIntegrality := towerGermIntegrality_of_span (F4span_of hW)

end

end ZilberPinkModular.F.F4Int
