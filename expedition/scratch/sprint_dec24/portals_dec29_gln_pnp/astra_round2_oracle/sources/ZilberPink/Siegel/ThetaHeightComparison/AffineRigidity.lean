import ZilberPink.Siegel.ThetaHeightComparison.LocalLemmas

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Match
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure Fam (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  projectiveImmersion : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  pn : ∀ (w : E) (a b : ι), ∃ Q, IsForm 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def Dense {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, IsForm k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def cone (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem Fam.exists_ne {φ : E → ι → ℂ} (h : Fam φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.projectiveImmersion z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem Fam.diff {φ : E → ι → ℂ} (h : Fam φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem Fam.cone_strict {φ : E → ι → ℂ} (h : Fam φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (cone φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using hv
  obtain ⟨e1, e2⟩ := h.projectiveImmersion _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem par_of_minors {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem exists_local {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : Fam φ) (h' : Fam φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : Dense φ p K) (hd' : Dense φ' p' K)
    (hpar : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), cone φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, hD₁, hi₁⟩ := h.cone_strict (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := exists_left hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have hWn : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := exists_right (t.hasStrictFDerivAt.comp (1, 0) hD₁)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have hmin : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, hFv⟩ := hrel (W i)
    refine exists_min_relation (fun z => W i (φ z)) (fun l P hP h0 hv => ?_) k F hF0 hF hFv
    refine eq_zero_of_cover h0 (hr₁.mono fun u hu => ⟨W i (cone φ (r₁ u)), hu, ?_⟩)
    rw [cone, map_smul, eval_smul_of_hom hP, hv, mul_zero]
  choose l Q hl hQ hQv hQn using hmin
  have hform : IsForm (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    IsForm.prod Finset.univ fun i => isForm_comp (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := exists_prod_ne_zero Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (differentiable_eval (pderiv none (Q i))).comp ((W i).differentiable.comp h.diff)
      exact this) hQn
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ hform hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have hQv' : ∀ i (q : ℂ × E), eval (W i (cone φ' q)) (Q i) = 0 := by
    intro i q
    have hf := isForm_comp (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, es⟩ := hpar c
      have h1 := hQv i (p c)
      rw [es, map_smul, eval_smul_of_hom (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [cone, map_smul, eval_smul_of_hom (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, es⟩ := hpar a
  have hx : cone φ' (s, p' a) = φ (p a) := es.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((dEval (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (hasStrict_eval (Q i) _).comp _ (W i).hasStrictFDerivAt
  have hker : ∀ v, t v = 0 → (∀ i, dEval (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v hv hq
    ext i
    have := hq i
    rw [dEval_apply, Fintype.sum_option] at this
    simp only [hWs, hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hWn] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := injOn_of_strict hΨ ((injective_iff_map_eq_zero _).2 fun v hv =>
    hker v (congrArg Prod.fst hv) fun i => congrFun (congrArg Prod.snd hv) i)
  obtain ⟨D', hD', hi'⟩ := h'.cone_strict (s, p' a) hs
  have hinj' : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (hker _ hv fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((dEval (Q i) (W i (φ (p a)))).comp (W i))
        (cone φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ cone φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact hQv' i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := exists_right (t.hasStrictFDerivAt.comp (s, p' a) hD') hinj' hdim
  simp only [hx] at hr hr0 hrd
  have htφ : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.diff _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) htφ
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.diff _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), cone φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (cone φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, htφ.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (hQv' i _).trans (hQv i z).symm

theorem exists_affine {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : Fam φ) (h' : Fam φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (h16 : 16 ≤ K) (hd : Dense φ p K) (hd' : Dense φ' p' K)
    (hpar : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, hψ0, hψd, hψ⟩ := exists_local h h' hdim hrel hk hK hd hd' hpar
  obtain ⟨b₀, hb₀⟩ := h.exists_ne ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.exists_ne ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.exists_ne (p' a)
  choose Q hQ eQ using fun i => h.pn (p a) i b₀
  choose Q' hQ' eQ' using fun i => h'.pn (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 h16 _ (((hQ' i).mul (hQ j)).sub ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, eu⟩ := hpar c
    obtain ⟨r, -, er⟩ := hpar (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at er
    have hi := eQ i (p c)
    have hj := eQ j (p c)
    rw [eu, (hQ i).smul_arg, er] at hi
    rw [eu, (hQ j).smul_arg, er] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← eQ' i, ← eQ' j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.diff.continuous
  have hc' := h'.diff.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [hψ0] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := hψ0 ▸ hψd.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have dbl : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [dbl] using this.tendsto (p a)
  have t3 : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [dbl] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have t4 : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp t3
  have t5 : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div t4 ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.cone_strict (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := injOn_of_strict hD' hi'
  have hdbl : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, t4.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (t5.prodMk_nhds t3).eventually hU] with z e1 e2 m0 m1 m2 u1 u2
    refine congrArg Prod.snd (hinj u1 u2 (e2.trans (par_of_minors m2 fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← eQ' a₁, ← eQ' j] at g
    have hi := eQ a₁ z
    have hj := eQ j z
    rw [← e1, cone, (hQ _).smul_arg] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have hd0 : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have hlin := linear_of_doubling hd0.hasFDerivAt (by simp [hψ0]) ((tr.eventually hdbl).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have hmin : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.diff
    have d2 := h'.diff
    refine zero_of_eventually (a := 0) (by fun_prop) ?_
    filter_upwards [hlin, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, cone]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_ne z
  obtain ⟨j, hj⟩ := h'.exists_ne (R z + (p' a - R (p a)))
  have hpm : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine par_of_minors hi fun c => ?_
    have := hmin i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, hpm⟩
  rw [hpm, h0, zero_smul, Pi.zero_apply]

end SiegelZilberPink.Match
