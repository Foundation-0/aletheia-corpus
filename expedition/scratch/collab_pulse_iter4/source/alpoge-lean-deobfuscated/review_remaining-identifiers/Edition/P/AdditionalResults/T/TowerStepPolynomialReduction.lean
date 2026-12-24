/- Reading edition
Develops directional derivatives, exponential monomials, parameter extensions and
asymptotic orderings of weights, then combines them with line expansions to extend a tower
by one step and derive the reduction statement.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

section Deriv

variable {r p N : ℕ}

def dirDeriv (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem analyticAt_dirDeriv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (dirDeriv v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem analyticAt_iterate_dirDeriv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((dirDeriv v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_dirDeriv ih v

def truncateLinear (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := bounded_specialization_none j
  map_add' := by
    intro a b; funext i; simp only [bounded_specialization_none, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [bounded_specialization_none, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def truncateMap (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ truncateLinear j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem truncateMap_apply (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    truncateMap A j w = (w.1, w.2.1, A.symm (bounded_specialization_none j (A w.2.2))) := rfl

theorem dependsOn_dirDeriv {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : CoordinateConstraint A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (hWitness : truncateMap A j v = v) : CoordinateConstraint A j (dirDeriv v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ truncateMap A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (truncateMap (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (truncateMap (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (truncateMap A j y) := hc.eventually hh.eventually_analyticAt
  unfold CoordinateConstraint
  filter_upwards [e', ha] with y hy hay
  simp only [dirDeriv]
  rw [hy, fderiv_comp y hay.differentiableAt (truncateMap A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, hWitness]
  rfl

theorem dependsOn_iterate_dirDeriv {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : CoordinateConstraint A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (hWitness : truncateMap A j v = v) (i : ℕ) :
    CoordinateConstraint A j ((dirDeriv v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact dependsOn_dirDeriv (analyticAt_iterate_dirDeriv hh v i) ih v hWitness

theorem deriv_comp_smul_eventually {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = dirDeriv v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def iteratedRadialDeriv (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (dirDeriv v)^[i] h (u • v)

theorem deriv_lineRestrict_succ {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (iteratedRadialDeriv v h i) =ᶠ[𝓝 0] iteratedRadialDeriv v h (i + 1) := by
  filter_upwards [deriv_comp_smul_eventually (analyticAt_iterate_dirDeriv hh v i) v] with u hu
  show deriv (fun u => (dirDeriv v)^[i] h (u • v)) u = (dirDeriv v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem lineRestrict_eq_iteratedDeriv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    iteratedRadialDeriv v h i =ᶠ[𝓝 0] iteratedDeriv i (iteratedRadialDeriv v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (deriv_lineRestrict_succ hh v i).symm.trans ih.deriv

theorem lineRestrict_add_eventually_zero {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : iteratedRadialDeriv v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    iteratedRadialDeriv v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (deriv_lineRestrict_succ hh v (i + k)).symm.trans this

theorem exists_lineRestrict_ne_zero {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (hNonzero : ¬ iteratedRadialDeriv v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, iteratedRadialDeriv v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply hNonzero
  have hg : AnalyticAt ℂ (iteratedRadialDeriv v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, hAnalyticOnBall⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (iteratedRadialDeriv v h 0) 0 = 0 := fun n =>
    ((lineRestrict_eq_iteratedDeriv hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz hAnalyticOnBall.differentiableOn]
  simp [hd]

end Deriv

section AuxiliaryResults4

variable {N : ℕ}

theorem basisVec_apply (j : ℕ) (i : Fin N) : basisVec2 N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem exists_linear_equiv_symm_basis_eq (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (basisVec2 N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (basisVec2 N j) = A.symm (basisVec2 N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (bounded_specialization_none j (A' t)) = A.symm (bounded_specialization_none j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - basisVec2 N s with hWitness
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [hWitness, basisVec_apply, hc0]
  have hVZeroBeforeS : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [hWitness, basisVec_apply, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hMiApply : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, hMiApply, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, hMiApply, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let shearEquiv : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have hShearApply : ∀ u, shearEquiv u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, shearEquiv (bounded_specialization_none j u) = bounded_specialization_none j (shearEquiv u) := by
    intro j hj u; funext i
    simp only [hShearApply, bounded_specialization_none, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [hVZeroBeforeS i (by omega)]; ring
    · rfl
  refine ⟨A.trans shearEquiv.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hShearApply]
    have : basisVec2 N s ⟨s, hs⟩ = 1 := by simp [basisVec_apply]
    rw [this, one_smul, hWitness, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hShearApply]
    have : basisVec2 N j ⟨s, hs⟩ = 0 := by simp [basisVec_apply]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end AuxiliaryResults4

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem finish (hEventual5 : eventuallyNearOrigin) (hFiniteCover : pigeonholeLargeSubfamily) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop)
    {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : EventuallyPowerLowerBound T S) (hBase2 : Base T S) (hProj11 : IsAdmissibleEquationSystem T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : CoordinateConstraint A s Φ) (hz : On2 S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (hNonzero : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ HasAdmissibleEquations T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with hvDef3
  have hSmul16 : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [hvDef3, Prod.smul_mk]
  have hgl : ∀ k : ℕ, iteratedRadialDeriv v0 Φ k = fun u => (dirDeriv v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [iteratedRadialDeriv, hSmul16]
  have hne' : ¬ iteratedRadialDeriv v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using hNonzero
  have hFixAw : bounded_specialization_none s (A w) = A w := by
    funext i; simp only [bounded_specialization_none]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have hFixVZero : truncateMap (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [truncateMap_apply]; simp [hvDef3, hFixAw]
  obtain ⟨d, hd⟩ := exists_lineRestrict_ne_zero hΦ v0 hne'
  have hZero36 : (dirDeriv v0)^[d] Φ 0 ≠ 0 := by simpa [iteratedRadialDeriv] using hd
  have hEventually29 : ∀ᶠ y in 𝓝 (0 : π.W N), (dirDeriv v0)^[d] Φ y ≠ 0 :=
    (analyticAt_iterate_dirDeriv hΦ v0 d).continuousAt.eventually_ne hZero36
  have hEventual4 := hEventual5 N ℓ T hT S π _ hBase2 hProj11.2.1 hEventually29
  let F : Fin d → SetSequence N ℓ := fun i m => (S m).filter (fun x =>
    (dirDeriv v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (dirDeriv v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, hEventual4] with m hm1 hNonzero36 x hx
    have h1 := hm1 x hx
    have h2 := (hNonzero36 x hx).self_of_nhds
    have hex : ∃ k, (dirDeriv v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have hFindNeZero : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have hFindLeD : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, hSubsetBound2, hCoverPiece⟩ := hFiniteCover (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', hAPrime4, hAPrimeAux2, hAPrimeSpec2⟩ := exists_linear_equiv_symm_basis_eq A s hs w hw0 hw1
  have hIterateOnSubset : On2 S' (fun m x => (dirDeriv v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (dirDeriv v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hCoverPiece m hx)).2
  have hDependsIff : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, CoordinateConstraint A' j f ↔ CoordinateConstraint A j f := by
    intro j hj f; unfold CoordinateConstraint; simp only [hAPrimeSpec2 j hj]
  refine ⟨S', hsub, hSubsetBound2, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (dirDeriv v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => eventuallyOn_of_subfamily (hProj11.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := hProj11.2.2 ⟨j, hj⟩
    refine ⟨h1, (hDependsIff j hj.le _).2 h2, ?_, ?_⟩
    · rw [hAPrimeAux2 j hj]; exact h3
    · rw [hAPrimeAux2 j hj]; exact eventuallyOn_of_subfamily h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨analyticAt_iterate_dirDeriv hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, hDependsIff s le_rfl]
      exact dependsOn_iterate_dirDeriv hΦ hD v0 hFixVZero i
    · rw [hjs, hAPrime4]
      intro h0
      have hEventuallyEqZero : iteratedRadialDeriv v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (lineRestrict_add_eventually_zero hΦ v0      i hEventuallyEqZero (d - i)).self_of_nhds
      have hAddSubEqD : (i : ℕ) + (d - i) = d := by omega
      rw [hAddSubEqD] at this
      exact hd this
    · rw [hjs, hAPrime4]
      refine hIterateOnSubset.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem expTwoPiI_add (a b : ℂ) : hIdem4 (a + b) = hIdem4 a * hIdem4 b := by
  unfold hIdem4; rw [← Complex.exp_add]; ring_nf

theorem expTwoPiI_ne_zero (a : ℂ) : hIdem4 a ≠ 0 := Complex.exp_ne_zero _

theorem expTwoPiI_sub (a b : ℂ) : hIdem4 (a - b) = hIdem4 a / hIdem4 b := by
  rw [eq_div_iff (expTwoPiI_ne_zero b), ← expTwoPiI_add, sub_add_cancel]

theorem norm_expTwoPiI2 (a : ℂ) : ‖hIdem4 a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold hIdem4; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem expTwoPiI_nat_mul (n : ℕ) (a : ℂ) : hIdem4 ((n : ℂ) * a) = hIdem4 a ^ n := by
  unfold hIdem4; rw [← Complex.exp_nat_mul]; ring_nf

theorem expTwoPiI_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) : hIdem4 (∑ i ∈ s, f i) = ∏ i ∈ s, hIdem4 (f i) := by
  unfold hIdem4; rw [Finset.mul_sum, Complex.exp_sum]

theorem mono_eq_prod_pow {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem mono_add {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_ne_zero {ι : Type} [Fintype ι] {v : ι → ℂ} (hWitness : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [mono_eq_prod_pow]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hWitness i)

theorem norm_mono {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [mono_eq_prod_pow, norm_prod]; simp [norm_pow]

theorem mono_mul {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [mono_eq_prod_pow, mono_eq_prod_pow, mono_eq_prod_pow, ← Finset.prod_mul_distrib]; simp [mul_pow]

def indexWeight {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem indexWeight_eq_sum3 {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : indexWeight α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem mono_smul {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ indexWeight α * mono v α := by
  rw [mono_eq_prod_pow, mono_eq_prod_pow, indexWeight_eq_sum3, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem mono_nu_eq {ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.nu2 m E) β = mono (π.c m) β * hIdem4 (∑ i, ((ackermannBound2 π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.nu2 m E = fun j => π.c m j * hIdem4 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, mono_mul]
  congr 1
  rw [mono_eq_prod_pow]
  simp only [← expTwoPiI_nat_mul, ← expTwoPiI_sum]
  congr 1
  unfold ackermannBound2
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendsto_atTop_or_neg_of_abs {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) PointCountHypotheses atTop) :
    Tendsto f PointCountHypotheses atTop ∨ Tendsto (fun m => -f m) PointCountHypotheses atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem eventually_nonempty_of_large {α : Type} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {S : FinsetSequence α}
    (hB : EventuallyPowerLowerBound T S) : ∀ᶠ m in PointCountHypotheses, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem false_of_nonzero_at_origin (hEventual5 : eventuallyNearOrigin) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ}
    {π : PointFamilyParameters ℓ} (hB : EventuallyPowerLowerBound T S) (hBase2 : Base T S) (hA : IsAdmissibleExtension T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : On2 S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have hEventually29 : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have hEventual4 := hEventual5 N ℓ T hT S π _ hBase2 hA hEventually29
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((hEventual4.and hz).and (eventually_nonempty_of_large hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem tendsto_append_zero {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f PointCountHypotheses (𝓝 0)) (hg : Tendsto g PointCountHypotheses (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) PointCountHypotheses (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def extendLam {ℓ : ℕ} (π : PointFamilyParameters ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ PointCountHypotheses (𝓝 0)) : PointFamilyParameters ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  neZero3 := π.neZero3
  tendsto2 := tendsto_append_zero _ _ π.tendsto2 hμ

theorem extendLam_nu {ℓ : ℕ} (π : PointFamilyParameters ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ PointCountHypotheses (𝓝 0)) :
    (extendLam π k μ hμ).nu2 = π.nu2 := rfl

theorem admissible_extendLam {N ℓ : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ PointCountHypotheses (𝓝 0)) (h : IsAdmissibleExtension T π S) : IsAdmissibleExtension T (extendLam π k μ hμ) S := h

def extendPhases {ℓ : ℕ} (π : PointFamilyParameters ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : PointFamilyParameters ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  neZero3 := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.neZero3 m i
    · simp only [Fin.append_right]; exact hc m i
  tendsto2 := π.tendsto2

theorem extendPhases_nu {ℓ : ℕ} (π : PointFamilyParameters ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (extendPhases π k c' κ' hc).nu2 m E =
      Fin.append (π.nu2 m E) (fun i => c' m i * hIdem4 (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [PointFamilyParameters.nu2, extendPhases, Fin.append_left]
  · simp [PointFamilyParameters.nu2, extendPhases, Fin.append_right]

theorem admissible_extendPhases {N ℓ : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : IsAdmissibleExtension T π S)
    (hn : ∀ C : ℝ, On2 S (fun m x => ∀ i,
      ‖c' m i * hIdem4 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    IsAdmissibleExtension T (extendPhases π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [extendPhases_nu]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def hTLeL (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def zeroPadPrefix2 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem dropShift_padShift (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : hTLeL s (zeroPadPrefix2 s c) = c := by
  funext k; simp [hTLeL, zeroPadPrefix2]

theorem padShift_dropShift (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : zeroPadPrefix2 s (hTLeL s u) = bounded_specialization_none s u := by
  funext i; simp only [zeroPadPrefix2, hTLeL, bounded_specialization_none]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem dropShift_truncate (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : hTLeL s (bounded_specialization_none s u) = hTLeL s u := by
  funext k; simp [hTLeL, bounded_specialization_none]

theorem dropShift_smul (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : hTLeL s (a • u) = a • hTLeL s u := rfl

theorem dropShift_zero (s : ℕ) {N : ℕ} : hTLeL s (0 : Fin N → ℂ) = 0 := rfl

def dropShiftLinear (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := hTLeL s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def zeroPadPrefixLinear (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := zeroPadPrefix2 s
  map_add' := by intro a b; funext i; simp only [zeroPadPrefix2, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [zeroPadPrefix2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem analyticAt_linearMap2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem analyticAt_mono_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [mono_eq_prod_pow]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem analyticAt_pi_of_coords {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def weightedSum3 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def dominatesAlong {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => weightedSum3 u m β' - weightedSum3 u m β) PointCountHypotheses atTop

theorem weightedSum_add {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    weightedSum3 u m (a + b) = weightedSum3 u m a + weightedSum3 u m b := by
  simp [weightedSum3, add_mul, Finset.sum_add_distrib]

theorem weightedSum_zero {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : weightedSum3 u m 0 = 0 := by simp [weightedSum3]

theorem dominatesAlong_strictTotalOrder {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) PointCountHypotheses atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (dominatesAlong u) where
  trichotomous a b hab hba := by
    by_contra hNonzero
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply hNonzero; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => weightedSum3 u m b - weightedSum3 u m a := by
      funext m; simp [γ, weightedSum3, sub_mul, Finset.sum_sub_distrib]
    rcases tendsto_atTop_or_neg_of_abs (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold dominatesAlong
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold dominatesAlong at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) PointCountHypotheses h
  trans a b c h1 h2 := by
    unfold dominatesAlong at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 hNonzero36
    linarith

theorem dominatesAlong_add_right {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : dominatesAlong u a b) : dominatesAlong u (a + c) (b + c) := by
  unfold dominatesAlong at *
  refine h.congr fun m => ?_
  rw [weightedSum_add, weightedSum_add]; ring

theorem dominatesAlong_zero_of_ne {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop)
    (hLogTendsto2 : ∀ᶠ m in PointCountHypotheses, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    dominatesAlong u 0 b := by
  unfold dominatesAlong
  obtain ⟨supportIndex, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' PointCountHypotheses ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [hLogTendsto2, hT.eventually_ge_atTop 1] with m hm hOneLeT19
  have hLogTNonneg : 0 ≤ Real.log (T m) := Real.log_nonneg hOneLeT19
  rw [weightedSum_zero, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (hLogTNonneg.trans (hm j))
  have h1 : (b supportIndex : ℝ) * u m supportIndex ≤ weightedSum3 u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ supportIndex)
  have h2 : (1 : ℝ) ≤ b supportIndex := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m supportIndex ≤ (b supportIndex : ℝ) * u m supportIndex := by nlinarith [hm supportIndex]
  linarith [hm supportIndex]

theorem nu_ne_zero {ℓ : ℕ} (ρ : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.nu2 m E j ≠ 0 :=
  mul_ne_zero (ρ.neZero3 m j) (expTwoPiI_ne_zero _)

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem norm_rescale_nu {ℓ : ℕ} (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.rescaleCoeffs b hb hTendstoZero4).nu2 m E j‖ = ‖π.nu2 m E j‖ / ‖b m j‖ := by
  simp only [PointFamilyParameters.nu2, PointFamilyParameters.rescaleCoeffs, norm_mul, norm_div]; ring

theorem rescale_lam_mul_nu {ℓ : ℕ} (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.rescaleCoeffs b hb hTendstoZero4).lam m (Fin.natAdd π.r j) * (π.rescaleCoeffs b hb hTendstoZero4).nu2 m E j = π.nu2 m E j := by
  simp only [PointFamilyParameters.nu2, PointFamilyParameters.rescaleCoeffs, Fin.append_right]
  field_simp [hb m j]

theorem rescale_lam_castAdd {ℓ : ℕ} (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.rescaleCoeffs b hb hTendstoZero4).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [PointFamilyParameters.rescaleCoeffs, Fin.append_left]

theorem exists_seq_log_independent (binaryField : BinaryField) (hLambdaSelection : rescaleCoeffsAdmissible) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : EventuallyPowerLowerBound T S) (hA : IsAdmissibleExtension T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : CoordinateConstraint A s Φ) :
    ∃ (ρ : PointFamilyParameters ℓ) (evalFun : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), AnalyticallyDetermines ρ π ∧ IsAdmissibleExtension T ρ S ∧
      AnalyticAt ℂ evalFun 0 ∧ CoordinateConstraint A s evalFun ∧ (∀ m y, evalFun (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in PointCountHypotheses, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nu2 m (x0 m).2 j‖|) PointCountHypotheses atTop := by
  classical
  have hNonzero := eventually_nonempty_of_large hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in PointCountHypotheses, x0 m ∈ S m := hNonzero.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.nu2 m (x0 m).2 j‖
  obtain ⟨sh, hShift, hShiftBound, hShiftSpec6⟩ := binaryField T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b PointCountHypotheses (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hShift j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have hEventuallyInvNormLe : ∀ᶠ m in PointCountHypotheses, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [hShiftBound, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨hTendstoZero4, hLambdaProperty, hLambdaConclusion⟩ := hLambdaSelection N ℓ T hT S π b hb hbt hEventuallyInvNormLe
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.rescaleCoeffs b hb hTendstoZero4).nu2 m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [norm_rescale_nu, hnb, Real.log_div (norm_ne_zero_iff.mpr (nu_ne_zero π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have hZeroCoords : ((fun i => (0 : (π.rescaleCoeffs b hb hTendstoZero4).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.rescaleCoeffs b hb hTendstoZero4).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.rescaleCoeffs b hb hTendstoZero4).W N).2.1 j, (0 : (π.rescaleCoeffs b hb hTendstoZero4).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.rescaleCoeffs b hb hTendstoZero4, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, hLambdaProperty, hLambdaConclusion hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.rescaleCoeffs b hb hTendstoZero4).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (analyticAt_pi_of_coords fun i => ?_) (AnalyticAt.prod (analyticAt_pi_of_coords fun j => ?_) ?_)
      · exact analyticAt_linearMap2 (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (analyticAt_linearMap2 (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (analyticAt_linearMap2 (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact analyticAt_linearMap2 (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact hZeroCoords
  ·
    have hc : Tendsto (fun w : (π.rescaleCoeffs b hb hTendstoZero4).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.rescaleCoeffs b hb hTendstoZero4).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [hZeroCoords] at this
    have := hc.eventually hD
    unfold CoordinateConstraint
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [PointFamilyParameters.arg]
    congr 1
    refine Prod.ext (funext fun i => rescale_lam_castAdd π b hb hTendstoZero4 m i) (Prod.ext (funext fun j => ?_) rfl)
    exact rescale_lam_mul_nu π b hb hTendstoZero4 m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.rescaleCoeffs b hb hTendstoZero4).nu2 m (x0 m).2 j‖|) PointCountHypotheses atTop
    simp only [hu]
    exact hShiftSpec6 γ hγ

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem exists_local_monomial_unit_expansion (hEventual5 : eventuallyNearOrigin) (hInductionStep2 : monomialRelationReduction) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop)
    {S : SetSequence N ℓ} {ρ : PointFamilyParameters ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {evalFun : ρ.W N → ℂ}
    (hBase2 : Base T S) (hA : IsAdmissibleExtension T ρ S) (hΦ : AnalyticAt ℂ evalFun 0) (hD : CoordinateConstraint A s evalFun)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in PointCountHypotheses, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nu2 m (x0 m).2 j‖|) PointCountHypotheses atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp PointCountHypotheses (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (ackermannBound2 ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        On2 S (fun m x => ∀ᶠ y in 𝓝 x, evalFun (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (hTLeL s (A y.1)) q.1 * mono (ρ.nu2 m y.2) q.2 *
            U q (ρ.lam m, lp m, hTLeL s (A y.1), ρ.nu2 m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.nu2 m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (dominatesAlong u) := dominatesAlong_strictTotalOrder (u := u) hγ
  have hEventuallyLogTLe : ∀ᶠ m in PointCountHypotheses, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.nu2 m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.nu2 m (x0 m).2 j‖ := norm_pos_iff.mpr (nu_ne_zero ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have hZeroLtNonzero : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → dominatesAlong u 0 β := fun β hβ => dominatesAlong_zero_of_ne hT hEventuallyLogTLe hβ
  have hRelAddRight : ∀ a b c : Fin ρ.p →₀ ℕ, dominatesAlong u a b → dominatesAlong u (a + c) (b + c) :=
    fun a b c h => dominatesAlong_add_right c h
  obtain ⟨r', β, β', hBetaSpec, hrep⟩ :=
    hInductionStep2 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (dominatesAlong u) hlt hRelAddRight hZeroLtNonzero ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.nu2 m (x0 m).2) (β i) / mono (ρ.nu2 m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.nu2 m (x0 m).2) γ‖ = Real.exp (-weightedSum3 u m γ) := by
    intro m γ
    rw [norm_mono, weightedSum3, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.nu2 m (x0 m).2 j‖ := norm_pos_iff.mpr (nu_ne_zero ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.nu2 m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have hTendsto21 : Tendsto lp PointCountHypotheses (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(weightedSum3 u m (β i) - weightedSum3 u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hBetaSpec i).1
  have hrel : ∀ m E i, mono (ρ.nu2 m E) (β i) = lp m i * mono (ρ.nu2 m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [mono_nu_eq]
    rw [(hBetaSpec i).2]
    have h1 := mono_ne_zero (ρ.neZero3 m) (β' i)
    have h2 := expTwoPiI_ne_zero (∑ l, ((ackermannBound2 ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => evalFun (z.1, z.2.2, A.symm (zeroPadPrefix2 s z.2.1))
  have hp0 : zeroPadPrefix2 s (0 : Fin (N - s) → ℂ) = 0 := (zeroPadPrefixLinear s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (analyticAt_linearMap2 (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ zeroPadPrefixLinear s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (zeroPadPrefix2 s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, hEventually29⟩ := hrep Ψ hΨ
  let extendedPi := extendLam ρ r' lp hTendsto21
  have hA2 : IsAdmissibleExtension T extendedPi S := hA
  let paramSpace := extendedPi.W N
  let termValue : paramSpace → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      hTLeL s (A w.2.2), w.2.1)
  have hTermValueTendsto : Tendsto termValue (𝓝 0) (𝓝 0) := by
    have hcont : Continuous termValue := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : termValue 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show hTLeL s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have hBasicRho := hEventual5 N ℓ T hT S ρ _ hBase2 hA hD
  have hBasicExtended := hEventual5 N ℓ T hT S extendedPi _ hBase2 hA2 (hTermValueTendsto.eventually hEventually29)
  refine ⟨r', lp, hTendsto21, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [hBasicRho, hBasicExtended] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : termValue (extendedPi.arg m y) = (ρ.lam m, lp m, hTLeL s (A y.1), ρ.nu2 m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have hYRel := hy2 (hrel m y.2)
  rw [hy1]
  change evalFun (ρ.lam m, ρ.nu2 m y.2, A.symm (bounded_specialization_none s (A y.1))) = _
  rw [← padShift_dropShift]
  exact hYRel

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem exists_limit_of_bounded (f : ℕ → ℂ) (h : ∀ᶠ m in PointCountHypotheses, ‖f m‖ ≤ 1) : ∃ c, Tendsto f PointCountHypotheses (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem eventually_exp_neg_logsq_le {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) (C : ℝ) :
    ∀ᶠ m in PointCountHypotheses, Real.exp (-BoxInputIndex T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, BoxInputIndex]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem sum_equivFin_eq_finsetSum {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem sum_sub_rat_mul {ℓ : ℕ} (vecA vecB : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((vecA - vecB) l : ℚ) : ℂ) * E l = ∑ l, ((vecA l : ℚ) : ℂ) * E l - ∑ l, ((vecB l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem ratio_mono_nu_eq {ℓ : ℕ} (ρ : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β exponentB : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) exponentB) *
        hIdem4 (∑ l, (((ackermannBound2 ρ.κ β - ackermannBound2 ρ.κ exponentB) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.nu2 m E) β / (a0 * mono (ρ.nu2 m E) exponentB) := by
  rw [sum_sub_rat_mul, expTwoPiI_sub, mono_nu_eq, mono_nu_eq]
  have h1 := mono_ne_zero (ρ.neZero3 m) exponentB
  have h2 := expTwoPiI_ne_zero (∑ i, ((ackermannBound2 ρ.κ exponentB i : ℚ) : ℂ) * E i)
  field_simp

theorem comparable_of_distinct_weights {N ℓ : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} (ρ : PointFamilyParameters ℓ) (α α0 : ℕ → ℂ)
    (β exponentB : Fin ρ.p →₀ ℕ) (hk : ackermannBound2 ρ.κ β ≠ ackermannBound2 ρ.κ exponentB) (hα : ∀ᶠ m in PointCountHypotheses, α m ≠ 0)
    (hα0 : ∀ᶠ m in PointCountHypotheses, α0 m ≠ 0)
    (h1 : On2 S (fun m x => ‖α m‖ * ‖mono (ρ.nu2 m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.nu2 m x.2) exponentB‖))
    (h2 : On2 S (fun m x => Real.exp (-BoxInputIndex T m) * (‖α0 m‖ * ‖mono (ρ.nu2 m x.2) exponentB‖) ≤
      ‖α m‖ * ‖mono (ρ.nu2 m x.2) β‖)) : hasConcentratedCharacter T S := by
  refine ⟨ackermannBound2 ρ.κ β - ackermannBound2 ρ.κ exponentB, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 hNonzero36
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) exponentB‖ with hK0
  have hKOnePos : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (mono_ne_zero (ρ.neZero3 m) β))
  have hKZeroPos : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_ne_zero (ρ.neZero3 m) exponentB))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.nu2 m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((ackermannBound2 ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [mono_nu_eq, norm_mul, norm_expTwoPiI2, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.nu2 m x.2) exponentB‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((ackermannBound2 ρ.κ exponentB i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [mono_nu_eq, norm_mul, norm_expTwoPiI2, hK0]; ring
  have hmOneAt := hm1 x hx
  have hInverseAt := hNonzero36 x hx
  rw [e1, e0] at hmOneAt hInverseAt
  set D1 := (∑ i, ((ackermannBound2 ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set sumIm := (∑ i, ((ackermannBound2 ρ.κ exponentB i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((ackermannBound2 ρ.κ β - ackermannBound2 ρ.κ exponentB) i : ℚ) : ℂ) * x.2 i).im = D1 - sumIm := by
    rw [sum_sub_rat_mul, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos hKOnePos (Real.exp_pos _)) hmOneAt
  have hLogLe := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos hKZeroPos (Real.exp_pos _))) hInverseAt
  rw [Real.log_mul hKOnePos.ne' (Real.exp_pos _).ne', Real.log_mul hKZeroPos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hKZeroPos (Real.exp_pos _)).ne',
    Real.log_mul hKZeroPos.ne' (Real.exp_pos _).ne', Real.log_mul hKOnePos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at hLogLe
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hTwoPiPos : 0 < 2 * Real.pi := by linarith
  have hBoxIndexNonneg : 0 ≤ BoxInputIndex T m := by unfold BoxInputIndex; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ hTwoPiPos.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - sumIm - c := by nlinarith
  have h4 : (D1 - sumIm - c) * (2 * Real.pi) ≤ BoxInputIndex T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem tower_step_of_line_expansion (hEventual5 : eventuallyNearOrigin) (hFiniteCover : pigeonholeLargeSubfamily) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop)
    {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : EventuallyPowerLowerBound T S) (hBase2 : Base T S) (hProj11 : IsAdmissibleEquationSystem T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : CoordinateConstraint A s Φ) (hz : On2 S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (hFirstFamily : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ hFirstFamily, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (hFirstFamily : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ hFirstFamily, st q ≠ 0)
    (hSmul16 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (zeroPadPrefix2 s c)) = ∑ q ∈ hFirstFamily, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ HasAdmissibleEquations T S' (s + 1) := by
  classical
  let activeIndices2 := hFirstFamily.filter (fun q => st q ≠ 0)
  have hAst : activeIndices2.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := activeIndices2.inf' hAst (fun q => indexWeight q.1)
  have hDegreeLower : ∀ q ∈ hFirstFamily, st q ≠ 0 → d ≤ indexWeight q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, hqsActive, hInfEqWeight⟩ := Finset.exists_mem_eq_inf' hAst (fun q => indexWeight q.1)
  have hqsMem : qs ∈ hFirstFamily := (Finset.mem_filter.mp hqsActive).1
  have hStQsNeZero : st qs ≠ 0 := (Finset.mem_filter.mp hqsActive).2
  let degreeSlice := hFirstFamily.filter (fun q => indexWeight q.1 = d)
  have hqsMinimal : qs ∈ degreeSlice := Finset.mem_filter.mpr ⟨hqsMem, hInfEqWeight.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ degreeSlice, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs hqsMinimal] at h1
    · rw [if_pos rfl] at h1; exact hStQsNeZero h1
    · intro q hq hNonzero
      rw [if_neg]
      intro he
      exact hNonzero (hinj (Finset.mem_filter.mp hq).1 hqsMem he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ degreeSlice, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ hFirstFamily, st q * u ^ (indexWeight q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (zeroPadPrefix2 s c)) = u ^ d * h c u := by
    intro c u
    rw [hSmul16, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mono_smul]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := hDegreeLower q hq hs0
      have : u ^ indexWeight q.1 = u ^ d * u ^ (indexWeight q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have hAtZeroEval : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases hZero35 : indexWeight q.1 = d
    · rw [if_pos hZero35, hZero35, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg hZero35]
      by_cases hlt : indexWeight q.1 < d
      · have : st q = 0 := by
          by_contra hNonzero; exact absurd (hDegreeLower q hq hNonzero) (by omega)
        simp [this]
      · have : indexWeight q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ hFirstFamily, ContinuousAt (fun u : ℂ => st q * u ^ (indexWeight q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have hCont16 : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 hCont16 (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum hFirstFamily this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (zeroPadPrefix2 s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc hEventually29
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [hAtZeroEval]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (zeroPadPrefix2 s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((hEventually29.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have hExistsEvalNeZero : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with hZero36 | hdPos
  · exfalso
    obtain ⟨c, hc⟩ := hExistsEvalNeZero H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (zeroPadPrefix2 s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, hAtZeroEval, hZero36, pow_zero, one_mul]; exact hc
    exact false_of_nonzero_at_origin hEventual5 hT hB hBase2 hProj11.2.1 hΦ.continuousAt h0 hz
  · have hZero35 : qs.1 ≠ 0 := by
      intro he
      have : indexWeight qs.1 = 0 := by rw [he]; simp [indexWeight]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp hZero35
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have hXMulHNeZero : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := hExistsEvalNeZero _ hXMulHNeZero
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have hEvalHNeZero : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (zeroPadPrefix2 s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [zeroPadPrefix2, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (zeroPadPrefix2 s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [zeroPadPrefix2]
      rw [dif_neg (by omega)]
    exact finish hEventual5 hFiniteCover hT hB hBase2 hProj11 hΦ hD hz hs _ hw0 hw1 (hnz c hEvalHNeZero)

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F.hasPolynomialReduction

noncomputable section

open Filter Topology ModularFiniteness.F

theorem exists_refinement_with_extra_equation (hEventual5 : eventuallyNearOrigin) (hFiniteCover : pigeonholeLargeSubfamily) (hTowerExtension : towerTransfer) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : EventuallyPowerLowerBound T S) (hBase2 : Base T S)
    (hProj11 : IsAdmissibleEquationSystem T S s π A P) (hz : On2 S (fun m x => Φ (π.arg m x) = 0))
    {ρ : PointFamilyParameters ℓ} (hCoeffMem2 : AnalyticallyDetermines ρ π) (hA : IsAdmissibleExtension T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (hTendsto21 : Tendsto lp PointCountHypotheses (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : On2 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (hTLeL s (A y.1)) q.1 * mono (ρ.nu2 m y.2) q.2 *
        U q (ρ.lam m, lp m, hTLeL s (A y.1), ρ.nu2 m y.2)))
    (HasBoundedProjectiveCoords : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (hSubsetAf : HasBoundedProjectiveCoords ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (hMem108 : q0 ∈ HasBoundedProjectiveCoords)
    (hNeZero59 : ∀ᶠ m in PointCountHypotheses, ∀ q ∈ HasBoundedProjectiveCoords, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in PointCountHypotheses, ∀ q ∈ Af, q ∉ HasBoundedProjectiveCoords → a q (ρ.lam m, lp m) = 0)
    (hmax : On2 S (fun m x => ∀ q ∈ HasBoundedProjectiveCoords, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nu2 m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nu2 m x.2) q0.2‖))
    (hDominant3 : On2 S (fun m x => ∀ q ∈ HasBoundedProjectiveCoords, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nu2 m x.2) q.2‖ <
        Real.exp (-BoxInputIndex T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nu2 m x.2) q0.2‖))) :
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ HasAdmissibleEquations T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let sameExponent := HasBoundedProjectiveCoords.filter (fun q => q.2 = q0.2)
  let otherExponents := HasBoundedProjectiveCoords.filter (fun q => q.2 ≠ q0.2)
  have hNonzero := eventually_nonempty_of_large hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ sameExponent then α q m / α q0 m else 0
  have hEventuallyMuNormLeOne : ∀ q, ∀ᶠ m in PointCountHypotheses, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ sameExponent
    · filter_upwards [hmax, hNonzero, hNeZero59] with m hm hNonzero36 hNe37
      obtain ⟨x, hx⟩ := hNonzero36
      have hMem107 := (Finset.mem_filter.mp hq).1
      have hNe38 := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q hMem107
      rw [hNe38] at h1
      have hM : 0 < ‖mono (ρ.nu2 m x.2) q0.2‖ := norm_pos_iff.mpr (mono_ne_zero (nu_ne_zero ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (exists_limit_of_bounded (μ q) (hEventuallyMuNormLeOne q)).choose
  have hst : ∀ q, Tendsto (μ q) PointCountHypotheses (𝓝 (st q)) := fun q => (exists_limit_of_bounded (μ q) (hEventuallyMuNormLeOne q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have hQqMem : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let muDiff : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto muDiff PointCountHypotheses (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let coeffValue : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ otherExponents then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-BoxInputIndex T m) : ℝ) : ℂ)
  let coeffVector : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ otherExponents then ackermannBound2 ρ.κ q.2 - ackermannBound2 ρ.κ q0.2 else 0
  have hCf : ∀ m q, coeffValue m q ≠ 0 := by
    intro m q
    simp only [coeffValue]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (mono_ne_zero (ρ.neZero3 m) _) (mono_ne_zero (ρ.neZero3 m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let rhoExtended := extendLam ρ r' lp hTendsto21
  let rhoWithDiff := extendLam rhoExtended K muDiff hll
  let extendedParams := extendPhases rhoWithDiff K (fun m i => coeffValue m (qq i)) (fun i => coeffVector (qq i)) (fun m i => hCf m (qq i))
  have hCont16 : ∀ C : ℝ, On2 S (fun m x => ∀ i : Fin K,
      ‖coeffValue m (qq i) * hIdem4 (∑ l, ((coeffVector (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [hDominant3, hNeZero59, eventually_exp_neg_logsq_le hT C] with m hm hNonzero36 hNe37 x hx i
    by_cases hi : qq i ∈ otherExponents
    · have hMem107 := (Finset.mem_filter.mp hi).1
      have hNe38 := (Finset.mem_filter.mp hi).2
      have ha := hNonzero36 _ hMem107
      have ha0 := hNonzero36 _ hMem108
      have e : coeffValue m (qq i) * hIdem4 (∑ l, ((coeffVector (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.nu2 m x.2) (qq i).2 / (α q0 m * mono (ρ.nu2 m x.2) q0.2) := by
        simp only [coeffValue, coeffVector, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact ratio_mono_nu_eq ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.nu2 m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_ne_zero (nu_ne_zero ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ hMem107 hNe38).le.trans (mul_le_mul_of_nonneg_right hNe37 hden.le)
    · simp only [coeffValue, coeffVector, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖hIdem4 0‖ = 1 := by simp [hIdem4]
      rw [this, mul_one]; exact hNe37
  have hAF : IsAdmissibleExtension T extendedParams S := admissible_extendPhases K _ _ _ (admissible_extendLam K muDiff hll (admissible_extendLam r' lp hTendsto21 hA)) hCont16
  have hArgLam : ∀ m (y : X N ℓ) (k : Fin ρ.r), (extendedParams.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (muDiff m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have hArgLp : ∀ m (y : X N ℓ) (k : Fin r'), (extendedParams.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (muDiff m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have hArgMuDiff : ∀ m (y : X N ℓ) (i : Fin K), (extendedParams.arg m y).1 (Fin.natAdd (ρ.r + r') i) = muDiff m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (muDiff m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (extendedParams.arg m y).2.1 (Fin.castAdd K j) = ρ.nu2 m y.2 j := by
    intro m y j
    show (extendPhases rhoWithDiff K _ _ _).nu2 m y.2 (Fin.castAdd K j) = _
    rw [extendPhases_nu]; exact Fin.append_left (rhoWithDiff.nu2 m y.2) _ j
  have hArgExtraCoord : ∀ m (y : X N ℓ) (i : Fin K), (extendedParams.arg m y).2.1 (Fin.natAdd ρ.p i) =
      coeffValue m (qq i) * hIdem4 (∑ l, ((coeffVector (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (extendPhases rhoWithDiff K _ _ _).nu2 m y.2 (Fin.natAdd ρ.p i) = _
    rw [extendPhases_nu]; exact Fin.append_right (rhoWithDiff.nu2 m y.2) _ i
  have hProjection5 : AnalyticallyDetermines extendedParams ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (analyticAt_pi_of_coords fun k => ?_) (analyticAt_pi_of_coords fun j => ?_)
      · exact analyticAt_linearMap2 (E := (Fin extendedParams.r → ℂ) × (Fin extendedParams.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact analyticAt_linearMap2 (E := (Fin extendedParams.r → ℂ) × (Fin extendedParams.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (hArgLam m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', hPPrime, -⟩ := hTowerExtension N ℓ T hT S s extendedParams π A P hProj11 (dominates_trans ℓ extendedParams ρ π hProjection5 hCoeffMem2) hAF
  let coeffAt : Fin K → extendedParams.W N → ℂ := fun i w =>
    if qq i ∈ sameExponent then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ otherExponents then w.2.1 (Fin.natAdd ρ.p i) else 0
  let CayleyParametrization : extendedParams.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), hTLeL s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : extendedParams.W N → ℂ := fun w =>
    ∑ i : Fin K, coeffAt i w * mono (hTLeL s (A w.2.2)) (qq i).1 * U (qq i) (CayleyParametrization w)
  have hSumReindex : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => sum_equivFin_eq_finsetSum Af f
  have hParamMapAnalytic : AnalyticAt ℂ CayleyParametrization 0 := by
    refine AnalyticAt.prod (analyticAt_pi_of_coords fun k => ?_) (AnalyticAt.prod (analyticAt_pi_of_coords fun k => ?_)
      (AnalyticAt.prod ?_ (analyticAt_pi_of_coords fun j => ?_)))
    · exact analyticAt_linearMap2 (E := extendedParams.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analyticAt_linearMap2 (E := extendedParams.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analyticAt_linearMap2 (E := extendedParams.W N)
        (dropShiftLinear s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact analyticAt_linearMap2 (E := extendedParams.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have hMapZero3 : CayleyParametrization 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show hTLeL s (A 0) = 0
    rw [map_zero]; rfl
  have hUCompAnalytic : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (CayleyParametrization w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (hQqMem i)).1 hParamMapAnalytic hMapZero3
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : extendedParams.W N => mono (hTLeL s (A w.2.2)) α') 0 := fun α' =>
    analyticAt_mono_comp (fun k => analyticAt_linearMap2 (E := extendedParams.W N) (LinearMap.proj k ∘ₗ dropShiftLinear s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have hCoeffAtAnalytic : ∀ i, AnalyticAt ℂ (coeffAt i) 0 := by
    intro i
    by_cases h1 : qq i ∈ sameExponent
    · have : coeffAt i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [coeffAt, if_pos h1]
      rw [this]
      exact analyticAt_const.add (analyticAt_linearMap2 (E := extendedParams.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ otherExponents
      · have : coeffAt i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [coeffAt, if_neg h1, if_pos h2]
        rw [this]
        exact analyticAt_linearMap2 (E := extendedParams.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : coeffAt i = fun _ => 0 := by
          funext w; simp only [coeffAt, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have hPhiPrimeAnalytic : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((hCoeffAtAnalytic i).mul (hmono _)).mul (hUCompAnalytic i)
  have hPhiPrimeDepends : CoordinateConstraint A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (bounded_specialization_none s (A w.2.2)))
    simp only [Φ', CayleyParametrization, coeffAt, LinearEquiv.apply_symm_apply, dropShift_truncate]
  have hLocalFactorization : On2 S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.nu2 m y.2) q0.2 * Φ' (extendedParams.arg m y)) := by
    filter_upwards [hID, hNeZero59, hAn] with m hm hm1 hNonzero36 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have hMapArg : CayleyParametrization (extendedParams.arg m y) = (ρ.lam m, lp m, hTLeL s (A y.1), ρ.nu2 m y.2) :=
      Prod.ext (funext fun k => hArgLam m y k) (Prod.ext (funext fun k => hArgLp m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have hCoeffAtArg : ∀ i, coeffAt i (extendedParams.arg m y) = (if qq i ∈ sameExponent then μ (qq i) m else
        if qq i ∈ otherExponents then coeffValue m (qq i) * hIdem4 (∑ l, ((coeffVector (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [coeffAt, hArgMuDiff, hArgExtraCoord, muDiff]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, coeffAt i (extendedParams.arg m y) * mono (hTLeL s (A y.1)) (qq i).1 *
      U (qq i) (CayleyParametrization (extendedParams.arg m y))
    simp only [hCoeffAtArg, hMapArg]
    rw [← hSumReindex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 hMem108
    have hMonoNeZero : mono (ρ.nu2 m y.2) q0.2 ≠ 0 := mono_ne_zero (nu_ne_zero ρ m _) _
    by_cases h1 : qq i ∈ sameExponent
    · have hNe38 := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [hNe38]
      field_simp
    · by_cases h2 : qq i ∈ otherExponents
      · have hMem107 := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ hMem107
        simp only [if_neg h1, if_pos h2]
        have e : coeffValue m (qq i) * hIdem4 (∑ l, ((coeffVector (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.nu2 m y.2) (qq i).2 / (α q0 m * mono (ρ.nu2 m y.2) q0.2) := by
          simp only [coeffValue, coeffVector, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact ratio_mono_nu_eq ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ HasBoundedProjectiveCoords := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := hNonzero36 _ (hQqMem i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : On2 S (fun m x => Φ' (extendedParams.arg m x) = 0) := by
    filter_upwards [hLocalFactorization, hz, hNeZero59] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have hAlphaMulMonoNeZero : α q0 m * mono (ρ.nu2 m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 hMem108) (mono_ne_zero (nu_ne_zero ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left hAlphaMulMonoNeZero
  have hFilterSame : Af.filter (fun q => q ∈ sameExponent) = sameExponent := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans hSubsetAf)]
  have hSmul16 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (zeroPadPrefix2 s c)) =
      ∑ q ∈ sameExponent, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have hScaledCoords : hTLeL s (A (u • A.symm (zeroPadPrefix2 s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, dropShift_smul, dropShift_padShift]
    have hParamMapScaled : CayleyParametrization (0, 0, u • A.symm (zeroPadPrefix2 s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin extendedParams.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin extendedParams.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        hTLeL s (A (u • A.symm (zeroPadPrefix2 s c))), fun j => (0 : Fin extendedParams.p → ℂ) (Fin.castAdd K j))) = _
      rw [hScaledCoords]; rfl
    have hScaledFirstZero : ∀ j, ((0, 0, u • A.symm (zeroPadPrefix2 s c)) : extendedParams.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (zeroPadPrefix2 s c)) : extendedParams.W N).2.1 j = 0 := fun j => rfl
    rw [← hFilterSame, Finset.sum_filter, ← hSumReindex]
    show ∑ i : Fin K, coeffAt i (0, 0, u • A.symm (zeroPadPrefix2 s c)) *
      mono (hTLeL s (A (u • A.symm (zeroPadPrefix2 s c)))) (qq i).1 * U (qq i) (CayleyParametrization (0, 0, u • A.symm (zeroPadPrefix2 s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hScaledCoords, hParamMapScaled]
    by_cases h1 : qq i ∈ sameExponent
    · simp only [coeffAt, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ otherExponents
      · simp only [coeffAt, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [coeffAt, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ sameExponent, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have hqAf : q ∈ Af := hSubsetAf (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q hqAf).1.continuousAt hc.continuousAt rfl, (hU q hqAf).2⟩
  have hinj : Set.InjOn Prod.fst (sameExponent : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have hqZeroSame : q0 ∈ sameExponent := Finset.mem_filter.mpr ⟨hMem108, rfl⟩
  have hStQZeroEqOne : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[PointCountHypotheses] fun _ => (1 : ℂ) := by
      filter_upwards [hNeZero59] with m hm
      simp only [μ, if_pos hqZeroSame]
      exact div_self (hm q0 hMem108)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact tower_step_of_line_expansion hEventual5 hFiniteCover hT hB hBase2 hPPrime hPhiPrimeAnalytic hPhiPrimeDepends hzero' sameExponent st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, hqZeroSame, by rw [hStQZeroEqOne]; exact one_ne_zero⟩ hSmul16

end

end ModularFiniteness.F.hasPolynomialReduction

namespace ModularFiniteness.F

noncomputable section

open Filter Topology ModularFiniteness.F.hasPolynomialReduction

theorem reduction_of_hypotheses (binaryField : BinaryField) (hEventual5 : eventuallyNearOrigin) (hTowerExtension : towerTransfer) (hLambdaSelection : rescaleCoeffsAdmissible) (hFiniteCover : pigeonholeLargeSubfamily) : integralFractionGeneratorBounds := by
  intro hBasicStep2 N ℓ s T hT S π A P Φ hB hBase2 hProj11 hΦ hD hEventual4
  classical
  obtain ⟨-, hInductionStep2, -, -⟩ := hBasicStep2
  obtain ⟨ρ, evalFun, x0, hCoeffMem2, hA, hRhoSpec, hD1, hDTwo2, hx0, hγ⟩ :=
    exists_seq_log_independent binaryField hLambdaSelection hT hB hProj11.2.1 hΦ hD
  obtain ⟨r', lp, hTendsto21, Af, a, U, hinj, hU, hExpansion⟩ := exists_local_monomial_unit_expansion hEventual5 hInductionStep2 hT hBase2 hA hRhoSpec hD1 x0 hx0 hγ
  have hID : On2 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (hTLeL s (A y.1)) q.1 * mono (ρ.nu2 m y.2) q.2 *
        U q (ρ.lam m, lp m, hTLeL s (A y.1), ρ.nu2 m y.2)) := by
    filter_upwards [hExpansion] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← hDTwo2]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let HasBoundedProjectiveCoords := Af.filter (fun q => ∀ᶠ m in PointCountHypotheses, α q m ≠ 0)
  have hNeZero59 : ∀ᶠ m in PointCountHypotheses, ∀ q ∈ HasBoundedProjectiveCoords, α q m ≠ 0 :=
    (Filter.eventually_all_finset HasBoundedProjectiveCoords).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in PointCountHypotheses, ∀ q ∈ Af, q ∉ HasBoundedProjectiveCoords → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ HasBoundedProjectiveCoords
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in PointCountHypotheses, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have hIndicesNonempty : HasBoundedProjectiveCoords.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hEventuallyAlphaZero : ∀ᶠ m in PointCountHypotheses, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hEventual4.and hID).and hEventuallyAlphaZero).and (eventually_nonempty_of_large hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.nu2 m x.2) q.2‖
  let coverFamily : {q // q ∈ HasBoundedProjectiveCoords} → SetSequence N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ HasBoundedProjectiveCoords, σ m x q ≤ σ m x i.1)
  have hEventuallyCovered : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∃ i, x ∈ coverFamily i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, hMem108, hmax⟩ := Finset.exists_max_image HasBoundedProjectiveCoords (σ m x) hIndicesNonempty
    exact ⟨⟨q0, hMem108⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, hMem108⟩, S1, hS1, hB1, hFirstPiece⟩ := hFiniteCover (X N ℓ) T hT S {q // q ∈ HasBoundedProjectiveCoords} coverFamily hB hEventuallyCovered
  have hSigmaMaxOn : On2 S1 (fun m x => ∀ q ∈ HasBoundedProjectiveCoords, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hFirstPiece m hx)).2
  let refinedCover : Option {q // q ∈ HasBoundedProjectiveCoords} → SetSequence N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ HasBoundedProjectiveCoords, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-BoxInputIndex T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-BoxInputIndex T m) * σ m x q0 ≤ σ m x i.1)
  have hEventuallyCover : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S1 m, ∃ o, x ∈ refinedCover o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ HasBoundedProjectiveCoords, q.2 ≠ q0.2 ∧ Real.exp (-BoxInputIndex T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, coveredSubset, hS2, hSubsetBound, hSecondPiece⟩ := hFiniteCover (X N ℓ) T hT S1 (Option {q // q ∈ HasBoundedProjectiveCoords}) refinedCover hB1 hEventuallyCover
  have hsub : boundedSubdatumEmbedding coveredSubset S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨coveredSubset, hsub, hSubsetBound, Or.inl ?_⟩
    have hi : On2 coveredSubset (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-BoxInputIndex T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hSecondPiece m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (eventually_nonempty_of_large hT hSubsetBound).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (hSecondPiece m hx)).2.1
    have hk : ackermannBound2 ρ.κ i.1.2 ≠ ackermannBound2 ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) hMem108, rfl⟩ heq)
    exact comparable_of_distinct_weights ρ (α i.1) (α q0) i.1.2 q0.2 hk (hNeZero59.mono fun m hm => hm _ i.2)
      (hNeZero59.mono fun m hm => hm _ hMem108)
      (on_mono (eventuallyOn_of_subfamily hSigmaMaxOn hS2) fun m x h => h _ i.2)
      (on_mono hi fun m x h => h.2)
  | none =>
    have hDominant3 : On2 coveredSubset (fun m x => ∀ q ∈ HasBoundedProjectiveCoords, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-BoxInputIndex T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hSecondPiece m hx)).2
    obtain ⟨η, hη, hEtaSpec⟩ := hBase2
    have hRestrictedTower2 : IsAdmissibleEquationSystem T coveredSubset s π A P := ⟨hProj11.1, fun C => eventuallyOn_of_subfamily (hProj11.2.1 C) hsub,
      fun j => ⟨(hProj11.2.2 j).1, (hProj11.2.2 j).2.1, (hProj11.2.2 j).2.2.1,
        eventuallyOn_of_subfamily (hProj11.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨furtherSubset, h3, hFurtherBound, hFurtherSpec⟩ := exists_refinement_with_extra_equation hEventual5 hFiniteCover hTowerExtension hT hSubsetBound ⟨η, hη, eventuallyOn_of_subfamily hEtaSpec hsub⟩ hRestrictedTower2
      (on_mono (eventuallyOn_of_subfamily hEventual4 hsub) fun m x h => h.1) hCoeffMem2 (fun C => eventuallyOn_of_subfamily (hA C) hsub) hTendsto21 hU
      (eventuallyOn_of_subfamily hID hsub) HasBoundedProjectiveCoords (Finset.filter_subset _ _) q0 hMem108 hNeZero59 hAn (eventuallyOn_of_subfamily hSigmaMaxOn hS2) hDominant3
    exact ⟨furtherSubset, fun m => (h3 m).trans (hsub m), hFurtherBound, Or.inr hFurtherSpec⟩

end

end ModularFiniteness.F
