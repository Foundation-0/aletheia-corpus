module

public import AbcConjecture.Foundations.JetTheory.DigitBandCharts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeetLift
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ : Type}

theorem finsetBoxSum_empty (u : σ → X) : finsetBoxSum ∅ u = 0 := by simp [finsetBoxSum]
theorem finsetBoxSum_congr {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : finsetBoxSum s u = finsetBoxSum s v := by
  rw [finsetBoxSum, finsetBoxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem isCone_of_flat {𝒦 : Set X} (h : FlatCone 𝒦) : IsCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem box_box_comm {𝒦 : Set X} (h : FlatCone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.assoc ha hb (h.box _ hc _ hd), h.assoc ha hc (h.box _ hb _ hd), ← h.assoc hb hc hd, ← h.assoc hc hb hd,
    box_comm b c]
theorem finsetBoxSum_box {𝒦 : Set X} (h : FlatCone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hv : ∀ i ∈ s, v i ∈ 𝒦) : finsetBoxSum s u ⊞₂ finsetBoxSum s v = finsetBoxSum s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetBoxSum_empty]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    rw [finsetBoxSum_insert h ha hu, finsetBoxSum_insert h ha hv, finsetBoxSum_insert h ha fun i hi => h.box _ (hu i hi) _ (hv i hi),
      ← ih hu' hv']
    exact box_box_comm h (hu a (Finset.mem_insert_self a s)) ((isCone_of_flat h).finsetBoxSum₂ hu')
      (hv a (Finset.mem_insert_self a s)) ((isCone_of_flat h).finsetBoxSum₂ hv')
theorem bar_congr {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : bar u N = bar v N := by
  refine dist_le_zero.1 (((bar_spec u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem eq_of_norm_le_of_norm_sq_le_inner {x y : X} (h : nrm x ≤ nrm y) (h' : nrm y ^ 2 ≤ ip x y) : x = y := by
  simpa using eq_box (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section Fil
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
theorem finsetBoxSum_pair {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    finsetBoxSum {a, b} u = u a ⊞₂ u b := by
  have flat := flat_pair (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [finsetBoxSum_insert flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [finsetBoxSum]
theorem finsetBoxSum_two (u : Fin 2 → M.F) : finsetBoxSum Finset.univ u = u 0 ⊞₂ u 1 :=
  finsetBoxSum_pair (a := 0) (b := 1) (by decide) u
theorem inner_smul_self_box (x y : M.F) (c : ℝ≥0) : ip x (c • x ⊞₂ y) = c * nrm x ^ 2 + ip x y := by
  rw [(flat_pair x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, coneInner_smul_right, coneInner_self]

theorem ray_bound_lim {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (bar x) atTop (𝓝 x₀))
    (hy : Tendsto (bar y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ Ξ₁ Ξ₂, Fil.Opp Ξ₁ Ξ₂ ∧ (∀ i ≤ N, Fil.Keeps Ξ₁ Ξ₂ (y i) ∧ Near Ξ₁ (x i) (y i)) ∧
      dRay Ξ x₀ y₀ ≤ dRay Ξ₁ x₀ y₀) : nrm x₀ ^ 2 + dRay Ξ x₀ y₀ ^ 2 ≤ nrm y₀ ^ 2 := by
  have nrm_c : Continuous (nrm : M.F → ℝ) := by unfold nrm; fun_prop
  have step : ∀ N, nrm (bar x N) ^ 2 + (max (dRay Ξ x₀ y₀ - dist x₀ (bar x N) - dist (bar y N) y₀) 0) ^ 2 ≤
      nrm (bar y N) ^ 2 := fun N => by
    obtain ⟨Ξ₁, Ξ₂, opp, near, le⟩ := h N
    have d3 := nrm_bar_dRay opp (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (near _ (min_le_right i N)).1) (fun i => (near _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, bar (fun i => z (min i N)) N = bar z N := fun z =>
      bar_congr fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := dRay_triangle Ξ₁ x₀ (bar x N) y₀
    have t₂ := dRay_triangle Ξ₁ (bar x N) (bar y N) y₀
    have l₁ := dRay_le Ξ₁ x₀ (bar x N)
    have l₂ := dRay_le Ξ₁ (bar y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact dRay_nonneg _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((nrm_c.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((nrm_c.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (dRay_nonneg _ _ _)] at lim
end Fil

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem exists_conj {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : ∃ g : Ren, variableMap₂ g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem unif_equiv {E : NameSampleSpace → Γ} (h : Unif E) (e : Γ ≃ Δ) : Unif (e ∘ E) := h.comp (balanced_equiv e)
theorem indep_of_unif {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) : Indep E E' := (unif_pair_iff.1 h).2.2
theorem unif_fst {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) : Unif E := (unif_pair_iff.1 h).1
theorem unif_snd {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) : Unif E' := (unif_pair_iff.1 h).2.1
theorem unif_swap {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif (pair E E')) : Unif (pair E' E) :=
  unif_equiv h (Equiv.prodComm _ _)
theorem unif_add [AddCommGroup Γ] {E E' : NameSampleSpace → Γ} (h : Unif (pair E E')) :
    Unif (pair E fun ω => E ω + E' ω) := unif_equiv h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem unif_add' [AddCommGroup Γ] {E E' : NameSampleSpace → Γ} (h : Unif (pair E E')) :
    Unif (pair E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using unif_add (unif_swap h)
theorem indep_rest {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → Γ} (h : Unif fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  indep_of_unif (unif_equiv h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem g_dRay (g : Ren) (Ξ x y : W.M.F) : dRay (g • Ξ) (g • x) (g • y) = dRay Ξ x y := by
  simp only [dRay, ← smul_comm g, ← g_box, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem inner_box_eq_of_indep₂ {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x)
    (hy : Fix Z' y) (hu : Fix Z' u) : ip (x ⊞₂ y) u = ip y u := by
  simpa using (N_prod_var h hN (x' := 0) (fun p _ => (coneInner_zero_left p).le) (by simpa using hN) hx
    (cone_fix Z).1.zero hy hu).2.1
theorem dRay_cancel {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z' Z) {Ξ Ξ' x y : W.M.F} (hN : InInvariantPolarCone Ξ') (hΞ' : Fix Z' Ξ')
    (hΞ : Fix Z Ξ) (hx : Fix Z x) (hy : Fix Z y) : dRay (Ξ ⊞₂ Ξ') x y = dRay Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (cone_fix (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (cone_fix (X := W.M.F) Z').1.smul t _ hΞ'
  have assoc : ∀ z, Fix Z z → z ⊞₂ t • (Ξ ⊞₂ Ξ') = t • Ξ' ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_box, box_comm z (t • Ξ), (N_cancel_var h hN' fix' (cone.smul t _ hΞ) hz).2, box_comm z,
      box_comm (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (N_cancel_var h hN' fix' (cone.box _ hx _ (cone.smul t _ hΞ)) (cone.box _ hy _ (cone.smul t _ hΞ))).1
end Model

end AbcFoundations.JetTheory.MeetLift
