import Ising.Shared.Pressure.Selection.Free

/-!
# The finite structural selector, stage F4: attainment and semicontinuity

Everything is done in `Finset Site → ℝ` with the product topology.

* `fss_cpt_isClosed_graph`: the graph `{(K, P) | P ∈ 𝓕_R(K)}` of the feasible sets is closed
  (every constraint is a closed condition in finitely many continuous coordinates).
* `fss_cpt_feasible_subset_box`, `fss_cpt_isCompact_feasible`: each feasible set is a closed
  subset of the compact box `[0, 1]^{configurations}`, hence compact.
* `fss_cpt_continuous_obj`: the energy objective is continuous.
* `fss_attained`: both extrema are attained (nonemptiness by the free-state witness).
* `fss_cpt_eventually_lt`: if a continuous function exceeds `y` on `𝓕_R(K₀)`, it exceeds `y` on
  `𝓕_R(K)` for all `K` near `K₀` (the projection of a compact set is closed).
* `fss_semicont`: `L_R` is lower and `U_R` upper semicontinuous on `[0, ∞)`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- A bond mean is a continuous function of the vector `P` (a finite sum of coordinates). -/
theorem fss_cpt_continuous_mean (R : ℕ) (b : Bond) :
    Continuous fun P : Finset Site → ℝ ↦ fss_mean R P b := by
  unfold fss_mean
  exact continuous_finsetSum _ fun S _ ↦ (continuous_apply S).mul continuous_const

/-- The energy objective is a continuous function of the vector `P`. -/
theorem fss_cpt_continuous_obj (R : ℕ) : Continuous (fss_obj R) := by
  unfold fss_obj
  exact continuous_finsetSum _ fun d _ ↦ fss_cpt_continuous_mean R (0, d)

/-- The graph `{(K, P) | P ∈ 𝓕_R(K)}` of the feasible sets is closed. -/
theorem fss_cpt_isClosed_graph (R : ℕ) :
    IsClosed {p : ℝ × (Finset Site → ℝ) | p.2 ∈ fss_feasible R p.1} := by
  have hc : ∀ S : Finset Site, Continuous fun p : ℝ × (Finset Site → ℝ) ↦ p.2 S := fun S ↦
    (continuous_apply S).comp continuous_snd
  have hm : ∀ b : Bond, Continuous fun p : ℝ × (Finset Site → ℝ) ↦ fss_mean R p.2 b := fun b ↦
    (fss_cpt_continuous_mean R b).comp continuous_snd
  simp only [fss_feasible, Set.mem_ofPred_eq]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_eq (hc S) continuous_const
  · exact isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (hc S)
  · exact isClosed_eq (continuous_finsetSum _ fun S _ ↦ hc S) continuous_const
  · refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun S ↦
      isClosed_iInter fun _ ↦ isClosed_eq (hc _) ?_
    exact (Real.continuous_exp.comp (((continuous_const.mul continuous_fst).mul
      continuous_const).mul continuous_const)).mul (hc S)
  · exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ isClosed_eq (hm b) (hm _)

/-- Each feasible set is closed. -/
theorem fss_cpt_isClosed_feasible (R : ℕ) (K : ℝ) : IsClosed (fss_feasible R K) :=
  (fss_cpt_isClosed_graph R).preimage
    (continuous_const.prodMk continuous_id : Continuous fun P : Finset Site → ℝ ↦ (K, P))

/-- Each feasible set lies in the box `[0, 1]^{configurations}`. -/
theorem fss_cpt_feasible_subset_box (R : ℕ) (K : ℝ) :
    fss_feasible R K ⊆ Set.pi Set.univ fun _ : Finset Site ↦ Set.Icc (0 : ℝ) 1 := by
  rintro P ⟨h0, hnn, hsum, -, -⟩ S -
  by_cases hS : S ∈ (fss_omega R).powerset
  · refine ⟨hnn S hS, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun T hT ↦ hnn T hT) hS
  · rw [h0 S hS]
    exact ⟨le_rfl, zero_le_one⟩

/-- Each feasible set is compact. -/
theorem fss_cpt_isCompact_feasible (R : ℕ) (K : ℝ) : IsCompact (fss_feasible R K) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (fss_cpt_isClosed_feasible R K)
    (fss_cpt_feasible_subset_box R K)

/-- For `R ≥ 1` and `K ≥ 0` the feasible set is nonempty (the free-state witness). -/
theorem fss_cpt_nonempty {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    (fss_feasible R K).Nonempty :=
  ⟨_, (fss_freeMarginal_mem hR hK).1⟩

/-- **(B) Attainment.** Both extrema are attained by feasible witnesses. -/
theorem fss_attained {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    (∃ P ∈ fss_feasible R K, fss_obj R P = fss_L R K) ∧
      ∃ P ∈ fss_feasible R K, fss_obj R P = fss_U R K := by
  have hne := fss_cpt_nonempty hR hK
  have hcpt := fss_cpt_isCompact_feasible R K
  have hcont := (fss_cpt_continuous_obj R).continuousOn (s := fss_feasible R K)
  constructor
  · obtain ⟨P, hP, hmin⟩ := hcpt.exists_isMinOn hne hcont
    refine ⟨P, hP, le_antisymm ?_ (fss_L_le_obj hP)⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin hQ
  · obtain ⟨P, hP, hmax⟩ := hcpt.exists_isMaxOn hne hcont
    refine ⟨P, hP, le_antisymm (fss_obj_le_U hP) ?_⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmax hQ

/-- **Closed graph, quantitative form.** If a continuous function `g` exceeds `y` on the feasible
set at `K₀`, then it exceeds `y` on the feasible set at every `K` near `K₀`: the set of pairs
`(K, P)` with `|K - K₀| ≤ 1`, `P` feasible at `K` and `g P ≤ y` is compact, so its projection
to the `K`-axis is closed, and it does not contain `K₀`. -/
theorem fss_cpt_eventually_lt (R : ℕ) (K₀ y : ℝ) {g : (Finset Site → ℝ) → ℝ}
    (hg : Continuous g) (h : ∀ P ∈ fss_feasible R K₀, y < g P) :
    ∀ᶠ K in 𝓝 K₀, ∀ P ∈ fss_feasible R K, y < g P := by
  set C : Set (ℝ × (Finset Site → ℝ)) :=
    {p | p.1 ∈ Set.Icc (K₀ - 1) (K₀ + 1) ∧ p.2 ∈ fss_feasible R p.1 ∧ g p.2 ≤ y} with hC
  have hclosed : IsClosed C := by
    rw [hC]
    simp only [Set.ofPred_and]
    exact (isClosed_Icc.preimage continuous_fst).inter ((fss_cpt_isClosed_graph R).inter
      (isClosed_le (hg.comp continuous_snd) continuous_const))
  have hsub : C ⊆ Set.Icc (K₀ - 1) (K₀ + 1) ×ˢ
      Set.pi Set.univ fun _ : Finset Site ↦ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨K, P⟩ ⟨hK, hP, -⟩
    exact ⟨hK, fss_cpt_feasible_subset_box R K hP⟩
  have hcpt : IsCompact C :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset hclosed
      hsub
  have hproj : IsClosed (Prod.fst '' C) := (hcpt.image continuous_fst).isClosed
  have hK₀ : K₀ ∉ Prod.fst '' C := by
    rintro ⟨⟨K, P⟩, ⟨-, hP, hle⟩, rfl⟩
    exact absurd (h P hP) (not_lt.2 hle)
  filter_upwards [hproj.isOpen_compl.mem_nhds hK₀,
    Icc_mem_nhds (sub_one_lt K₀) (lt_add_one K₀)] with K hK hKI P hP
  by_contra hle
  exact hK ⟨(K, P), ⟨hKI, hP, not_lt.1 hle⟩, rfl⟩

/-- **(B) Semicontinuity.** `L_R` is lower and `U_R` upper semicontinuous on `[0, ∞)`. -/
theorem fss_semicont {R : ℕ} (hR : 1 ≤ R) :
    LowerSemicontinuousOn (fss_L R) (Set.Ici 0) ∧
      UpperSemicontinuousOn (fss_U R) (Set.Ici 0) := by
  constructor
  · intro K₀ _ y hy
    have hev := fss_cpt_eventually_lt R K₀ y (fss_cpt_continuous_obj R)
      fun P hP ↦ lt_of_lt_of_le hy (fss_L_le_obj hP)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with K hK hK0
    obtain ⟨P, hP, hPL⟩ := (fss_attained hR (Set.mem_Ici.1 hK0)).1
    rw [← hPL]
    exact hK P hP
  · intro K₀ _ y hy
    have hev := fss_cpt_eventually_lt R K₀ (-y) (fss_cpt_continuous_obj R).neg
      fun P hP ↦ neg_lt_neg (lt_of_le_of_lt (fss_obj_le_U hP) hy)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with K hK hK0
    obtain ⟨P, hP, hPU⟩ := (fss_attained hR (Set.mem_Ici.1 hK0)).2
    rw [← hPU]
    exact neg_lt_neg_iff.1 (hK P hP)

end Ising3D
