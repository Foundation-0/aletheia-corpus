module
public import AbcConjecture.Foundations.JetTheory.WindowJets.FlatCone
import AbcConjecture.Foundations.WittJets.ExactJets.StepFunctionDensity.GeometricGrid
import AbcConjecture.Foundations.JetTheory.BandMoments.Rotation

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open JetTheory Tiles

def WindowInterval (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def IsWindowProfile (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := IsBoundedBorelProfile p γ ∧ ∀ μ ∉ WindowInterval p, γ μ = 0
def gam (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def oneI (p : ℕ) : ℝ → ℝ≥0 := (WindowInterval p).indicator 1
def profileInnerProduct (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure₂ p
def profileLogIntegral (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logMeasure₂ p
def profileLogSqDist (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure₂ p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem IsWindowProfile.zero : IsWindowProfile p 0 := ⟨WindowJets.isBoundedBorelProfile_zero, fun _ _ => rfl⟩
theorem IsWindowProfile.add (h : IsWindowProfile p γ) (h' : IsWindowProfile p γ') : IsWindowProfile p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem IsWindowProfile.smul (h : IsWindowProfile p γ) (c : ℝ≥0) : IsWindowProfile p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem IsWindowProfile.sub (h : IsWindowProfile p γ) (h' : Measurable γ') : IsWindowProfile p (γ - γ') :=
  ⟨h.1.sub h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem IsWindowProfile.sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsWindowProfile p (f i)) : IsWindowProfile p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsWindowProfile.add) IsWindowProfile.zero h
private theorem profile_indicator₂ (h : IsBoundedBorelProfile p γ) (hU : MeasurableSet U) (hU' : U ⊆ WindowInterval p) : IsWindowProfile p (U.indicator γ) :=
  ⟨h.indicator hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem profile_oneI : IsWindowProfile p (oneI p) := profile_indicator₂ WindowJets.isBoundedBorelProfile_one measurableSet_Ioo le_rfl
theorem profile_oneA (h : win η l ⊆ WindowInterval p) : IsWindowProfile p (windowIndicator η l) := profile_indicator₂ WindowJets.isBoundedBorelProfile_one measurableSet_Ioo h
theorem profile_gam (hU : MeasurableSet U) (h : U ⊆ WindowInterval p) : IsWindowProfile p (gam U) := profile_indicator₂ IsBoundedBorelProfile.id hU h
theorem profileLogSqDist_eq (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') : profileLogSqDist p γ γ' = profileInnerProduct p γ γ + profileInnerProduct p γ' γ' - 2 * profileInnerProduct p γ γ' :=
  h.integral_sub_sq logMeasure_compl_Ico h'
theorem profileInner_add (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') {δ : ℝ → ℝ≥0} (hδ : IsBoundedBorelProfile p δ) :
    profileInnerProduct p δ (γ + γ') = profileInnerProduct p δ γ + profileInnerProduct p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable logMeasure_compl_Ico) ((hδ.mul h').integrable logMeasure_compl_Ico))
  simp only [profileInnerProduct, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrable_sub_sq (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logMeasure₂ p) :=
  ((h.memLp logMeasure_compl_Ico).sub (h'.memLp logMeasure_compl_Ico)).integrable_sq
private theorem profileLogSqDist_le_two_mul (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') {δ : ℝ → ℝ≥0} (hδ : IsBoundedBorelProfile p δ) :
    profileLogSqDist p γ γ' ≤ 2 * profileLogSqDist p γ δ + 2 * profileLogSqDist p δ γ' := by
  have i₁ := (integrable_sub_sq h hδ).const_mul 2
  have i₂ := (integrable_sub_sq hδ h').const_mul 2
  rw [profileLogSqDist, profileLogSqDist, profileLogSqDist, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrable_sub_sq h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem exists_window₂ (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, JetTheory.Par p η l ∧ lo η l = a ∧ hi η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have elo : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have ehi : hi (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [hi]
    field_simp
    ring
  refine ⟨_, _, par_of_ends hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨elo.symm ▸ ha, ehi.symm ▸ hb⟩, elo, ehi⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem exists_continuous (h : IsWindowProfile p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ IsBoundedBorelProfile p g ∧ profileLogSqDist p γ ((WindowInterval p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.memLp (logMeasure_compl_Ico (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have prof : IsBoundedBorelProfile p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, prof, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrable_sub_sq h.1 (prof.indicator measurableSet_Ioo))
    ((h.1.memLp logMeasure_compl_Ico).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ WindowInterval p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem dense_steps (hp : 7 ≤ p) (h : IsWindowProfile p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, JetTheory.Par p (η i) (l i) ∧ win (η i) (l i) ⊆ WindowInterval p) ∧
      profileLogSqDist p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, cont, prof, close⟩ := exists_continuous h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, wins, sub, close'⟩ :=
    exists_cells (U := WindowInterval p) hp isOpen_Ioo le_rfl cont prof (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨wins.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • windowIndicator η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • windowIndicator η l]
  have := profileLogSqDist_le_two_mul h.1 (WindowJets.isBoundedBorelProfile_sum (s := Λ) fun l _ => (isBoundedBorelProfile_windowIndicator η l).smul (g (lo η l)))
    (prof.indicator (I := WindowInterval p) measurableSet_Ioo)
  change profileLogSqDist p _ _ < _ at close'
  linarith

theorem exists_tiles (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ WindowInterval p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WindowJets.Wins p η Λ ∧ (∀ l ∈ Λ, win η l ⊆ U) ∧
      profileLogSqDist p (gam U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  exists_cells hp hU h continuous_real_toNNReal IsBoundedBorelProfile.id hε

omit [Fact p.Prime] in
private theorem eq_sum_windowIndicator {Λ : Finset ℝ} (h : WindowJets.Wins p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ win η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ win η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowIndicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ win η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowIndicator, Set.indicator_of_notMem fun hμ' => e (WindowJets.eq_of_mem_window_of_mem_window h.disj hl' hl hμ' hμ)]]
    simp [windowIndicator, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowIndicator, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem gam_of_mem {Λ : Finset ℝ} (h : WindowJets.Wins p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ win η l) :
    (gam (⋃ l ∈ Λ, win η l) μ : ℝ) = μ := by
  rw [gam, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).window_subset_Ico hμ).1)]
private theorem gam_of_notMem {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ win η l) :
    gam (⋃ l ∈ Λ, win η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrable_pow_mul_windowIndicator (n : ℕ) : Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) (logMeasure₂ p) := by
  have : (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) = (win η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ]
  rw [this, win, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem gam_wins {Λ : Finset ℝ} (h : WindowJets.Wins p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi η l ≤ lam) :
    profileInnerProduct p (gam (⋃ l ∈ Λ, win η l)) (gam (⋃ l ∈ Λ, win η l)) = ∑ l ∈ Λ, (hi η l ^ 2 - lo η l ^ 2) / 2 ∧
    profileLogIntegral p (gam (⋃ l ∈ Λ, win η l)) = ∑ l ∈ Λ, (hi η l - lo η l) ∧
    profileLogSqDist p (gam (⋃ l ∈ Λ, win η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) ≤ (η * lam) ^ 2 * (Λ.card * wd η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := eq_sum_windowIndicator h (f := fun μ => gam (⋃ l ∈ Λ, win η l) μ * gam (⋃ l ∈ Λ, win η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [gam_of_mem h hl hμ, sq]) fun μ hμ => by
        simp [gam_of_notMem hμ]
    rw [profileInnerProduct, funext parts, integral_finsetSum _ fun l _ => integrable_pow_mul_windowIndicator 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_windowIndicator_moments.2.2
  · have parts := eq_sum_windowIndicator h (f := fun μ => gam (⋃ l ∈ Λ, win η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => gam_of_mem h hl hμ) fun μ hμ => by simp [gam_of_notMem hμ]
    rw [profileLogIntegral, funext parts, integral_finsetSum _ fun l _ => by simpa using integrable_pow_mul_windowIndicator 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_windowIndicator_moments.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (windowIndicator η l μ : ℝ)) (logMeasure₂ p) := fun l _ =>
      ((isBoundedBorelProfile_windowIndicator η l).integrable logMeasure_compl_Ico).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure₂ p = (η * lam) ^ 2 * (Λ.card * wd η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).integral_windowIndicator_moments.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := eq_sum_windowIndicator h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (gam (⋃ l ∈ Λ, win η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [gam_of_mem h hl hμ, sum_windowIndicator_of_mem h.disj (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [gam_of_notMem hμ, sum_windowIndicator_of_notMem (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ win η l
    · obtain ⟨-, η0, η4, l2, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [hi] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) η0.le
        nlinarith
    · simp [windowIndicator, hμ]

end AbcFoundations.WittJets
