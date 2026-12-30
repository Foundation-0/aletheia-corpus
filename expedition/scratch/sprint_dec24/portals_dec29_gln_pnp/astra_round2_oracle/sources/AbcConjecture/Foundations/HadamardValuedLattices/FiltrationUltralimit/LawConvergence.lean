module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.UniformTails
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.FiltrationOfLaw

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.FilUltralimit
universe u
open HCone Fil

section One
variable {L : Type*} [RkLat L]

theorem norm_sq_le (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem sq_add_sq_le (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_norm_sq_law2 (x y : Fil L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (law2 x y) :=
  ((memLp_fst x y).integrable_sq.add (memLp_snd x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_sq_le p))

theorem integral_tail_pairLaw_le (x y : Fil L) (A : ℝ≥0) :
    ∫ p, exc A p ∂law2 x y ≤ dist x (x.clip A) ^ 2 + dist y (y.clip A) ^ 2 := by
  have cont := continuous_excess₂ (E := ℝ) A
  have int₁ := integrable_excess₂ (integrable_norm_sq_law x) A
  have int₂ := integrable_excess₂ (integrable_norm_sq_law y) A
  rw [dist_clip_sq_eq_integral, dist_clip_sq_eq_integral]
  rw [← map_fst_jointLaw x y] at int₁ ⊢
  rw [← map_snd_jointLaw x y] at int₂ ⊢
  have int₁' := int₁.comp_measurable measurable_fst
  have int₂' := int₂.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_excess₂ (integrable_norm_sq_law2 x y) A) (int₁'.add int₂') fun p => ?_).trans_eq
    (integral_add int₁' int₂')
  simp only [exc, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {N : Type u} [RkLat N]
  (U : RkLat.IsUltra 𝒰 L N) {x y : ∀ i, Fil (L i)}

theorem HasUniformSquareTails.exists_eventually_integral_tail_pairLaw_le (hx : HasUniformSquareTails 𝒰 x) (hy : HasUniformSquareTails 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, exc A p ∂law2 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.pair hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (integral_tail_pairLaw_le _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def clsStep (x : ∀ i, Fil (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def limStep (x : ∀ i, Fil (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, clsStep U x b

theorem antitone_clsStep (x : ∀ i, Fil (L i)) : Antitone (clsStep U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_limStep (x : ∀ i, Fil (L i)) : Antitone (limStep U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem limStep_le_clsStep (x : ∀ i, Fil (L i)) {a b : ℝ} (h : b < a) : limStep U x a ≤ clsStep U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_quadrant (x y : ∀ i, Fil (L i)) (a b : ℝ) :
    Tendsto (fun i => (law2 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (clsStep U x a ⊓ clsStep U y b))) := by
  simp only [jointLaw_Ici_prod_Ici, clsStep, ← map_inf U.cls]
  exact U.tendsto_val _

theorem weak_quadrant {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : WeakTendsto (fun i => law2 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (limStep U x a ⊓ limStep U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have fall : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (clsStep U x a ⊓ clsStep U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (clsStep U x a' ⊓ clsStep U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.measureReal_le (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_quadrant U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_quadrant U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := RkLat.tendsto_val_iInf (a := fun n : ℕ => clsStep U x (a - 1 / (n + 1)) ⊓ clsStep U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (antitone_clsStep U x (fall a hmn)) (antitone_clsStep U y (fall b hmn))
    rw [iInf_inf_eq, ← iInf_Iio_eq (antitone_clsStep U x), ← iInf_Iio_eq (antitone_clsStep U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (fall a hmn)) (Ici_subset_Ici.2 (fall b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (iInf_Iio_eq (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (ValLat.val_mono (inf_le_inf (limStep_le_clsStep U x h₂) (limStep_le_clsStep U y h₄))).trans (step h₁ h₃).1

include U in
theorem exists_weak (hx : HasUniformSquareTails 𝒰 x) (hy : HasUniformSquareTails 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    WeakTendsto (fun i => law2 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.exists_eventually_integral_tail_pairLaw_le hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂law2 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := integral_norm_sq_le (integrable_norm_sq_law2 (x i) (y i)) A
    rw [jointLaw_univ] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := exists_weakTendsto 𝒰 (fun i => law2 (x i) (y i)) (fun i => integrable_norm_sq_law2 _ _)
    (hC.mono fun i hi => (jointLaw_univ _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_le (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_norm_sq_law2 _ _) hM).1⟩

theorem isFil_limStep (hx : HasUniformSquareTails 𝒰 x) : IsFil (limStep U x) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_weak U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine isFil_of_law (antitone_limStep U x) (iInf_Iio_left _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (limStep U x a), ← weak_quadrant U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, jointLaw_univ, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_mass
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_of_growth int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (sq_add_sq_le p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure IsLim (x : ∀ i, Fil (L i)) (z : Fil N) : Prop where
  ui : HasUniformSquareTails 𝒰 x
  step : ∀ a, z.step a = limStep U x a

theorem exists_isLim (hx : HasUniformSquareTails 𝒰 x) : ∃ z, IsLim U x z := ⟨.of _ (isFil_limStep U hx), hx, fun _ => rfl⟩

variable {U} {z w : Fil N}

theorem IsLim.unique (h : IsLim U x z) (h' : IsLim U x w) : z = w :=
  Fil.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem IsLim.tendsto_law2 (hx : IsLim U x z) (hy : IsLim U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂law2 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂law2 z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_weak U hx.ui hy.ui
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [jointLaw_unique z w fun a b => by rw [weak_quadrant U hγ, hx.step, hy.step]]
  refine hγ.of_growth (fun i => integrable_norm_sq_law2 _ _) int (hx.ui.exists_eventually_integral_tail_pairLaw_le hy.ui) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (sq_add_sq_le p) hC0]

end AbcFoundations.FilUltralimit
