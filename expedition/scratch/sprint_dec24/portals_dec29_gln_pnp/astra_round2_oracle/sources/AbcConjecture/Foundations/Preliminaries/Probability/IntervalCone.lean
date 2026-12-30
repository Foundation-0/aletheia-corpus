module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace AbcFoundations.IntervalCone
variable {n : Measure ℝ} [IsFiniteMeasure n]

theorem ae_nonneg_of_Ioc {g : ℝ → ℝ} (hg : Integrable g n) (h : ∀ s t, s ≤ t → 0 ≤ ∫ x in Ioc s t, g x ∂n) :
    0 ≤ᵐ[n] g := by
  have hIcc : ∀ s t, s ≤ t → 0 ≤ ∫ x in Icc s t, g x ∂n := by
    intro s t hst
    obtain ⟨u, hu, hus, hlim⟩ := exists_seq_strictMono_tendsto s
    have hanti : Antitone fun k => Ioc (u k) t := fun i j hij => Ioc_subset_Ioc_left (hu.monotone hij)
    have hI : ⋂ k, Ioc (u k) t = Icc s t := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hx => ⟨le_of_tendsto' hlim fun k => (hx k).1.le, (hx 0).2⟩, fun hx k => ⟨(hus k).trans_le hx.1, hx.2⟩⟩
    have := tendsto_setIntegral_of_antitone (fun k => measurableSet_Ioc) hanti ⟨0, hg.integrableOn⟩
    rw [hI] at this
    exact ge_of_tendsto' this fun k => h _ _ ((hus k).le.trans hst)
  filter_upwards [(Besicovitch.vitaliFamily n).ae_tendsto_average hg.locallyIntegrable] with x hx
  refine ge_of_tendsto (hx.comp (Besicovitch.tendsto_filterAt n x)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Function.comp_apply, setAverage_eq, Real.closedBall_eq_Icc]
  exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (hIcc _ _ (by linarith))

def ind (n : Measure ℝ) [IsFiniteMeasure n] {S : Set ℝ} (hS : MeasurableSet S) : Lp ℝ 2 n :=
  indicatorConstLp 2 hS (measure_ne_top n S) 1

theorem inner_ind {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℝ 2 n) : ⟪ind n hS, g⟫_ℝ = ∫ x in S, g x ∂n := by
  rw [ind, L2.inner_indicatorConstLp_one]

theorem mem_of_nonneg {C : Set (Lp ℝ 2 n)} (hc : IsClosed C) (hadd : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C)
    (hsmul : ∀ (c : ℝ≥0), ∀ f ∈ C, (c : ℝ) • f ∈ C)
    (hI : ∀ s t, s ≤ t → ind n (measurableSet_Ioc (a := s) (b := t)) ∈ C) {f : Lp ℝ 2 n} (hf : 0 ≤ᵐ[n] f) :
    f ∈ C := by
  let C' : ProperCone ℝ (Lp ℝ 2 n) :=
    { carrier := C
      add_mem' := fun {f g} hf hg => hadd f hf g hg
      zero_mem' := by simpa using hsmul 0 _ (hI 0 0 le_rfl)
      smul_mem' := fun c f hf => hsmul ⟨c.1, c.2⟩ f hf
      isClosed' := hc }
  by_contra hn
  obtain ⟨g, hg, hgf⟩ := C'.hyperplane_separation' (x₀ := f) hn
  have hg0 : 0 ≤ᵐ[n] g := ae_nonneg_of_Ioc ((Lp.memLp g).integrable one_le_two) fun s t hst => by
    rw [← inner_ind measurableSet_Ioc]; exact hg _ (hI s t hst)
  refine hgf.not_ge ?_
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf, hg0] with x h₁ h₂
  simpa using mul_nonneg h₂ h₁

def Adm (n : Measure ℝ) (φ : ℝ → ℝ) : Prop := MemLp φ 2 n ∧ 0 ≤ᵐ[n] φ

namespace Adm
variable {φ ψ : ℝ → ℝ}
omit [IsFiniteMeasure n] in
theorem smul (h : Adm n φ) (c : ℝ≥0) : Adm n fun x => c * φ x :=
  ⟨h.1.const_mul c, by filter_upwards [h.2] with x h₁ using mul_nonneg c.2 h₁⟩
omit [IsFiniteMeasure n] in
theorem sub (h : Adm n φ) (h' : Adm n ψ) (hle : ψ ≤ᵐ[n] φ) : Adm n fun x => φ x - ψ x :=
  ⟨h.1.sub h'.1, by filter_upwards [hle] with x h₁ using sub_nonneg.2 h₁⟩
omit [IsFiniteMeasure n] in
theorem indicator (h : Adm n φ) {S : Set ℝ} (hS : MeasurableSet S) : Adm n (S.indicator φ) :=
  ⟨h.1.indicator hS, by filter_upwards [h.2] with x h₁ using Set.indicator_apply_nonneg fun _ => h₁⟩
omit [IsFiniteMeasure n] in
theorem integrable_mul (h : Adm n φ) (h' : Adm n ψ) : Integrable (fun x => φ x * ψ x) n := h.1.integrable_mul h'.1
theorem integrable (h : Adm n φ) : Integrable φ n := h.1.integrable one_le_two
theorem of_bound (hm : Measurable φ) (C : ℝ) (h : ∀ᵐ x ∂n, 0 ≤ φ x ∧ φ x ≤ C) : Adm n φ :=
  ⟨MemLp.of_bound hm.aestronglyMeasurable C (by
    filter_upwards [h] with x hx using by rw [Real.norm_of_nonneg hx.1]; exact hx.2), h.mono fun _ hx => hx.1⟩
theorem const {c : ℝ} (hc : 0 ≤ c) : Adm n fun _ => c :=
  of_bound measurable_const c (.of_forall fun _ => ⟨hc, le_rfl⟩)
end Adm

theorem le_of_local {lo hi δ ε : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi) (F : (ℝ → ℝ) → ℝ)
    (hadd : ∀ φ ψ χ, Adm n φ → Adm n ψ → Adm n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ t ∈ Icc lo hi, ∀ ψ, Adm n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) → F ψ ≤ ε * ∫ x, ψ x ∂n)
    {ψ : ℝ → ℝ} (hψ : Adm n ψ) : F ψ ≤ ε * ∫ x, ψ x ∂n := by
  have key : ∀ k : ℕ, ∀ ψ, Adm n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo + k * δ) → F ψ ≤ ε * ∫ x, ψ x ∂n := by
    intro k
    induction k with
    | zero =>
      intro ψ hψ h
      refine hloc lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [h, hs] with x h₁ h₂ hx
      exact ⟨by linarith [h₂.1], by simpa using h₁ hx⟩
    | succ k ih =>
      intro ψ hψ h
      have hS : MeasurableSet (Iic (lo + k * δ)) := measurableSet_Iic
      have h₁ := ih _ (hψ.indicator hS) (.of_forall fun x hx => mem_Iic.1 (Set.mem_of_indicator_ne_zero hx))
      have hk : 0 ≤ ((k + 1 : ℕ) : ℝ) * δ := by positivity
      have h₂ := hloc (min (lo + (k + 1 : ℕ) * δ) hi) ⟨le_min (by linarith) hlo, min_le_right _ _⟩ _
        (hψ.indicator hS.compl) (by
          filter_upwards [h, hs] with x hx hx' h0
          have hm : lo + k * δ < x := by simpa using Set.mem_of_indicator_ne_zero h0
          have h0' : ψ x ≠ 0 := fun e => h0 (Set.indicator_apply_eq_zero.2 fun _ => e)
          refine ⟨?_, le_min (hx h0') hx'.2⟩
          have := min_le_left (lo + (k + 1 : ℕ) * δ) hi
          push_cast at this ⊢
          linarith)
      have h₃ := hadd _ _ ψ (hψ.indicator hS) (hψ.indicator hS.compl) hψ
        fun x => (Set.indicator_self_add_compl_apply _ _ _).symm
      rw [integral_indicator hS] at h₁
      rw [integral_indicator hS.compl] at h₂
      rw [← integral_add_compl hS hψ.integrable]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((hi - lo) / δ)
  refine key k ψ hψ ?_
  filter_upwards [hs] with x hx _
  have := (div_le_iff₀ hδ).1 hk
  linarith [hx.2]

theorem nonpos_of_local {lo hi δ₀ C : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ₀) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (hadd : ∀ φ ψ χ, Adm n φ → Adm n ψ → Adm n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, Adm n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n) {ψ : ℝ → ℝ} (hψ : Adm n ψ) : F ψ ≤ 0 := by
  have hc : Continuous fun δ : ℝ => C * δ * ∫ x, ψ x ∂n := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [mul_zero, zero_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ hδ using le_of_local hlo hδ.1 hs F hadd (hloc δ hδ) hψ

end AbcFoundations.IntervalCone
