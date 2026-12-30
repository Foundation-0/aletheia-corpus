module

public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.ProductCalculus
public import AbcConjecture.Foundations.Preliminaries.Probability.IntervalCone

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure
open HCone Hadamard Member IntervalCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → Member a) (e : ι → H)
inductive Rep : Member a → H → Prop
  | gen (i) : Rep (E i) (e i)
  | sum {A B C f g} : IsSum A B C → Rep A f → Rep B g → Rep C (f + g)
  | diff {A B C f g} : IsSum A B C → Rep A f → Rep C g → Rep B (g - f)
  | smul {A f} (c : ℝ≥0) : Rep A f → Rep (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → Member a} {f : ℕ → H} {B g} : (∀ k, Rep (A k) (f k)) → Lim A B →
      (∀ W, (∀ k, Compat (A k) W) → Compat B W) → Tendsto f atTop (𝓝 g) → Rep B g
variable {E e} {A B W : Member a} {f g w : H}
theorem Rep.compat (h : Rep E e A f) (hW : ∀ i, Compat (E i) W) : Compat A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.compat h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.compat_of_isSum_right h₁ h₂
  | smul c _ h₁ => exact compatible_smul_left h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem Rep.memberInner_eq_of_rep (h : Rep E e A f) (hW : ∀ i, Compat (E i) W) (hw : ∀ i, ipL (E i) W = ⟪e i, w⟫_ℝ) :
    ipL A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.ipL (r₁.compat hW) (r₂.compat hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.ipL (r₁.compat hW) (hs.compat_of_isSum_right (r₁.compat hW) (r₂.compat hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [memberInner_smul_left, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.ipL W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, Compat (E i) (E j)) (he : ∀ i j, ipL (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem Rep.pair (h : Rep E e A f) (h' : Rep E e B g) : Compat A B ∧ ipL A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, Compat (E i) B := fun i => (h'.compat fun j => hc j i).symm
  refine ⟨h.compat h₁, h.memberInner_eq_of_rep h₁ fun i => ?_⟩
  rw [memberInner_comm, h'.memberInner_eq_of_rep (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem Rep.dist_eq (h : Rep E e A f) (h' : Rep E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_f_sq, (h.pair hc he h).2, (h'.pair hc he h').2,
    (h.pair hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem isClosed_rep : IsClosed {f | ∃ A, Rep E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have hcau : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).dist_eq hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := exists_lim A (fun m k => ((hA m).pair hc he (hA k)).1) hcau
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep

variable {n : Measure ℝ}
structure Integral (a : Act (FinitaryGL p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → Member a
  compat : ∀ {φ ψ}, Adm n φ → Adm n ψ → Compat (I φ) (I ψ)
  ip : ∀ {φ ψ}, Adm n φ → Adm n ψ → ipL (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n

theorem inner_toLp {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

theorem exists_integral [IsFiniteMeasure n] (E : ℝ → Member a) (hc : ∀ s t, Compat (E s) (E t))
    (hle : ∀ s t, s ≤ t → MemberLe (E s) (E t)) (hip : ∀ s t, s ≤ t → ipL (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, Compat (E t) W) → ∀ φ, Adm n φ → Compat (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => ind n (measurableSet_Iic (a := t))
  have he' : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, ind]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, ipL (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, he' s t h]
    · rw [memberInner_comm, hip t s h, real_inner_comm, he' t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, Rep E e A f := fun f hf => by
    refine mem_of_nonneg (isClosed_rep hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (isSum_box (hA.pair hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert Rep.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, ind]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : Adm n φ, Rep E e A (h.1.toLp φ) := fun φ => by
    by_cases h : Adm n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).pair hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).pair hc he (hI _ hψ)).2.trans (inner_toLp _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).compat hW⟩
  have hφ : Adm n ((Iic t).indicator 1) := (Adm.const zero_le_one).indicator measurableSet_Iic
  have r₁ : Rep E e (I _) (e t) := hI _ hφ
  have r₂ : Rep E e (E t) (e t) := .gen t
  refine eqv_of_memberInner_dist_nonpos (r₁.pair hc he r₂).1 ?_
  rw [(r₁.pair hc he r₁).2, (r₂.pair hc he r₂).2, (r₁.pair hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem isSum (hφ : Adm n φ) (hψ : Adm n ψ) (hχ : Adm n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsSum (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, Adm n ω → ipL (J.I χ) (J.I ω) = ipL (J.I φ) (J.I ω) + ipL (J.I ψ) (J.I ω) := fun hω => by
    rw [J.ip hχ hω, J.ip hφ hω, J.ip hψ hω, ← integral_add (hφ.integrable_mul hω) (hψ.integrable_mul hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact isSum_of_memberInner (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem eqv_smul (c : ℝ≥0) (hφ : Adm n φ) (hψ : Adm n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, Adm n ω → ipL (J.I ψ) (J.I ω) = c * ipL (J.I φ) (J.I ω) := fun hω => by
    rw [J.ip hψ hω, J.ip hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine eqv_of_memberInner_dist_nonpos (compatible_smul_right (J.compat hψ hφ) c) ?_
  rw [memberInner_smul_left, memberInner_smul_right, memberInner_smul_right, key hψ, memberInner_comm (J.I φ) (J.I ψ), key hφ]
  linarith
theorem eqv (hφ : Adm n φ) (hψ : Adm n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [Member.one_smul] using J.eqv_smul 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end AbcFoundations.JetTheory.OrthogonalMeasure
