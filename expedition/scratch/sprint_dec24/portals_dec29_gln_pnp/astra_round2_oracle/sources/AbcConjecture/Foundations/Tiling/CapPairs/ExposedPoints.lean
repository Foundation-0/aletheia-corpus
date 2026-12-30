module

public import AbcConjecture.Foundations.Tiling.Plane
import AbcConjecture.Foundations.Tiling.SupportFunction.CircleIntegrals

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace AbcFoundations.Tiling.CapPairs
variable {K K' : Set E2} {p : E2}

theorem intrinsicVolume_lt_of_supp_lt (h : K' ⊆ K) (hne : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : supp K' θ < supp K θ) : HalfPerimeter K' < HalfPerimeter K := by
  have hper : Function.Periodic (fun θ => supp K θ - supp K' θ) (2 * Real.pi) :=
    (SupportFunction.supp_periodic K).sub (SupportFunction.supp_periodic K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (continuous_supp (hK.subset h)).continuousOn (continuous_supp hK).continuousOn
    (fun θ _ => SupportFunction.supp_mono h hne hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold HalfPerimeter
  linarith

def Sharp (K : Set E2) (p : E2) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * dirForm θ q + η * dist q p ^ 2 ≤ ρ * dirForm θ p

theorem Sharp.intrinsicVolume_diff_ball_lt (hp : Sharp K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (hne : (K \ Metric.ball p r).Nonempty) : HalfPerimeter (K \ Metric.ball p r) < HalfPerimeter K := by
  obtain ⟨hpK, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have hfar : ∀ q ∈ K \ Metric.ball p r, ρ * dirForm θ q + η * r ^ 2 ≤ ρ * dirForm θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have hgap : 0 < η * r ^ 2 := by positivity
  have hρ' : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := hne
    linarith [hfar q hq]
  refine intrinsicVolume_lt_of_supp_lt Set.sdiff_subset hne hK (θ := θ) ?_
  have hle : supp (K \ Metric.ball p r) θ ≤ dirForm θ p - η * r ^ 2 / ρ := SupportFunction.supp_le hne fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ hρ']
    linarith [hfar q hq]
  linarith [SupportFunction.le_supp hK hpK θ, div_pos hgap hρ']

private theorem exists_dirForm (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : E2, ρ * dirForm θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [dirForm]
  linear_combination q 0 * h1 + q 1 * h2

private theorem sharp_of_isMaxOn (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, dirForm θ q + η * ‖q‖ ^ 2 ≤ dirForm θ p + η * ‖p‖ ^ 2) : Sharp K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := exists_dirForm (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [SupportFunction.norm_sq_eq, SupportFunction.norm_sq_eq, dirForm, dirForm] at hq'
  rw [hφ, hφ, dist_eq_norm, SupportFunction.norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem exists_sharp_finset (hK : IsCompact K) (hne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset E2, P.Nonempty ∧ (∀ p ∈ P, Sharp K p) ∧ HalfPerimeter K - ε ≤ HalfPerimeter P := by
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have hδ0 : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, Sharp K p ∧ supp K θ ≤ dirForm θ p + δ := fun θ => by
    have hc : Continuous fun q : E2 => dirForm θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (SupportFunction.continuous_dirForm_pt θ).fun_add (by fun_prop)
    obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
    refine ⟨p, sharp_of_isMaxOn hp hη hpmax, SupportFunction.supp_le hne fun q hq => ?_⟩
    have h1 : dirForm θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ dirForm θ p + δ / R ^ 2 * ‖p‖ ^ 2 := hpmax hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | Sharp K p} := hK.isBounded.subset fun p hp => hp.1
  have hVS : HalfPerimeter K ≤ HalfPerimeter {p | Sharp K p} + Real.pi * δ := SupportFunction.firstIntrinsicVolume_le_of_supportFunction_le hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [SupportFunction.dirForm_zero]
    linarith [SupportFunction.le_supp hE hp θ]
  obtain ⟨P, hPne, hP, hPVS⟩ := exists_finset_halfPerimeter_sub_le hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at hVS
  exact ⟨P, hPne, fun p hp => hP hp, by linarith⟩

variable {B : Type} [Fintype B]

structure Caps (K : B → Set E2) (ε : ℝ) (P : B → Finset E2) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  γ_pos : 0 < γ₀
  mem : ∀ b, (P b : Set E2) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ HalfPerimeter (K b) - ε ≤ HalfPerimeter (P b)
  apart : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  gap : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ HalfPerimeter (K b) - HalfPerimeter (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem eventually_mul_le (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem exists_Caps (K : B → Set E2) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, Caps K ε P r γ₀ := by
  classical
  choose P₀ hne hsharp hVS using fun b => exists_sharp_finset (hK b).2 (hK b).1 hε
  let P : B → Finset E2 := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ Sharp (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, hsharp b p (by simpa [P, hb] using hp)⟩
  have hapart : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => eventually_mul_le 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [eventually_mul_le 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr⟩ := ((hapart.and (hout.and
    (eventually_mul_le ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hgap : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ HalfPerimeter (K b) - HalfPerimeter (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      eventually_mul_le 2 (sub_pos.2 ((hP b p hp).2.intrinsicVolume_diff_ball_lt (hK b).2.isBounded hr (hr2 b p hp)))
  obtain ⟨γ₀, hγ, hγ0⟩ := (hgap.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, hγ0, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, hr2, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨hne b, hVS b⟩

theorem Caps.exists_vertices {K : B → Set E2} {ε r γ₀ : ℝ} {P : B → Finset E2} (h : Caps K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset E2) (hS : ∀ b, (S b : Set E2) ⊆ K b) (b : B) :
    ∃ V : Finset E2, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set E2) ⊆ K b ∧ HalfPerimeter (K b) - γ₀ ≤ HalfPerimeter V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, hNne, hN, hNVS⟩ := exists_finset_halfPerimeter_sub_le (hK b).2.isBounded (hK b).1 h.γ_pos
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, hNne.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, hNVS.trans (firstIntrinsicVolume_mono (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end AbcFoundations.Tiling.CapPairs
