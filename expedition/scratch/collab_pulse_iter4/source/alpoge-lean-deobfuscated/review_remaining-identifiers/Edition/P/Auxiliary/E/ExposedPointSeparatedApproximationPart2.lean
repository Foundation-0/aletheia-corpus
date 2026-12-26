/- Reading edition
Shows that removing a ball around an exposed point strictly lowers the half-support
integral. Builds finite families of well-separated exposed points that approximate the
support integral of compact planar sets within ε.
-/

module

public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2
import P.Auxiliary.S.SupportFunctionAngularIntegrals

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SeparatedPoints
variable {K K' : Set EuclideanPlane} {p : EuclideanPlane}

theorem integral_lt_of_support_lt (h : K' ⊆ K) (hNonzero : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : supportFunction K' θ < supportFunction K θ) : halfSupportIntegral2 K' < halfSupportIntegral2 K := by
  obtain ⟨y, hy, hyEq⟩ :=
    ((SupportFunction.support_periodic K).sub (SupportFunction.support_periodic K')).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at hyEq
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (continuous_supportFun (hK.subset h)).continuousOn (continuous_supportFun hK).continuousOn
    (fun x _ => SupportFunction.support_mono2 h hNonzero hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold halfSupportIntegral2; linarith

def AbcCriteria (K : Set EuclideanPlane) (p : EuclideanPlane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * directionalProjection θ q + η * dist q p ^ 2 ≤ ρ * directionalProjection θ p

theorem AbcCriteria.integral_diff_ball_lt (hp : AbcCriteria K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (hNonzero : (K \ Metric.ball p r).Nonempty) : halfSupportIntegral2 (K \ Metric.ball p r) < halfSupportIntegral2 K := by
  obtain ⟨hpSpec, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := hNonzero
  have hd : ∀ q ∈ K \ Metric.ball p r, ρ * directionalProjection θ q + η * r ^ 2 ≤ ρ * directionalProjection θ p :=
    fun q hMemDiff => by
      have h1 : r ≤ dist q p := not_lt.1 hMemDiff.2
      nlinarith [hq q hMemDiff.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le h1) hη.le]
  have hRhoPos : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  refine integral_lt_of_support_lt Set.sdiff_subset ⟨q₀, hq₀⟩ hK (θ := θ) ?_
  calc supportFunction (K \ Metric.ball p r) θ ≤ directionalProjection θ p - η * r ^ 2 / ρ :=
        SupportFunction.support_le_of_projection_le ⟨q₀, hq₀⟩ fun q hMemDiff => by
          refine le_of_mul_le_mul_left ?_ hRhoPos
          rw [mul_sub, mul_div_cancel₀ _ hRhoPos.ne']
          linarith [hd q hMemDiff]
    _ < directionalProjection θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) hRhoPos]
    _ ≤ supportFunction K θ := SupportFunction.projection_le_support hK hpSpec θ

private theorem exposed_of_quadratic_max (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, directionalProjection θ q + η * ‖q‖ ^ 2 ≤ directionalProjection θ p + η * ‖p‖ ^ 2) : AbcCriteria K p := by
  obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * η * p 0 ∧
      ρ * Real.sin φ = Real.sin θ + 2 * η * p 1 :=
    ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [directionalProjection, PiLp.sub_apply, dist_eq_norm, SupportFunction.plane_norm_sq] at h1 ⊢
  linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb

theorem exists_exposed_approximation (hK : IsCompact K) (hNonzero : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset EuclideanPlane, P.Nonempty ∧ (∀ p ∈ P, AbcCriteria K p) ∧ halfSupportIntegral2 K - ε ≤ halfSupportIntegral2 P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hPiDelta⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have hSelectionBounded : IsBounded {p | AbcCriteria K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | AbcCriteria K p}, supportFunction K θ ≤ directionalProjection θ p + δ := fun θ => by
    have hc : Continuous fun q : EuclideanPlane => directionalProjection θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold directionalProjection; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hNonzero hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, exposed_of_quadratic_max hp hη hm, SupportFunction.support_le_of_projection_le hNonzero fun q hq => ?_⟩
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have hApprox := SupportFunction.half_support_le_of_projection_error hK.isBounded hSelectionBounded 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [SupportFunction.directional_projection_zero, add_zero]
    linarith [SupportFunction.projection_le_support hSelectionBounded hp θ]
  obtain ⟨S, hSFinite, hSSubset, hS⟩ := exists_finite_approx2 hSelectionBounded (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, hSFinite, fun p hp => hSSubset hp, by linarith⟩

variable {B : Type} [Fintype B]

structure SeparatedApproximation (K : B → Set EuclideanPlane) (ε : ℝ) (P : B → Finset EuclideanPlane) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  hGammaPos : 0 < γ₀
  mem : ∀ b, (P b : Set EuclideanPlane) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ halfSupportIntegral2 (K b) - ε ≤ halfSupportIntegral2 (P b)
  separated4 : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  support_integral_gap : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ halfSupportIntegral2 (K b) - halfSupportIntegral2 (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem eventually_mul_le_at_zero_right (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have h : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (eventually_le_nhds (by rwa [mul_zero]))

theorem exists_separated_approximation (K : B → Set EuclideanPlane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P r γ₀, SeparatedApproximation K ε P r γ₀ := by
  classical
  have hS : ∀ b, ∃ P : Finset EuclideanPlane, ((K b).Subsingleton → P = ∅) ∧
      (¬(K b).Subsingleton → P.Nonempty ∧ halfSupportIntegral2 (K b) - ε ≤ halfSupportIntegral2 P) ∧
      ∀ p ∈ P, AbcCriteria (K b) p ∧ (K b).Nontrivial := fun b => by
    by_cases h : (K b).Subsingleton
    · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
    · obtain ⟨P, hNonzero, hs, hV⟩ := exists_exposed_approximation (hK b).2 (hK b).1 hε
      exact ⟨P, fun h' => (h h').elim, fun _ => ⟨hNonzero, hV⟩,
        fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
  choose P hPSpec4 hPrimeSpec2 hPs using hS
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
      (eventually_all_finset _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => eventually_mul_le_at_zero_right 2 (dist_pos.2 hpq)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
      obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
      exact (eventually_mul_le_at_zero_right 1 (dist_pos.2 hqp)).mono fun r h =>
        ⟨q, hq, fun hb => by linarith [Metric.mem_ball.1 hb]⟩
  obtain ⟨r, ⟨happ, hout, hSmall⟩, hr0⟩ := ((h1.and (h2.and
    (eventually_mul_le_at_zero_right ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
      2 * γ ≤ halfSupportIntegral2 (K b) - halfSupportIntegral2 (K b \ Metric.ball p r) :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => eventually_mul_le_at_zero_right 2
      (sub_pos.2 ((hPs b p hp).1.integral_diff_ball_lt (hK b).2.isBounded hr0 (hout b p hp)))
  obtain ⟨γ₀, hGammaMem, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
  exact ⟨P, r, γ₀, ⟨hr0, hγ, fun b p hp => (hPs b p hp).1.1, hPSpec4, hPrimeSpec2, happ, hout, hGammaMem,
    by rw [← mul_assoc]; exact hSmall⟩⟩

theorem SeparatedApproximation.exists_finite_enlargement {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane}
    (h : SeparatedApproximation K ε P r γ₀) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset EuclideanPlane)
    (hS : ∀ b, (S b : Set EuclideanPlane) ⊆ K b) (b : B) :
    ∃ V : Finset EuclideanPlane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set EuclideanPlane) ⊆ K b ∧ halfSupportIntegral2 (K b) - γ₀ ≤ halfSupportIntegral2 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  choose o ho using h.out b
  obtain ⟨N, hNNeZero, hNBound, hEvalMem⟩ := exists_finite_approx2 (hK b).2.isBounded (hK b).1 h.hGammaPos
  refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, hNNeZero.mono fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
    hEvalMem.trans (halfPerimeter_mono (fun x hx => by simp [hx]) (Finset.finite_toSet _).isBounded),
    fun p hp => ⟨o p hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _
      ⟨p, hp⟩)), (ho p hp).2⟩⟩
  simp only [Finset.coe_union, Finset.coe_image]
  exact Set.union_subset (Set.union_subset (Set.union_subset hNBound (hS b)) (h.mem b))
    (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)

end AuxiliaryTheory.PlanarValuation.SeparatedPoints
