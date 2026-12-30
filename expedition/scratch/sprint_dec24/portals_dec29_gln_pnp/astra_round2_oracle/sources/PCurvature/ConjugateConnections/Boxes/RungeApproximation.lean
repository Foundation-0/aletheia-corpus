import PCurvature.ConjugateConnections.Boxes.CauchyEstimates
import PCurvature.VectorBundles.CauchyTransform
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace PCurvatureTheory.Conjugate.Boxes
open Polynomial Filter Topology Real Metric Finset MeasureTheory
open GaussianFoundations.Existence.Dbar (mass)
open scoped ContDiff

theorem exists_poly {K : Set ℂ} {φ : ℂ → ℂ} {r ε : ℝ} {d : ℕ} (hK : IsCompact K) (hr : 0 < r) (cont : Continuous φ) (zero : ∀ z ∉ K, φ z = 0)
    (le : ∀ z, ‖φ z‖ ≤ ε * max 1 (‖z‖ / r) ^ d) : ∃ h : ℂ[X], h.natDegree ≤ d ∧ ∀ x, ‖x‖ ≤ r → ‖cauchy φ x - h.eval x‖ ≤ cauchyNorm K * ε := by
  have hφ : HasCompactSupport φ := .intro hK zero
  let o (z : ℂ) := if r < ‖z‖ then z⁻¹ else 0
  have int k : Integrable fun z => φ z * o z ^ (k + 1) := by
    refine (cont.integrable_of_hasCompactSupport hφ).mul_bdd (c := r⁻¹ ^ (k + 1)) ?_ (.of_forall fun z => ?_)
    · exact ((Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_inv measurable_const).pow_const _).aestronglyMeasurable
    simp only [norm_pow, o]
    gcongr
    split_ifs with h
    exacts [by simpa using inv_anti₀ hr h.le, by simpa using hr.le]
  refine ⟨∑ k ∈ range d, monomial k ((∫ z, φ z * o z ^ (k + 1)) * -(mass : ℂ)⁻¹),
    natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_monomial_le _).trans (mem_range.1 hk).le, fun x hx => ?_⟩
  refine le_of_eq_of_le (congrArg _ ?_) (norm_cauchy_le hK (g := fun z => φ z * if r < ‖z‖ then (x / z) ^ d else 1)
    (fun z hz => by simp [zero z hz]) (fun z => ?_) x)
  · simp only [eval_finsetSum, eval_monomial, ← integral_mul_const, cauchy]
    rw [← integral_sub_left_eq_self _ _ x, ← integral_finsetSum _ fun k _ => ((int k).mul_const _).mul_const _,
      ← integral_sub ((integrable_cauchy cont hφ x).comp_sub_left x) (integrable_finsetSum _ fun k _ => ((int k).mul_const _).mul_const _)]
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans (integral_sub_left_eq_self _ _ x)
    obtain far | far := em' (r < ‖z‖)
    · simp [o, far]
    have z0 : z ≠ 0 := norm_pos_iff.1 (hr.trans far)
    have zx : x - z ≠ 0 := sub_ne_zero.2 fun e => far.not_ge (e ▸ hx)
    simp only [o, far, ite_true, sub_sub_cancel, smul_eq_mul]
    clear le
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, ← sub_sub, ih, inv_pow, div_pow, div_pow]; field_simp; ring
  · specialize le z
    split_ifs with far
    · rw [max_eq_right ((one_le_div hr).2 far.le)] at le
      grw [norm_mul, norm_pow, norm_div, hx, le, mul_assoc, ← mul_pow]
      simp [hr.ne', norm_pos_iff.1 (hr.trans far)]
    · simpa [max_eq_left ((div_le_one hr).2 (not_lt.1 far))] using le

variable {ι : Type} [Fintype ι]

def Agree (U : ι → Set ℂ) (u : ι → ℂ → ℂ) (ε : ℝ) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (u i) (U i)) ∧ ∀ i j, ∀ x ∈ U i, x ∈ U j → ‖u i x - u j x‖ ≤ ε

theorem runge {K : Set ℂ} (hK : IsCompact K) {U : ι → Set ℂ} (ho : ∀ i, IsOpen (U i)) (cover : K ⊆ ⋃ i, U i) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ u, ∀ ε ≥ 0, ∀ d : ℕ, Agree U u ε → (∀ i, ∀ z ∈ U i, K ∉ 𝓝 z → ‖u i z‖ ≤ ε * max 1 (‖z‖ / r) ^ d) →
      ∃ h : ℂ[X], h.natDegree ≤ d ∧ ∀ i, ∀ x ∈ U i, x ∈ K → ‖x‖ ≤ r → ‖u i x - h.eval x‖ ≤ C * ε := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨ψ, sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ ℂ) hK.isClosed (U · ∩ ball 0 R)
    (fun i => (ho i).inter isOpen_ball) (by rw [← Set.iUnion_inter]; exact Set.subset_inter cover hR)
  let θ i z : ℂ := ψ i z
  have smooth i : ContDiff ℝ ∞ (θ i) := Complex.ofRealCLM.contDiff.comp (ψ i).contMDiff.contDiff
  have one x (hx : x ∈ K) : ∑ i, θ i x = 1 := by simpa [finsum_eq_sum_of_fintype] using congrArg Complex.ofReal (ψ.sum_eq_one hx)
  have zero i z (h : z ∉ U i ∩ ball 0 R) : ∀ᶠ x in 𝓝 z, θ i x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 fun mem => h (sub i mem)).mono fun _ => Complex.ofReal_eq_zero.2
  have out z (hz : z ∉ closedBall 0 R) i := zero i z fun h => hz (ball_subset_closedBall h.2)
  choose M hM using fun i => (contDiff_dbar (smooth i)).continuous.bounded_above_of_compact_support
    (.intro (isCompact_closedBall 0 R) fun z hz => dbar_of_eventually (out z hz i))
  refine ⟨1 + cauchyNorm (closedBall 0 R) * ∑ i, M i, fun u ε ε0 d ⟨hu, near⟩ small => ?_⟩
  have term i z : ContDiffAt ℝ ∞ (fun x => θ i x * u i x) z ∧ dbar (fun x => θ i x * u i x) z = dbar (θ i) z * u i z := by
    by_cases h : z ∈ U i ∩ ball 0 R
    · have := (hu i z h.1).differentiableAt
      exact ⟨(smooth i).contDiffAt.mul ((hu i z h.1).contDiffAt.restrict_scalars ℝ), by
        simp [dbar_mul ((smooth i).differentiable (by simp) z) (this.restrictScalars ℝ), dbar_eq_zero this]⟩
    · have : ∀ᶠ x in 𝓝 z, θ i x * u i x = 0 := (zero i z h).mono fun x hx => by simp [hx]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq this, by simp [dbar_of_eventually this, dbar_of_eventually (zero i z h)]⟩
  let G x := ∑ i, θ i x * u i x
  have hG : ContDiff ℝ ∞ G := .sum fun i _ => contDiff_iff_contDiffAt.2 fun z => (term i z).1
  have key z : dbar G z = ∑ i, dbar (θ i) z * u i z :=
    (dbar_sum fun i _ => (term i z).1.differentiableAt (by simp)).trans (sum_congr rfl fun i _ => (term i z).2)
  have le z : ‖dbar G z‖ ≤ (∑ i, M i) * ε * max 1 (‖z‖ / r) ^ d := by
    obtain ⟨v, e, hv⟩ : ∃ v, (∑ i, dbar (θ i) z) * v = 0 ∧ ∀ i, z ∈ U i → ‖u i z - v‖ ≤ ε * max 1 (‖z‖ / r) ^ d := by
      obtain h | h := em' (K ∈ 𝓝 z)
      · exact ⟨0, by simp, fun i hz => by simpa using small i z hz h⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (cover (mem_of_mem_nhds h))
      refine ⟨u j z, ?_, fun i hz => (near i j z hz hj).trans (le_mul_of_one_le_right ε0 (one_le_pow₀ (le_max_left ..)))⟩
      rw [← dbar_sum fun i _ => (smooth i).differentiable (by simp) z, dbar_of_eventually (eventually_of_mem h one), zero_mul]
    rw [key, ← sub_zero (∑ i, _), ← e, mul_assoc, sum_mul, sum_mul, ← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [← mul_sub]
    by_cases h : z ∈ U i ∩ ball 0 R
    · exact norm_mul_le_of_le (hM i z) (hv i h.1)
    · have := (norm_nonneg _).trans (hM i z)
      rw [dbar_of_eventually (zero i z h), zero_mul, norm_zero]; positivity
  obtain ⟨h, deg, hh⟩ := exists_poly (isCompact_closedBall 0 R) hr (contDiff_dbar hG).continuous
    (fun z hz => by simp [key, dbar_of_eventually (out z hz _)]) le
  refine ⟨h, deg, fun i x hi hx hr => ?_⟩
  rw [add_mul, one_mul, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (mem_closedBall_iff_norm'.1 ?_) (hh x hr))
  rw [cauchy_dbar hG (.intro (isCompact_closedBall 0 R) fun z hz => by simp [G, (out z hz _).self_of_nhds])]
  simpa only [finsum_eq_sum_of_fintype, Complex.real_smul] using ψ.finsum_smul_mem_convex (g := u) hx
    (fun j h => mem_closedBall_iff_norm.2 (near j i x (sub j (subset_tsupport _ h)).1 hi)) (convex_closedBall (u i x) ε)

theorem exists_growth (q : ℂ[X]) {r : ℝ} (hr : 0 < r) : ∃ Q : ℝ, ∀ z, ‖q.eval z‖ ≤ Q * max 1 (‖z‖ / r) ^ q.natDegree := by
  refine ⟨∑ k ∈ range (q.natDegree + 1), ‖q.coeff k‖ * r ^ k, fun z => ?_⟩
  rw [eval_eq_sum_range, sum_mul]
  refine norm_sum_le_of_le _ fun k hk => ?_
  grw [← pow_le_pow_right₀ (le_max_left ..) (mem_range_succ_iff.1 hk), norm_mul, norm_pow, mul_assoc, ← mul_pow]
  gcongr
  exact (div_le_iff₀' hr).1 (le_max_right ..)

theorem exists_compact (q : ℂ[X]) {K₀ : Set ℂ} (hK : IsCompact K₀) (hq : ∀ x ∈ K₀, q.eval x ≠ 0) {δ : ℝ} (hδ : 0 < δ) (B c : ℝ) :
    ∃ (K : Set ℂ) (c' : ℝ), IsCompact K ∧ (∀ x ∈ K, q.eval x ≠ 0) ∧ ∀ (ι : Type) [Fintype ι] (U : ι → Set ℂ), (∀ i, IsOpen (U i)) → K ⊆ ⋃ i, U i →
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, δ * N ≤ n → ∀ u, Agree U u (exp (c' * N)) → (∀ i, ∀ z ∈ U i, ‖u i z‖ ≤ exp ((log (‖z‖ + 3) + B) * N)) →
        ∃ h : ℂ[X], h.natDegree ≤ (q.natDegree + 1) * n + N ∧ ∀ i, ∀ x ∈ U i, x ∈ K₀ → ‖q.eval x ^ n * u i x - h.eval x‖ ≤ exp (c * N) := by
  obtain ⟨r, hr, sub⟩ := hK.isBounded.exists_pos_norm_le
  let m (z : ℂ) := max 1 (‖z‖ / r)
  let v z := ‖q.eval z‖ / m z ^ (q.natDegree + 1)
  have cont : Continuous v := .div (by fun_prop) (by fun_prop) fun z => by positivity
  obtain ⟨ρ, ρ0, hρ⟩ := hK.exists_forall_le' cont.continuousOn (a := 0) fun x hx => by have := hq x hx; positivity
  obtain ⟨s, s0, small, hs⟩ := ((eventually_le_atBot 0).and ((tendsto_exp_atBot.eventually_le_const ρ0).and
    (eventually_le_atBot ((c - 1 - B - log (r + 3)) / δ)))).exists
  have compact : IsCompact {z | exp s ≤ v z} := by
    obtain ⟨Q, hQ⟩ := exists_growth q hr
    refine (isCompact_closedBall 0 (Q / exp s * r)).of_isClosed_subset (isClosed_le continuous_const cont) fun z hz => ?_
    have := ((le_div_iff₀ (by positivity)).1 hz).trans (hQ z)
    rw [pow_succ', ← mul_assoc] at this
    exact mem_closedBall_zero_iff.2 ((div_le_iff₀ hr).1 ((le_max_right 1 _).trans
      ((le_div_iff₀' (exp_pos s)).2 (le_of_mul_le_mul_right this (by positivity)))))
  obtain ⟨R, hR⟩ := compact.isBounded.subset_ball 0
  obtain ⟨Q, hQ⟩ := exists_pow_le (isCompact_closedBall 0 R) q.continuousOn
  refine ⟨_, c - 1 - Q, compact, fun x hx h => (exp_pos s).not_ge (by simpa [v, h] using hx), fun ι _ U ho cover => ?_⟩
  obtain ⟨C, hC⟩ := runge compact (U := (U · ∩ ball 0 R)) (fun i => (ho i).inter isOpen_ball)
    (by rw [← Set.iUnion_inter]; exact Set.subset_inter cover hR) hr
  filter_upwards [const_le C] with N hN n le ge u ⟨hu, near⟩ growth
  have agree : Agree (U · ∩ ball 0 R) (fun i x => q.eval x ^ n * u i x) (exp ((c - 1) * N)) :=
    ⟨fun i x hx => ((analytic_eval q x).pow n).mul (hu i x hx.1), fun i j x hi hj => by
      simpa only [mul_sub, add_sub_cancel] using norm_mul_le_exp (hQ x (ball_subset_closedBall hi.2) N n le) (near i j x hi.1 hj.1)⟩
  refine (hC _ _ (exp_nonneg _) _ agree fun i z hz h => ?_).imp fun h hh => ⟨hh.1, fun i x hi hx => ?_⟩
  · have hv : v z ≤ exp s := not_lt.1 fun lt => h ((cont.tendsto z).eventually_const_le lt)
    have hm : ‖z‖ + 3 ≤ (r + 3) * m z := by linarith [le_max_left 1 (‖z‖ / r), (div_le_iff₀ hr).1 (le_max_right 1 (‖z‖ / r))]
    have m0 : 0 < m z := by positivity
    change _ ≤ _ * m z ^ _
    grw [norm_mul, norm_pow, growth i z hz.1, (div_le_iff₀ (by positivity)).1 hv, log_le_log (by positivity) hm, log_mul (by positivity) m0.ne']
    obtain ⟨l, hl⟩ : ∃ l, m z = exp l := ⟨_, (exp_log m0).symm⟩
    simp only [hl, log_exp, ← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    nlinarith [(le_div_iff₀ hδ).1 hs, N.cast_nonneg (α := ℝ)]
  · have mem := small.trans (hρ x hx)
    simpa using (hh.2 i x ⟨hi, hR mem⟩ mem (sub x hx)).trans (hN _)

end PCurvatureTheory.Conjugate.Boxes
