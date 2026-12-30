import PCurvature.TameSystems.CuspGrowth
import PCurvature.Germs.Liouville

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PCurvatureTheory.Sys
open Matrix Polynomial TamePoint Filter
open scoped PowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Finset ℂ} {S : Sys ℂ ι} {M : Cochain P (Matrix ι ι ℂ)} {Y : Chart P → ℂ → Matrix ι ι ℂ}

theorem HasMonodromy.exists_isRep (h : S.HasMonodromy M) (hS : S.Tame) : ∃ e > 0, IsRep e M := by
  obtain ⟨Y, h⟩ := h
  choose e pos he using exists_turn h hS
  exact ⟨∏ c, e c, Finset.prod_pos fun c _ => pos c, h.toIsCocycle, fun c =>
    orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one (he c)).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ c)))⟩

theorem Frames.moderate (h : S.Frames M Y) (hS : S.Tame) : ∃ k : ℕ, ∀ a b,
    AtMost (fun i z => Y i z a b) (pole P · ^ k) ∧ AtMost (fun i z => (Y i z)⁻¹ a b) (pole P · ^ k) :=
  (exists_size_le h hS).imp fun _ h a b => ⟨fun i z hz => (norm_entry_le _ a b).trans (le_of_max_le_left (h i z hz)),
    fun i z hz => (norm_entry_le _ a b).trans (le_of_max_le_right (h i z hz))⟩

theorem _root_.PCurvatureTheory.TamePoint.exists_rational {f : Chart P → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) i.set)
    (h : ∀ i j : Chart P, ∀ z ∈ i.set ∩ j.set, f i z = f j z) {c : ℝ} {k : ℕ} (le : AtMost f (c * pole P · ^ k)) :
    ∃ p : ℂ[X], p.natDegree ≤ k * (1 + P.card) ∧ ∀ i : Chart P, ∀ z ∈ i.set, (punctures P).eval z ^ k * f i z = p.eval z := by
  refine (Germ.exists_polynomial (f := fun i z => (punctures P).eval z ^ k * f i z) (c := |c| * (∏ s ∈ P, (‖s‖ + 1)) ^ k)
    (fun i => by have := hf i; fun_prop) (fun i j z m => by rw [h i j z m]) fun i z hz => ?_).imp fun _ h => ⟨h.1, h.2.2⟩
  have pos := pole_pos P z
  have : ‖(punctures P).eval z‖ * pole P z ≤ far z * ∏ s ∈ P, ((‖s‖ + 1) * far z) := by
    rw [norm_punctures_mul_pole (Chart.notMem hz)]
    refine mul_le_mul_of_nonneg_left ?_ (far_pos z).le
    gcongr with s
    unfold far; nlinarith [norm_sub_le z s, norm_nonneg z, norm_nonneg s]
  calc _ ≤ ‖(punctures P).eval z‖ ^ k * (|c| * pole P z ^ k) := by rw [norm_mul, norm_pow]; grw [le i z hz, ← le_abs_self c]
    _ = |c| * (‖(punctures P).eval z‖ * pole P z) ^ k := by ring
    _ ≤ _ := by grw [this]; rw [Finset.prod_mul_distrib, Finset.prod_const]; exact le_of_eq (by ring)

open scoped Matrix.Norms.Operator in
theorem Frames.exists_coords (h : S.Frames M Y) (hS : S.Tame) : ∃ C : ℕ, ∀ (c : ℝ) (k : ℕ) (f : Chart P → ℂ → ι → ℂ), IsSection M f →
    AtMost f (c * pole P · ^ k) → ∃ p : ι → ℂ[X], (∀ a, (p a).natDegree ≤ (k + C) * (1 + P.card)) ∧
      ∀ i : Chart P, ∀ z ∈ i.set, ∀ b, (punctures P).eval z ^ (k + C) * f i z b = ∑ a, (p a).eval z * Y i z a b := by
  obtain ⟨C, hC⟩ := h.moderate hS
  refine ⟨C, fun c k f hf le => ?_⟩
  have inv {i : Chart P} {z} (hz : z ∈ i.set) : f i z ᵥ* (Y i z)⁻¹ ᵥ* Y i z = f i z := by
    rw [vecMul_vecMul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (h.unit i z hz)), vecMul_one]
  have (a : ι) := exists_rational (f := fun i z => (f i z ᵥ* (Y i z)⁻¹) a) (c := Fintype.card ι * c) (k := k + C)
    (fun i => .fun_sum fun b _ => (differentiableOn_pi.1 (hf.holo i) b).fun_mul fun z hz =>
      (hasDerivAt_iff.1 (TamePoint.differentiableAt_inv h hz).hasDerivAt b a).differentiableAt.differentiableWithinAt)
    (fun i j z m => congrFun (vecMul_injective_of_isUnit (h.unit i z m.1) <| by
      beta_reduce; rw [inv m.1, frames_eq h m.1 m.2, ← vecMul_vecMul, inv m.2, vecMul_transpose]; exact hf.glued m.1 m.2) a)
    fun i z hz => (norm_sum_le_of_le _ fun b _ => norm_mul_le_of_le ((norm_le_pi_norm _ b).trans (le i z hz)) ((hC b a).2 i z hz)).trans_eq
      (by simp; ring)
  choose p deg hp using this
  refine ⟨p, deg, fun i z hz b => ?_⟩
  simp only [← hp _ i z hz, mul_assoc, ← Finset.mul_sum]
  exact congr(_ * $(inv hz) b).symm

theorem _root_.PCurvatureTheory.TamePoint.analytic_frames (h : S.Frames M Y) (i : Chart P) (a b) : AnalyticOnNhd ℂ (Y i · a b) i.set :=
  DifferentiableOn.analyticOnNhd (fun z hz => (h.deriv i z hz a b).differentiableAt.differentiableWithinAt) i.isOpen

theorem _root_.PCurvatureTheory.TamePoint.series_comb (h : S.Frames M Y) (h₀ : 0 ∉ P) (p : ι → ℂ[X]) (c) :
    series (fun z => ∑ a, (p a).eval z * Y (.at P 0) z a c) = ∑ a, ∑ b, ((p a * C (Y (.at P 0) 0 b c) : ℂ[X]) : ℂ⟦X⟧) * S.fund a b := by
  have y (a : ι) := analytic_frames h _ a c 0 (Chart.mem_at h₀)
  have q (a : ι) := (p a).differentiable.analyticAt 0
  rw [Germ.series_sum fun a _ => (q a).fun_mul (y a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Germ.series_mul (q a) (y a), Germ.series_eval, h.series_eq h₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Polynomial.coe_mul, coe_C]; ring

theorem HasMonodromy.germs_eq_sum (h : S.HasMonodromy M) (hS : S.Tame) (h₀ : 0 ∉ P) : ∃ C : ℕ, ∀ k : ℕ, ∀ y ∈ germs M (pole P · ^ k), ∀ c,
    ∃ h : Matrix ι ι ℂ[X], (∀ a b, (h a b).natDegree ≤ (k + C) * (1 + P.card)) ∧
      (punctures P : ℂ⟦X⟧) ^ (k + C) * y c = ∑ a, ∑ b, (h a b : ℂ⟦X⟧) * S.fund a b := by
  obtain ⟨Y, h⟩ := h
  obtain ⟨n, hn⟩ := h.exists_coords hS
  refine ⟨n, fun k y ⟨f, hf, le, hy⟩ c => ?_⟩
  obtain ⟨p, deg, hp⟩ := hn 1 k f hf (by simpa using le)
  refine ⟨fun a b => p a * C (Y (.at P 0) 0 b c), fun a b => (natDegree_mul_C_le ..).trans (deg a), ?_⟩
  have m := Chart.mem_nhds (Chart.mem_at h₀)
  rw [← series_comb h h₀, hy, ← Polynomial.coe_pow, ← Germ.series_eval,
    ← Germ.series_mul ((Polynomial.differentiable _).analyticAt 0) ((differentiableOn_pi.1 (hf.holo _) c).analyticAt m)]
  exact Germ.series_congr (eventually_of_mem m fun z hz => by simpa using hp _ z hz c)

end PCurvatureTheory.Sys
