import PCurvature.TameSystems.ChartChains
import PCurvature.TameSystems.Main
import PCurvature.VectorBundles.PeakSections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PCurvatureTheory
open Matrix Polynomial Filter Topology
open scoped PowerSeries Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Finset ℂ} {S : Sys ℂ ι} {M : Cochain P (Matrix ι ι ℂ)} {Y : Chart P → ℂ → Matrix ι ι ℂ}

namespace TamePoint

theorem relation_iff (h : S.Frames M Y) (h₀ : 0 ∉ P) (h₁ : Y (.at P 0) 0 = 1) (p : Matrix ι ι ℂ[X]) :
    ∑ a, ∑ b, (p a b : ℂ⟦X⟧) * S.fund a b = 0 ↔ ∀ᶠ z in 𝓝 0, ∑ b, ∑ a, (p a b).eval z * Y (.at P 0) z a b = 0 := by
  have an (b : ι) (_ : b ∈ Finset.univ) : AnalyticAt ℂ (fun z => ∑ a, (p a b).eval z * Y (.at P 0) z a b) 0 :=
    Finset.analyticAt_fun_sum _ fun a _ => ((p a b).differentiable.analyticAt 0).fun_mul (analytic_frames h _ a b 0 (Chart.mem_at h₀))
  refine .trans ?_ (Germ.series_inj (Finset.analyticAt_fun_sum _ an) analyticAt_const)
  rw [Germ.series_sum an, Finset.sum_comm]
  simp [series_comb h h₀, h₁, Matrix.one_apply, apply_ite Polynomial.toPowerSeries]

theorem exists_section {e : ℕ} (hM : IsRep e M) (he : 0 < e) (h₀ : 0 ∉ P) {Γ : Submonoid (Matrix ι ι ℂ)} (mem : ∀ i j, M i j ∈ Γ)
    {U : Submodule ℂ (Matrix ι ι ℂ)} (hU : ∀ g ∈ Γ, ∀ u ∈ U, g * u ∈ U) {u} (hu : u ∈ U) (ne : u ≠ 0) :
    ∃ (F : Chart P → ℂ → U) (c : ℝ) (k : ℕ), F (.at P 0) 0 ≠ 0 ∧
      ∀ b, IsSection M (fun i z a => (F i z).1 a b) ∧ AtMost (fun i z a => (F i z).1 a b) (c * pole P · ^ k) := by
  let ρ : Γ →* Module.End ℂ U := ⟨⟨fun g => (LinearMap.mulLeft ℂ g.1).restrict (hU g g.2),
    LinearMap.ext fun _ => Subtype.ext (one_mul _)⟩, fun _ _ => LinearMap.ext fun _ => Subtype.ext (mul_assoc ..)⟩
  have rep : IsRep e fun i j => (⟨M i j, mem i j⟩ : Γ) := ⟨⟨fun i => Subtype.ext (hM.refl i), fun a b c => Subtype.ext (hM.trans a b c)⟩,
    fun c => Γ.subtype_injective (by rw [map_pow, ← holonomy_map]; exact hM.turn c)⟩
  obtain ⟨n, hn, pos⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop ‖M i j‖).and (eventually_gt_atTop 0)).exists
  obtain ⟨C, r, hr, h⟩ := exists_peak h₀ he
  obtain ⟨F, hF, le, near⟩ := h _ U _ n (rep.map ρ) (fun i j v => norm_mul_le_of_le (hn i j) (le_refl ‖v.1‖)) pos ⟨u, hu⟩
  refine ⟨F, ‖u‖, C * n, fun z => ?_, fun b => ⟨⟨fun i j z hi hj => ?_, fun i => differentiableOn_pi.2 fun a => ?_⟩, fun i z hz => ?_⟩⟩
  · exact (div_lt_self (norm_pos_iff.2 ne) (one_lt_pow₀ one_lt_two pos.ne')).not_ge (by simpa [z] using near 0 (by simp [hr.le]))
  · exact congr(fun a => $(hF.glued hi hj).1 a b)
  · exact (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ a b ∘ₗ U.subtype)).differentiable.comp_differentiableOn (hF.holo i)
  · refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_entry_le _ a b).trans ((le i z hz).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (far_pos z).le (far_le_pole P z) _) (norm_nonneg _)

end TamePoint

namespace Sys
open TamePoint

theorem HasMonodromy.irred (h : S.HasMonodromy M) (h₀ : 0 ∉ P) (hM : Spans M) : S.Irred := by
  obtain ⟨_, h'⟩ := h
  obtain ⟨N, Y, h, h₁⟩ := S.exists_frames h₀ h'.regular
  obtain ⟨g, -, hg⟩ := h'.unique h
  intro p hp
  let φ (g : Matrix ι ι ℂ) (i : Chart P) (z : ℂ) := (g * ((Y i z)ᵀ * p.map (eval z))).trace
  have spread {g} {i : Chart P} {z} (hz : z ∈ i.set) (e : φ g i =ᶠ[𝓝 z] 0) : Set.EqOn (φ g i) 0 i.set := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) (fun z hz => ?_) i.convex.isPreconnected hz e
    exact Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.fun_mul <|
      Finset.analyticAt_fun_sum _ fun c _ => (analytic_frames h i c b z hz).fun_mul ((p c a).differentiable.analyticAt z)
  have go {i j γ} (c : Chart.Chain i j γ) : ∀ g, Set.EqOn (φ g i) 0 i.set → Set.EqOn (φ (g * holonomy N γ) j) 0 j.set := by
    induction c with
    | nil => simp
    | cons o _ ih =>
      intro g e
      obtain ⟨z, hi, hj⟩ := o
      rw [holonomy_cons, ← mul_assoc]
      refine ih _ (spread hj ?_)
      filter_upwards [Chart.mem_nhds hi, Chart.mem_nhds hj] with w hi hj
      simpa [φ, frames_eq h hi hj, mul_assoc] using e hi
  have m := Chart.mem_at h₀
  have start := spread (g := 1) m (((relation_iff h h₀ h₁ p).1 hp).mono fun z e => by
    simp only [φ, one_mul]; simpa [trace, Matrix.mul_apply, mul_comm] using e)
  refine Matrix.ext fun a b => eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds 0 (mem_of_superset (Chart.mem_nhds m) fun z hz => ?_))
  have : (Y (.at P 0) z)ᵀ * p.map (eval z) = 0 := spans_iff.1 (hM.conj g hg) _ (by rintro _ ⟨γ, c, rfl⟩; simpa using go c 1 start hz)
  exact congr($(((isUnit_transpose _).2 (h.unit _ z hz)).mul_right_eq_zero.1 this) a b)

theorem HasMonodromy.spans (h : S.HasMonodromy M) (h₀ : 0 ∉ P) (hS : S.Tame) (hI : S.Irred) : Spans M := by
  classical
  obtain ⟨_, h'⟩ := h
  obtain ⟨N, Y, h, h₁⟩ := S.exists_frames h₀ h'.regular
  obtain ⟨g, -, hg⟩ := h.unique h'
  refine (spans_iff.2 fun u hu => by_contra fun ne => ?_).conj g hg
  have m := Chart.mem_at h₀
  obtain ⟨g, one, hg⟩ := Chart.exists_gauge h.toIsCocycle ⟨0, m⟩
  set Γ := Chart.monodromy N (.at P 0)
  have h₂ := (h.conj g).congr (M' := fun i j => if (i.set ∩ j.set).Nonempty then (g i).val * N i j * (g j)⁻¹.val else 1)
    (fun i => by simp [h.refl]) fun i j o => by simp only [o, ite_true]
  obtain ⟨e, he, rep⟩ := HasMonodromy.exists_isRep ⟨_, h₂⟩ hS
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (Matrix ι ι ℂ), ∀ u, u ∈ U ↔ ∀ g ∈ Γ, (g * u).trace = 0 :=
    ⟨⨅ g ∈ Γ, (traceLinearMap ι ℂ ℂ ∘ₗ .mulLeft ℂ g).ker, by simp⟩
  obtain ⟨F, c, k, F0, hF⟩ := exists_section rep he h₀ (Γ := Γ) (fun i j => by split_ifs with o; exacts [hg i j o, one_mem _])
    (fun g hg u hu => (hU _).2 fun g' hg' => mul_assoc g' g u ▸ (hU u).1 hu _ (mul_mem hg' hg)) ((hU u).2 hu) ne
  obtain ⟨C, hC⟩ := h₂.exists_coords hS
  choose p _ hp using fun b => hC c k _ (hF b).1 (hF b).2
  have : Matrix.of (fun a b => p b a) = 0 := hI _ <| (relation_iff h₂ h₀ (by simp [one, h₁]) _).2 <| eventually_of_mem (Chart.mem_nhds m) fun z hz => by
    simp only [of_apply, ← hp _ _ z hz, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (by simpa [trace] using (hU _).1 (F (.at P 0) z).2 1 (one_mem _))
  have z (a b : ι) : p b a = 0 := congr($this a b)
  exact F0 (Subtype.ext (Matrix.ext fun a b => by simpa [z, eval_punctures_eq_zero, h₀] using hp b _ 0 m a))

theorem HasMonodromy.eq_top (h : S.HasMonodromy M) (hS : S.Tame) (hI : S.Irred) (h₀ : 0 ∉ P) (W : Chart P → Submodule ℂ (Matrix ι ι ℂ))
    (hW : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → ∀ g ∈ W i, g * M i j ∈ W j) (h1 : 1 ∈ W (.at P 0)) : W (.at P 0) = ⊤ :=
  (h.spans h₀ hS hI).eq_top W hW h1

end Sys
end PCurvatureTheory
