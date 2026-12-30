import PCurvature.TraceFormula.OverconvergentSeries.Basic
import PCurvature.TraceFormula.OverconvergentSeries.Main

namespace PCurvatureTheory.Trace.Nuclear

open Filter Topology Real
open scoped PowerSeries

variable {K ι : Type*} [NormedField K] {q : Polynomial K} {θ η : ℝ} {u v : Module.End K (ι → K⟦X⟧)} {f : ι → K⟦X⟧}

structure Slope (q : Polynomial K) (θ : ℝ) (u : Module.End K (ι → K⟦X⟧)) : Prop where
  pos : 0 < θ
  le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ C, ∀ b f, (∀ i, Within q (θ * ε) b (f i)) → ∀ i, Within q ε (C * b) (u f i)

theorem rescale {p : ℝ → Prop} (hθ : 0 < θ) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p (θ * ε) := by
  have := Filter.TendstoNhdsWithinIoi.const_mul hθ (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  rw [mul_zero] at this
  exact this.eventually h

theorem positive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin

theorem eventually_within [Finite ι] (h : ∀ i, Over q (f i)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ b, ∀ i, Within q ε b (f i) := by
  have (i : ι) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, Within q ε b (f i) := by
    obtain ⟨δ, hδ, a, h⟩ := h i
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using (eventually_ge_atTop a).mono fun b => h.mono hε.2
  exact (eventually_all.2 this).mono fun ε h => (eventually_all.2 h).exists

theorem Slope.mul (hu : Slope q θ u) (hv : Slope q η v) : Slope q (η * θ) (u * v) := by
  refine ⟨mul_pos hv.pos hu.pos, ?_⟩
  filter_upwards [hu.le, rescale hu.pos hv.le] with ε ⟨C, hC⟩ ⟨D, hD⟩
  exact ⟨C * D, by simpa only [mul_assoc, Module.End.mul_apply] using fun b f h => hC _ _ (hD b f h)⟩

theorem slope_one (hθ : 1 ≤ θ) : Slope q θ (1 : Module.End K (ι → K⟦X⟧)) :=
  ⟨one_pos.trans_le hθ, positive.mono fun _ hε => ⟨1, fun b _ h i => (h i).mono (le_mul_of_one_le_left hε.le hθ) (one_mul b).ge⟩⟩

variable [IsUltrametricDist K] [Fintype ι]

theorem Slope.mem_rows (hu : Slope q θ u) (hf : f ∈ rows q ι) : u f ∈ rows q ι := by
  obtain ⟨ε, hε, ⟨C, hC⟩, b, hb⟩ := (positive.and (hu.le.and (rescale hu.pos (eventually_within (Trace.mem_rows.1 hf))))).exists
  exact Trace.mem_rows.2 fun i => ⟨ε, hε, _, hC b f hb i⟩

theorem slope_vecMul (hq : Unital q) {g : Matrix ι ι K⟦X⟧} (hg : ∀ i j, Over q (g i j)) : Slope q 1 (g.vecMulLinear.restrictScalars K) := by
  refine ⟨one_pos, ?_⟩
  filter_upwards [positive, eventually_within fun a : ι × ι => hg a.1 a.2] with ε hε ⟨a, ha⟩
  refine ⟨exp ε * a, fun b f h j => ?_⟩
  rw [one_mul] at h
  have (i : ι) : Within q ε (exp ε * a * b) (f i * g i j) := mul_comm (g i j) _ ▸ (ha (i, j)).mul hq hε.le (h i)
  exact Within.sum (this j).nonneg fun i _ => this i

theorem slope_nabla {S : Sys K ι} (hq : Unital S.q) : Slope S.q 1 (nabla S) := by
  refine ⟨one_pos, ?_⟩
  filter_upwards [positive, (slope_vecMul hq (g := S.A.map fun a : Polynomial K => (S.q : K⟦X⟧)⁻¹ * (a : K⟦X⟧))
    fun i j => (over_inv hq).mul hq (over_coe hq _)).le] with ε hε ⟨C, hC⟩
  refine ⟨max (exp ε) C, fun b f h i => ?_⟩
  have := (h i).nonneg
  exact ((Within.derivative hq hε.le (one_mul ε ▸ h i)).mono le_rfl (by gcongr; simp)).add ((hC b f h i).mono le_rfl (by gcongr; simp))

theorem slope_dwork {Q a : ℕ} (h : Stable q Q) (ha : a < Q) {g : Matrix ι ι K⟦X⟧} (hg : ∀ i j, Over q (g i j)) :
    Slope q (Q : ℝ)⁻¹ (dwork Q a g) := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast ha.pos
  have : Slope q (Q : ℝ)⁻¹ ((cartier (R := K) Q a).compLeft ι) := by
    refine ⟨inv_pos.2 hQ, ?_⟩
    filter_upwards [rescale (inv_pos.2 hQ) h.within_cartier] with ε ⟨C, hC⟩
    exact ⟨C, fun b f h i => by simpa [hQ.ne'] using hC a ha b _ (h i)⟩
  exact one_mul (Q : ℝ)⁻¹ ▸ this.mul (slope_vecMul h.toUnital hg)

end PCurvatureTheory.Trace.Nuclear
