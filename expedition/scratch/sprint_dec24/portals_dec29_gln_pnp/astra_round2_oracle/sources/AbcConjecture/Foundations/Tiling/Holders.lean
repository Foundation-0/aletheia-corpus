module

public import AbcConjecture.Foundations.Tiling.Hull
public import AbcConjecture.Foundations.Tiling.Cuts
import AbcConjecture.Foundations.Tiling.PatternTensors.Limit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

theorem exists_framed (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : HeightedRankFunction (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), Framed r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (pencil 1 (fun k => (registerEnd (n j) j (b k).c).up (-(b k).h))
          (fun i => (registerEnd (n j) j (a i).c).up (a i).h) m).ex F 1) hy
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (hy : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hshrink : Shrinks (hy : Filter ℕ) (PatternTensors.signedFrameEnd n e) := fun ξ => (PatternTensors.shrinks_signedFrameEnd n e ξ).mono_left hhy
  have hpair := fun ξ ζ => (PatternTensors.tendsto_pair_signedFrameEnd F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := exists_isRk F hy one_pos (PatternTensors.signedFrameEnd n e) (PatternTensors.signedFrameEnd n e) hshrink hshrink
    fun ξ ζ => ⟨_, (hpair ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ ξ' β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.one F ξ ζ) (hpair ξ ζ)⟩,
    fun b a m hb ha => PatternTensors.tendsto_frameEnd_rank F he hn hhy hr b a m hb ha⟩
  · refine PatternTensors.convex_of_isRk F n e hr m hθ (fun _ => PatternTensors.between_self θ _) ?_
    rintro (_ | i)
    exacts [rfl, PatternTensors.between_self θ _]
  · refine PatternTensors.convex_of_isRk F n e hr m hθ ?_ fun _ => PatternTensors.between_self θ _
    rintro (_ | k)
    exacts [rfl, PatternTensors.between_self θ _]

end AbcFoundations.Tiling
