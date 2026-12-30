module

public import AbcConjecture.Foundations.Tiling.HolderBound.Defs
import AbcConjecture.Foundations.Tiling.HolderBound.Real
import AbcConjecture.Foundations.Tiling.HolderBound.Segment
import AbcConjecture.Foundations.Tiling.HolderBound.StepIncrement

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.HolderBound
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_place (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → E2) :
    Continuous fun q => F.val (at' S (place₁ q y)) :=
  continuousOn_univ.1 ((convexOn_place F S y).continuousOn isOpen_univ)

private theorem lineMap_mem_segment (o b : E2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem holder_adds (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : Moves G T u c)
    (y : V → E2) (b : E2) :
    F.val (at' T y) + (F.g (place₁ b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (at' (withHolder T u c) (place₁ b y)) := by
  let pt : ℝ → E2 := AffineMap.lineMap (y u) b
  have hpt : Continuous pt := AffineMap.lineMap_continuous
  have total := of_steps (𝔲 := fun t => F.val (at' (withHolder T u c) (place₁ (pt t) y)))
    (h := fun t => F.g (place₁ (pt t) y) * Real.log (Fintype.card I)) ((continuous_place F _ y).comp hpt)
    ((((continuous_place F _ y).comp hpt).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine step F hG h0 (lineMap_mem_segment _ _ (by linarith) (by linarith) (by linarith))
        (lineMap_mem_segment _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (place₁ (y u) y) = F.g y := F.g_congr <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have leg := le_withHolder_self T u c F.toPFun y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end AbcFoundations.Tiling.HolderBound
