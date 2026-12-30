module

public import AbcConjecture.Foundations.Tiling.WeightedTensor

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling.EndAlg

variable {C R A B : Type}

theorem tag_neg_neg (a : Tag C) : a.neg.neg = a := by simp [Tag.neg]

theorem flip_flip_N (r : HeightedRankFunction C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.flip.flip.N b a m = r.N b a m := by
  rw [TwoSided.flip_N, TwoSided.flip_N, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact tag_neg_neg _

theorem belowC_flip {r : HeightedRankFunction C R} {τ t₀ : R} (h : r.BelowR τ t₀) : r.flip.BelowC τ t₀ := by
  intro ι κ _ _ b a m c
  rw [TwoSided.flip_N, TwoSided.flip_N]
  convert h (Tag.neg ∘ a) (Tag.neg ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem flip_up (e : End A) (c : ℝ) : (e.up c).flip = e.flip.up c := rfl

theorem scale_up (e : End A) (c t : ℝ) : (e.up c).scale t = (e.scale t).up (t * c) := by
  simp only [End.up, End.scale, mul_add]
  rfl

theorem scale_scale (e : End A) (s t : ℝ) : (e.scale s).scale t = e.scale (t * s) := by
  simp only [End.scale, smul_smul, mul_assoc]

theorem scale_mul (e : End A) (f : End B) (t : ℝ) : (e.mul f).scale t = (e.scale t).mul (f.scale t) := by
  simp only [End.scale, End.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem up_mul_up (e : End A) (f : End B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [End.up, End.mul]
  congr 1
  ring

end AbcFoundations.Tiling.EndAlg
