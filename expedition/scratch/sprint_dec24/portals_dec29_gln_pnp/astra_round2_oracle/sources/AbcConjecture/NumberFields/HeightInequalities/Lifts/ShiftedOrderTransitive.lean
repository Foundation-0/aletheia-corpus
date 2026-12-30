import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut AbcFoundations.JetTheory.ShiftOrder HCone

private theorem boxplus_assoc_of_free {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y) {A D : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ}
    {z : W.M.F} (hz : Fix Z z) (t : Free A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.fix t.unifA).mono (funOf_fst A Z)
  have fz := hz.mono (funOf_snd A Z)
  have n := hy.inN D t.unifD
  have fy := hy.eqv.fix t.unifD
  exact ⟨by rw [(N_cancel_var t.indep_pair_shear n fy fx fz).2, box_comm (y D)],
    by rw [box_comm (x A), (N_cancel_var t.indep_pair_shear n fy fz fx).2]⟩

private theorem move_left {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y) {A D : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ}
    {z : W.M.F} {a : ℝ} (hz : Fix Z z) (h : LeUpToDist a x y) (t : Free A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(boxplus_assoc_of_free hx hy hz (t.left Prod.fst)).1, (boxplus_assoc_of_free hx hy hz t).1]
  exact (dist_box_left _ _ _).trans (h _ _ t.unif)

private theorem move_right {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y) {A D : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : Fix Z z) (h : LeShift b y Z f z) (t : Free A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(boxplus_assoc_of_free hx hy hz (t.right f)).2, (boxplus_assoc_of_free hx hy hz t).2]
  exact (dist_box_left _ _ _).trans (h _ t.unifD t.indD)

theorem leShiftTrans : LeShiftTrans := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := exists_free hE hi
  have regroup : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : Fix (pair E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.fix (shift hE hi f).1).mono (funOf_comp (fun q : Γ × Δ => q.1 + f q.2) (pair E Z))
  have fz := hz.mono (funOf_snd E Z)
  rw [← (N_cancel_var t.indep_pair_shear (hy.inN D t.unifD) (hy.eqv.fix t.unifD) ((cone_fix _).1.box _ f₁ _ fz)
    ((cone_fix _).1.box _ ((hx.fix hE).mono (funOf_fst E Z)) _ fz)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    move_left hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    move_right hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    move_left hx hy hz h (t.right f)
  have s₄ := move_right hx hy hz h' t (x := x) (A := E)
  rw [regroup] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end AbcNumberFields.E.LiftsP
