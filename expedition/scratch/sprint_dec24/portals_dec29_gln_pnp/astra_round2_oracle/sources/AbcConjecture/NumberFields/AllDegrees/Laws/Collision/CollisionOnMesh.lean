import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace ColOnMesh
variable {A : Host} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem bar_inf (S S' : A.M.Sub Unit) : A.B.bar ℓ (S ⊓ S') = A.B.bar ℓ S ⊓ A.B.bar ℓ S' := by
  have h := A.B.bar_comap ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : intCastMatrix₂ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [PP.Sub.comap_one] using h

theorem bar_bot : A.B.bar ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.bar_unit, (A.pl ℓ).bar_bot]

theorem subobjectWithBarsWire_bot : subobjectWithBarsWire (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => bar_bot ℓ)

theorem subobjectWithBarsWire_mono : Monotone (subobjectWithBarsWire : A.M.Sub Unit → SubobjectWithReductionsWire A) := fun _ _ h => ⟨h, fun ℓ => (A.B.bar ℓ).mono h⟩

theorem ranged_subobjectWithBarsWire {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : Merge.IsBoundedRangeChain r Y) :
    Merge.IsBoundedRangeChain r fun j => subobjectWithBarsWire (Y j) :=
  ⟨subobjectWithBarsWire_mono.comp_antitone hY.anti, fun j => subobjectWithBarsWire_mono (hY.top j), fun j hj => by rw [hY.bot j hj, subobjectWithBarsWire_bot]⟩

theorem mergedSubobjectWire_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (mergedSubobjectWire r Y Z i).1 = Merge.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : SubobjectWithReductionsWire A => a.1) (fun _ _ => rfl) rfl

theorem mergedSubobjectWire_snd {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (mergedSubobjectWire r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.bar ℓ (Y j ⊓ Z (i - j)) := by
  simp only [bar_inf]
  exact Finset.apply_sup_eq_sup_comp (fun a : SubobjectWithReductionsWire A => a.2 ℓ) (fun _ _ => rfl) rfl

def colAt (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.B.bar ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.bar ℓ (y.step a ⊓ z.step (c - a)))

theorem col_eq (y z : A.M.F) : A.B.col ℓ y z = ∫ c, (colAt ℓ y z c).toReal := rfl

theorem colAt_mesh (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R) (c : ℝ) : colAt ℓ y z c =
    (mergedSubobjectWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [colAt, SubobjectWithReductionsWire.index, mergedSubobjectWire_fst, ← hy.box_step_ceil hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.rel_anti_right _ (Finset.sup_le fun a _ => ?_))
  · simp only [mergedSubobjectWire_snd, Finset.sup_image, Function.comp_def, hz.step_sub hδ, le_refl]
  · refine ((A.B.bar ℓ).mono (hy.corner_le hδ c a)).trans ?_
    rw [hz.step_sub hδ, bar_inf]
    exact (Merge.le_conv (ranged_subobjectWithBarsWire (hy.ranged hδ le_rfl).1) (ranged_subobjectWithBarsWire (hz.ranged hδ le_rfl).1).anti _ _).2 ℓ

end ColOnMesh

open ColOnMesh in
theorem colOnMesh : ColOnMesh := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.ranged hδ le_rfl
  obtain ⟨hZ, hz'⟩ := hz.ranged hδ le_rfl
  simp only [col_eq, colAt_mesh ℓ hδ hy hz]
  refine integral_comp_ceil hδ (fun i => ((mergedSubobjectWire _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((Merge.le_conv (ranged_subobjectWithBarsWire hY) (ranged_subobjectWithBarsWire hZ).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.bar ℓ).mono (le_top.trans hy'.ge))
      ((A.B.bar ℓ).mono (le_top.trans (hz'.ge.trans (hZ.anti (by omega)))))
  · rw [mergedSubobjectWire_fst, Merge.conv_eq_bot hZ (not_le.1 h), bar_bot]
    exact bot_le

end AbcNumberFields.DegreeFree.Laws.TwistB
