import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

variable {A : Host}

private theorem subobjectWithBarsWire_bot₂ : subobjectWithBarsWire (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.bar_unit ℓ ⊥).trans (A.pl ℓ).bar_bot)

private theorem subobjectWithBarsWire_mono₂ : Monotone (subobjectWithBarsWire : A.M.Sub Unit → SubobjectWithReductionsWire A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.bar ℓ).mono h⟩

private theorem wire_index_subobjectWithBars₂ (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (subobjectWithBarsWire S).index ℓ = 0 :=
  (A.pl ℓ).T.rel_of_le le_rfl

private theorem wire_ranged_subobjectWithBars₂ {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : Merge.IsBoundedRangeChain r Y) :
    Merge.IsBoundedRangeChain r fun j => subobjectWithBarsWire (Y j) :=
  ⟨subobjectWithBarsWire_mono₂.comp_antitone hY.anti, fun j => subobjectWithBarsWire_mono₂ (hY.top j), fun j hj => by rw [hY.bot j hj, subobjectWithBarsWire_bot₂]⟩

private theorem mergedSubobjectWire_fst₂ {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (mergedSubobjectWire r Y Z i).1 = Merge.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : SubobjectWithReductionsWire A => a.1) (fun _ _ => rfl) rfl

theorem networkSum_of (good : GoodComparator) : NetworkSum := by
  intro A r Y Z hY hZ q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨hin, hcmp⟩ := good A
  have key := Merge.sum_le_sum_conv (wire_ranged_subobjectWithBars₂ hY) (wire_ranged_subobjectWithBars₂ hZ) hq (congrArg subobjectWithBarsWire h0) SubobjectWithReductionsWire.Good
    (fun j => ⟨hin _ (h j).1, hin _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (SubobjectWithReductionsWire.index a ℓ).toReal)
    (by rw [← subobjectWithBarsWire_bot₂]; simp only [wire_index_subobjectWithBars₂]; simpa [subobjectWithBarsWire] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [wire_index_subobjectWithBars₂, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← mergedSubobjectWire_fst₂]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [mergedSubobjectWire, subobjectWithBarsWire] at this ⊢; linarith)

end AbcNumberFields.DegreeFree.Laws.TwistB
