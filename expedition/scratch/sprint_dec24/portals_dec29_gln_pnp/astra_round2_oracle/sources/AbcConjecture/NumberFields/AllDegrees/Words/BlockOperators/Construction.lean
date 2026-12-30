import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree HCone

theorem blockOperatorsOf : BlockOperatorsOf := by
  intro hPlane hJoint hTorsionTowerFrameStatement hTruncatedSeriesSplitting hMoved p _ _ W n ζ ξ κ l ι _ _ dep E s hp hdep hC hE
  have hj : ∀ β : WittPolynomials.Var dep, blockOrder₂ dep β < n := fun β => lt_of_lt_of_le β.2 (hdep β.1.1)
  obtain ⟨b, hb⟩ := hC.action (blockOrder₂ dep) hj E hE
  let d : Dat ζ κ (blockOrder₂ dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WittPolynomials.Var dep => hPlane p (b.X β) (b.lg β) hp
  let tw : (ι → Witt p) → ι → Witt p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WittPolynomials.Var dep × s => hb q.1 (tw q.2.1 q.1.1.1)
  obtain ⟨C, hCb⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (hCb ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (hCb ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WittPolynomials.Var dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hD₁ hD₂
  choose u hu using hD₁
  let u' : ∀ β, WittVectorAction (d.lw β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := hJoint p W n ζ κ (blockOrder₂ dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hTruncatedSeriesSplitting p W n ζ ξ κ dep E (tw y) hj hC.jets hE (hTorsionTowerFrameStatement p dep (tw y))
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, Shifts ((u' β).U (x β)).1 (d.lw β 0).up
      (ξ E (lineRow β (tw y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (near_unit_iff.1 (hD₂ ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hpD.le)
  have hmv := hMoved p W n ζ κ (blockOrder₂ dep) E d D _ u' x _ (contCone ξ E (tw y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WittPolynomials.Var dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := hmv.mono hcard a
  rw [hw x]
  simp only [atomValue, mul_one]
  exact key

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
