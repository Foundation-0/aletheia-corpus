import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι]
  {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exists_base_false (hR : RungLaws K dep τ) (β : Blk dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rr K τ (G.Blk.l β) = (i : ℕ) + 1 ∧
      base K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.Blk.l β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.rungBounds (G.Blk.l β)).2.1
  unfold rr at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem ladder_top_rung_eq_sum_add_base_false (u : ℤ) (β : Blk dep) {i : Fin (K.Q ^ 13 + 1)}
    (hrr : rr K τ (G.Blk.l β) = (i : ℕ) + 1) (hb : base K dep τ (β, false) = .inl (β, i))
    (w : VariableIndex K dep → ℤ) :
    chainPartialSum K dep τ u w (base K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (rung K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, chainPartialSum, hrr, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [rung, Nat.sub_zero]

section Shears
variable [DecidableEq ι]

private theorem shearLowest_apply_inl (y : ι → K.C → ℤ) (v : VariableIndex K dep × K.C → ℤ) (x : UpperChainIndex K dep)
    (c : K.C) :
    shW K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [shW, shV]

private theorem shearLowest_apply_inr_false (y : ι → K.C → ℤ) (v : VariableIndex K dep × K.C → ℤ)
    (β : Blk dep) (c : K.C) :
    shW K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.Blk.l β) c * v (.inr (β, true), ∅) := by
  simp [shW, shV]

private theorem shearLowest_apply_inr_true (y : ι → K.C → ℤ) (v : VariableIndex K dep × K.C → ℤ)
    (β : Blk dep) (c : K.C) :
    shW K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [shW, shV]

private theorem shearTop_comp_base (hR : RungLaws K dep τ) (z : ι → K.C → ℤ)
    (v : VariableIndex K dep × K.C → ℤ) :
    shT K dep τ z v ∘ Prod.map (base K dep τ) id =
      frV K dep z (v ∘ Prod.map (base K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, shT, frV, shV, hR.base_inj.eq_iff]
  rfl

private theorem ladder_shear_comp_base (hR : RungLaws K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : VariableIndex K dep × K.C → ℤ) :
    each (chainPartialSum K dep τ u) (shW K dep y v) ∘ Prod.map (base K dep τ) id =
      frV K dep (fun l I => y l I * u ^ rr K τ l)
        (each (chainPartialSum K dep τ u) v ∘ Prod.map (base K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hrr, hb⟩ := exists_base_false hR β
    have hsum : ∀ β' : Blk dep, ((β', false) : BlockVariableName dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, each, frV, shV, hsum]
    rw [ladder_top_rung_eq_sum_add_base_false u β hrr hb, ladder_top_rung_eq_sum_add_base_false u β hrr hb]
    simp only [rung, shearLowest_apply_inl, shearLowest_apply_inr_false, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hrr]
    simp only [base, chainPartialSum]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, each, frV, shV, base, chainPartialSum, shearLowest_apply_inr_true]
    simp

end Shears

private theorem exists_chainPartialSum_base_false (hR : RungLaws K dep τ) (u : ℤ) (β : Blk dep) :
    ∃ f : (UpperChainIndex K dep → ℤ) → ℤ, ∀ v, chainPartialSum K dep τ u v (base K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rr K τ (G.Blk.l β) * v (.inr (β, false)) := by
  obtain ⟨i, hrr, hb⟩ := exists_base_false hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [ladder_top_rung_eq_sum_add_base_false u β hrr hb, hrr]
  rfl

theorem shearFactsOf : ShearFactsOf := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RungLaws K dep τ := hR K dep τ hN hS
  exact ⟨shearTop_comp_base h, fun y v x c => shearLowest_apply_inl y v x c, ladder_shear_comp_base h,
    exists_chainPartialSum_base_false h⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
