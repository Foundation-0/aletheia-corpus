import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem exists_base_false (hR : RungLaws K dep τ) (β : Blk dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rr K τ (G.Blk.l β) = (i : ℕ) + 1 ∧ base K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.Blk.l β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.effectiveRungBounds (G.Blk.l β)).2.1
  unfold rr at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem base_true (β : Blk dep) : base K dep τ (β, true) = .inr (β, true) := rfl

theorem bottomShear_apply_inl (y : ι → ℤ) (v : EffectiveVariableIndex K dep → ℤ) (x : EffectiveUpperChainIndex K dep) : shW K dep y v (.inl x) = v (.inl x) := by
  simp [shW, shA]

theorem bottomShear_apply_inr_false (y : ι → ℤ) (v : EffectiveVariableIndex K dep → ℤ) (β : Blk dep) :
    shW K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.Blk.l β) * v (.inr (β, true)) := by
  simp [shW, shA]

theorem topShear_comp_base (hR : RungLaws K dep τ) (z : ι → ℤ) (v : EffectiveVariableIndex K dep → ℤ) :
    shT K dep τ z v ∘ base K dep τ = G.fr dep z (v ∘ base K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : Blk dep, base K dep τ (b, false) = base K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.base_inj h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, shT, shA, hinj, G.fr, smul_eq_mul]
    simp [base_true]
  · have hne : ∀ b : Blk dep, base K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := exists_base_false hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, shT, shA, G.fr, base_true]
    simp [hne]

theorem ladder_shear_comp_base (hR : RungLaws K dep τ) (u : ℤ) (y : ι → ℤ) (v : EffectiveVariableIndex K dep → ℤ) :
    effectiveChainPartialSum K dep τ u (shW K dep y v) ∘ base K dep τ =
      G.fr dep (fun l => y l * u ^ rr K τ l) (effectiveChainPartialSum K dep τ u v ∘ base K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hrr, hb⟩ := exists_base_false hR β
    simp only [Function.comp_apply, G.fr, smul_eq_mul, hb, base_true, effectiveChainPartialSum, hrr, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', rung, bottomShear_apply_inl, bottomShear_apply_inr_false, Nat.sub_zero]
    ring
  · simp [base_true, effectiveChainPartialSum, shW, shA, G.fr]

theorem exists_chainSum_base_false_eq (hR : RungLaws K dep τ) (u : ℤ) (β : Blk dep) :
    ∃ f : (EffectiveUpperChainIndex K dep → ℤ) → ℤ, ∀ v, effectiveChainPartialSum K dep τ u v (base K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rr K τ (G.Blk.l β) * v (.inr (β, false)) := by
  obtain ⟨i, hrr, hb⟩ := exists_base_false hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, effectiveChainPartialSum, hrr, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', rung, Nat.sub_zero, Function.comp_apply]

theorem shearFactsOf : ShearFactsOf := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : RungLaws K dep τ := hR K dep τ hN hS
  exact ⟨topShear_comp_base h, bottomShear_apply_inl, ladder_shear_comp_base h, exists_chainSum_base_false_eq h⟩

end AbcNumberFields.E.Scale
