import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E (IVar)
open AbcNumberFields.G (Blk BlockVariableName)

namespace LadderMove

variable {A : Host} {n : ℕ} {ι : Type}

theorem each_comp {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    each (C := C) (ψ ∘ φ) = each ψ ∘ each φ := rfl

theorem each_id {σ C : Type} : each (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : Ctx A n) (dep : ι → ℕ)

def partialLadder (u : ℤ) (c : Blk dep → ℕ) (v : VariableIndex K dep → ℤ) : VariableIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (rung K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem partialLadder_zero (u : ℤ) : partialLadder K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [partialLadder]
  | inr x => rfl

theorem partialLadder_topIndex_eq_chainPartialSum (τ : ι → ℝ≥0) (u : ℤ) :
    partialLadder K dep u (fun β => rr K τ (G.Blk.l β)) = chainPartialSum K dep τ u := by
  funext v x
  cases x <;> rfl

theorem chainVariable_succ_eq_inl (β : Blk dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    rung K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem partialLadder_apply_chainVariable (u : ℤ) (c : Blk dep → ℕ) (v : VariableIndex K dep → ℤ)
    (β : Blk dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    partialLadder K dep u c v (rung K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (rung K dep β k) := by
  cases i with
  | zero => simp [partialLadder, rung]
  | succ j =>
    rw [chainVariable_succ_eq_inl β (by omega)]
    simp only [partialLadder]
    simp only [hi, ↓reduceIte]

theorem partialLadder_add_single [DecidableEq ι] (u : ℤ) (c : Blk dep → ℕ) (β : Blk dep)
    (hc : c β < K.Q ^ 13 + 1) :
    partialLadder K dep u (c + Pi.single β 1) =
      addTo (rung K dep β (c β + 1)) (rung K dep β (c β)) u ∘ partialLadder K dep u c := by
  funext v x
  have hr := chainVariable_succ_eq_inl (K := K) β hc
  simp only [Function.comp_apply, addTo]
  by_cases hx : x = rung K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, partialLadder_apply_chainVariable u c v β le_rfl hc.le, hr]
    simp only [partialLadder, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcond : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : Blk dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hne : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [partialLadder]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hcond.mpr h1, ↓reduceIte]
      · have h2 := mt hcond.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem mv_partialLadder [Fintype ι] [DecidableEq ι] (hyp438 : MovesCompose) {K : Ctx A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (laws : RungLaws K dep τ) {q : Nat.Primes}
    (Z : VariableIndex K dep × K.C → IVar) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZ : ∀ α, Loc (Z α))
    (hstep : ∀ (β : Blk dep) (i : ℕ), i + 1 ≤ rr K τ (G.Blk.l β) →
      IsCarriedByMove Z pt (each (addTo (rung K dep β (i + 1)) (rung K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : Blk dep → ℕ), (∀ β, c β ≤ rr K τ (G.Blk.l β)) → ∑ β, c β = N →
      IsCarriedByMove Z pt (each (partialLadder K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hid, -, hcomp, -⟩ := hyp438 Z pt hZ
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [partialLadder_zero, each_id] using hid
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hsum₀ : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hle₀ : ∀ β', c₀ β' ≤ rr K τ (G.Blk.l β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hc₀β : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rr K τ (G.Blk.l β) := hc₀β ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (laws.rungBounds (G.Blk.l β)).2.1
      omega
    have hmv := hcomp _ _ _ _ _ _ (ih c₀ hle₀ hsum₀) (hstep β (c₀ β) htop)
    rw [← each_comp, ← partialLadder_add_single u c₀ β hQ, ← hsplit] at hmv
    convert hmv using 1 <;> push_cast <;> ring

end LadderMove

open LadderMove in
theorem ladderMoveOf : LadderMoveOf := by
  intro hrung hyp438 A n ι _ _ K dep τ hnums hshape q Z pt u p δ hZ hp hδ hstep
  have laws := hrung K dep τ hnums hshape
  obtain ⟨-, hmono, -, -⟩ := hyp438 Z pt hZ
  have hN : ∑ β : Blk dep, rr K τ (G.Blk.l β) ≤ K.Q ^ 15 :=
    calc ∑ β : Blk dep, rr K τ (G.Blk.l β) ≤ ∑ _β : Blk dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (laws.rungBounds _).2.1
      _ = Fintype.card (UpperChainIndex K dep) := by simp [UpperChainIndex, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := laws.card.2.1
  have hN' : ((∑ β : Blk dep, rr K τ (G.Blk.l β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have hmv := mv_partialLadder hyp438 laws Z pt u hZ (fun β i hi => hstep β i hi) _
    (fun β => rr K τ (G.Blk.l β)) (fun _ => le_rfl) rfl
  rw [partialLadder_topIndex_eq_chainPartialSum] at hmv
  exact hmono _ _ _ _ _ hmv (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end AbcNumberFields.DegreeFree.Layer.Bounded
