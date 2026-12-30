module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Layout.CellValue
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Layout.Strands

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma sum_retract {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → WeightRing) :
    ∑ b, ind (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [ind_neg fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, ind_pos rfl, one_mul]

namespace SlotAssignment
variable {𝓛 : CellLayout} {p : SlotAssignment 𝓛} {w : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) → BitWord (𝓛.l + 1)}

lemma endF_eq (s : F) (γ : 𝓛.IndexBitsAndBus) (sg : 𝓛.StrandState) :
    p.endMover s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = ind (sg = p.put w s) *
      ind (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.placedBit w (Fin.cons s j) (g, .inr r)) := by
  rw [endMover, ind_mul]
  refine ind_congr ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : Bits 𝓛.T → 𝓛.Bus × Bits (𝓛.l + 1) → F) (t : Bits 𝓛.T × Fin 𝓛.Rt) : BitWord (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma bus_eq_up_to_tags (κ : Bits 𝓛.T → Fin 𝓛.k₀ → F) (β : Bits 𝓛.T → 𝓛.Bus × Bits (𝓛.l + 1) → F) :
    p.busRemainderWeight (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (ind (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.placedBit w (Fin.cons 0 j) (g, .inr r)) *
        ind (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.placedBit w (Fin.cons 1 j) (g, .inr r))) =
    ind (β = p.auxiliaryFunction₃ w (tags β)) * ind (∀ t, p.cellOf (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [busRemainderWeight, ind_mul, ind_mul, ind_mul]
  refine ind_congr ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma prod_cells (hp : p.IsBalancedSlotAssignment) (hψ : p.Placed) (E : (𝓛.WindowVariable → F) → WeightRing) {y : Bits 𝓛.T × Fin 𝓛.Rt → BitWord (𝓛.l + 1)}
    {γ : 𝓛.IndexBitsAndBus} (hγ : ∀ g k, γ g (.inr k) = p.auxiliaryFunction₃ w y g k) :
    ∏ c, 𝓛.cell (allW E) (p.cv c (γ, (𝓛.cutAt c (p.put w 0)).1, (𝓛.cutAt c (p.put w 1)).1)) =
      ∏ j, E (p.win w y j) := by
  simp only [cell_eq hp hψ hγ, allW, Fintype.prod_prod_type]
  exact prod_comm

lemma sum_bus_strands_eq_val (hp : p.IsBalancedSlotAssignment) (hψ : p.Placed) (E : (𝓛.WindowVariable → F) → WeightRing) (κ : Bits 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : Bits 𝓛.T → 𝓛.Bus × Bits (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.StrandState,
      p.busRemainderWeight (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.endMover 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.endMover 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.cell (allW E) (p.cv c (fun g => Sum.elim (κ g) (β g),
            (𝓛.cutAt c (sg c.castSucc)).1, (𝓛.cutAt c (sg c.succ)).1)) *
          ind ((𝓛.cutAt c (sg c.castSucc)).2 = (𝓛.cutAt c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_retract (p.auxiliaryFunction₃ w) tags (fun _ => rfl) fun y =>
    ind (∀ t, p.cellOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.win w y j))
  have hline := 𝓛.line_id (p.put w 0) (p.put w 1) fun c a b =>
    𝓛.cell (allW E) (p.cv c (fun g => Sum.elim (κ g) (β g), a, b))
  have hcells : ind (β = p.auxiliaryFunction₃ w (tags β)) * ∏ j, E (p.win w (tags β) j) = ind (β = p.auxiliaryFunction₃ w (tags β)) *
      ∏ c, 𝓛.cell (allW E) (p.cv c (fun g => Sum.elim (κ g) (β g),
        (𝓛.cutAt c (p.put w 0)).1, (𝓛.cutAt c (p.put w 1)).1)) := by
    by_cases h : β = p.auxiliaryFunction₃ w (tags β)
    · rw [prod_cells hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [ind_neg h, zero_mul, zero_mul]
  rw [mul_left_comm, hcells, ← mul_assoc, mul_comm (ind _) (ind _), ← bus_eq_up_to_tags κ β, ← hline, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [endF_eq, Sum.elim_inr]
  ring
end SlotAssignment

end
end AbcFoundations.Diagonal
