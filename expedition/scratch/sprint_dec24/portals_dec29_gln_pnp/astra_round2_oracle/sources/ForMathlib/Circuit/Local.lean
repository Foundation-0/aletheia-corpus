import ForMathlib.Circuit.Logic

open Fintype (card)

namespace Circuit

abbrev Node (k : ℕ) := Fin (2 ^ k)

variable {α β M : Type} [HasCode α] [HasCode β] [HasCode M] {ℓ : ℕ} {σ : GrowthScale} {k s w P : ℕ}

variable (ℓ σ s w P) in
def IsLocal (T : (Node k → α) → Node k → Prop) : Prop :=
  ∃ (W C : Type) (_ : HasCode W) (_ : Fintype C) (δ : C → Node k) (send : Node k × α → W)
    (test : Node k × α × (C → W) → Prop), size W ≤ w ∧ card C ≤ P ∧
    HasCircuitOfLevel ℓ σ s send ∧ HasCircuitOfLevel ℓ σ s test ∧
    T = fun x j => test (j, x j, fun c => send (j + δ c, x (j + δ c)))

theorem IsLocal.extend {T : (Node k → α) → Node k → Prop} (h : IsLocal ℓ σ s w P T) {t w' P'}
    {r : Node k × β → α} (hr : HasCircuitOfLevel ℓ σ t r) {m : β → M}
    (hm : HasCircuitOfLevel ℓ σ t m) {R : Node k × β × M × Prop → Prop}
    (hR : HasCircuitOfLevel ℓ σ t R) (hw : w + size M ≤ w') (d : Node k)
    (le : s ≤ t ∧ P + 1 ≤ P' ∧ P' ≤ σ t := by level) :
    IsLocal ℓ σ (t + 10) w' P' fun y j => R (j, y j, m (y (j + d)), T (fun i => r (i, y i)) j) := by
  obtain ⟨W, C, _, _, δ, send, test, short, words, sends, tests, rfl⟩ := h
  obtain ⟨level_le, more, few⟩ := le
  have card_le : card C ≤ σ t := by omega
  let δ' (c : Option C) := c.elim d δ
  let send' (z : Node k × β) := (send (z.1, r z), m z.2)
  let test' := fun ((j, y, got) : Node k × β × (Option C → W × M)) =>
    R (j, y, (got none).2, test (j, r (j, y), fun c => (got c).1))
  have short' : size (W × M) ≤ w' := by grw [size_prod, short, hw]
  have words' : card (Option C) ≤ P' := by grw [Fintype.card_option, words, more]
  have sends' : HasCircuitOfLevel ℓ σ (t + 10) send' := by first_order [sends, hr, hm]
  have hcircuitOfLevel : HasCircuitOfLevel ℓ σ (t + 10) test' := by first_order [tests, hr, hR]
  have verdict (y : Node k → β) (j) :
      let x (i) := r (i, y i)
      R (j, y j, m (y (j + d)), test (j, x j, fun c => send (j + δ c, x (j + δ c)))) =
        test' (j, y j, fun c => send' (j + δ' c, y (j + δ' c))) := rfl
  exact ⟨W × M, Option C, _, _, δ', send', test', short', words', sends', hcircuitOfLevel, funext₂ verdict⟩

end Circuit
