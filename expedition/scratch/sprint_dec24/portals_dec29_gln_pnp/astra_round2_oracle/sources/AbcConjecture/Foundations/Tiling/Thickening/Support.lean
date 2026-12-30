module

public import AbcConjecture.Foundations.Tiling.Thickening.Defs
public import AbcConjecture.Foundations.Tiling.Thickening.LabelCommunicationCost

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev Supp (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def entry (T : (∀ v, X v) → ℚ) (x : Supp T) : ℚ := T x.1

def leg (T : (∀ v, X v) → ℚ) (v : V) : Setoid (Supp T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem nonempty_supp (hT : T ≠ 0) : Nonempty (Supp T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem entry_ne_zero (hT : T ≠ 0) : entry T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem eq_of_leg {x x' : Supp T} (h : ∀ v, leg T v x x') : x = x' := Subtype.ext (funext h)

private theorem hold_entry {P : Type} [Fintype P] (π : P → V) :
    (hold (entry T) fun p x => x.1 (π p)) = hold T fun p x => x (π p) := by
  classical
  funext z
  rw [hold, hold, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem val_eq_setoidValue_entry_leg [Nonempty V] (y : V → E2) : G.val (at' T y) = setoidFamilyValue G (entry T) y (leg T) := by
  have h : (hold T fun v x => x v) = T := funext fun z => by
    rw [hold, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← hold_entry fun v => v, val_hold_eq_setoidValue_ker]
  rfl

theorem val_thicken_eq_setoidValue [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → E2) :
    G.val (at' (thicken T A) y) = setoidFamilyValue G (entry T) y fun p => leg T p.1 := by
  have h : thicken T A = hold T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => ite_iff Iff.rfl
  rw [h, ← hold_entry Prod.fst, val_hold_eq_setoidValue_ker]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem legLog_eq_bits (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : legLog T v = bits (leg T v) := by
  classical
  rw [legLog, bits, leg, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def suppAction (h : ChainTile T ξ Y Γ ρ) : MulAction Γ (Supp T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem leg_o_le (h : ChainTile T ξ Y Γ ρ) (e : E) : leg T (.inl false) ≤ leg T (.inr e) :=
  fun x x' hx => h.reads x.1 x'.1 x.2 x'.2 hx e

theorem leg_chain (h : ChainTile T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : leg T (.inr e) ≤ leg T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem entry_smul (h : ChainTile T ξ Y Γ ρ) (g : Γ) (x : Supp T) :
    letI := suppAction h; entry T (g • x) = entry T x := h.inv g x.1

theorem invar_leg (h : ChainTile T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := suppAction h; Invar Γ (leg T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem trans_leg (h : ChainTile T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := suppAction h; Trans Γ (leg T v) := by
  let := suppAction h
  have end' : ∀ s, Trans Γ (leg T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (leg_o_le h e)]

end chain

end AbcFoundations.Tiling.Thickening
