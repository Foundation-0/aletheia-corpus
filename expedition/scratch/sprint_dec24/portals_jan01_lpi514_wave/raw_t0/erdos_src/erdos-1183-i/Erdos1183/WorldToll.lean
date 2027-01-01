import Erdos1183.WorldMatch
import Erdos1183.WorldInk

/-! Charge ordinary reweighting per observed site and include all pruning charges. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B : ℕ} {α β : Type*} [Fintype α] {R : α → Record} {μ ν ρ : Law α} {c : ℝ}
variable {g : Near.Schedule.Slot}

theorem charge_anti (h : i ≤ t) : Levy.charge t ≤ Levy.charge i :=
  Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.pow_le_pow_right
    (show (0:ℕ) < 2 by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left 19 (rank_mono h))))))

def toll (J : ℕ) := (((2*J+1)^2 : ℕ):ℝ) * (3*Levy.charge J)

namespace Batch
variable (v : P.Batch J S L)
include v

theorem count (R : α → Record) :
    (P.task J S L R).slots.length ≤ (2*J+1)^2 := by
  have h : (P.task J S L R).slots.Pairwise Before := program_order _ _
  have hn : (P.task J S L R).slots.Nodup := h.imp (fun hh => Before.ne hh)
  have hm : (P.task J S L R).slots.toFinset ⊆ range (2*J+1) ×ˢ range (2*J+1) := by
    intro d hd
    obtain ⟨h₁,h₂,h₃⟩ := v.unpack (R := R) (List.mem_toFinset.mp hd)
    have hh := v.short
    have ht := group_le (show 0 < d.1 by have := v.high;omega)
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  simpa only [List.toFinset_card_of_nodup hn,card_product,card_range,sq] using card_le_card hm

theorem fee (hg : g ∈ (P.task J S L R).slots) :
    (∑ k, (P.task J S L R).fee g k) ≤ Levy.charge g.1 := by
  obtain ⟨hl,hu,hs⟩ := v.unpack hg
  exact (v.late _ (v.tested.trans_le hl)).1.total P.kit rfl v.region
    ((Nat.zero_lt_of_lt v.tested).trans_le v.room) (slab_mono hl) (v.exacted_le hl hu) hs

theorem price (hg : g ∈ (P.task J S L R).slots) (ht : T.Nonempty) :
    ((P.task J S L R).code μ).payment (fun _ => T.card) g ≤ 3 * Levy.charge J * T.card := by
  have h₁ := v.fee hg
  have h₂ := charge_anti (v.unpack hg).1
  have h₃ : (1:ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr ht
  change Levy.charge g.1 * T.card + 2*(∑ k, (P.task J S L R).fee g k) ≤ _
  have h₄ : 0 ≤ Levy.charge J := (Real.exp_pos _).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg T.card),
    mul_le_mul_of_nonneg_left h₃ h₄]

theorem payment (R : α → Record) (μ : Law α) (ht : T.Nonempty) :
    ((P.task J S L R).slots.map (((P.task J S L R).code μ).payment (fun _ => T.card))).sum
      ≤ toll J * T.card := by
  have hr : 0 ≤ Levy.charge J := (Real.exp_pos _).le
  rw [toll,mul_assoc]
  exact (Round.map_price _ _ (fun _ hg => v.price (μ := μ) hg ht)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (v.count R)) (by positivity))

end Batch
end World
end
end Erdos1183
