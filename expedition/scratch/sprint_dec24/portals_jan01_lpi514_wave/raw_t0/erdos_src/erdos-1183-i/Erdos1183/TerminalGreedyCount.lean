import Erdos1183.TerminalGreedy

/-! Lower bound for pruned moments, with no independence assumptions
and no restriction on the type of the observed keys. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical
noncomputable section

variable {α β : Type*} {V : Finset α} {L : α → Finset β} {r q : ℕ}

theorem records_succ (L : α → Finset β) (V : Finset α) (q : ℕ) :
    ∑ t ∈ records L V q, (extensions L V t).card ≤ (records L V (q+1)).card := by
  rw [← card_sigma (σ := fun _ : Fin q → α => α)]
  let f : (Σ _ : Fin q → α, α) → Fin (q+1) → α := fun p => Fin.cons p.2 p.1
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨ht,hx⟩ := mem_sigma.mp hp
    exact cons_record ht hx
  rintro ⟨t,x⟩ _ ⟨u,y⟩ _ he
  have hx : x = y := by simpa [f] using congrFun he 0
  have ht : t = u := by
    funext i
    simpa [f] using congrFun he i.succ
  rw [ht,hx]

theorem records_lower
    (h : ∀ x ∈ V, (V.filter fun y => ¬ Disjoint (L y) (L x)).card ≤ r) (q : ℕ) :
    (V.card-q*r)^q ≤ (records L V q).card := by
  induction q with
  | zero =>
    rw [pow_zero]
    apply card_pos.mpr
    exact ⟨Fin.elim0,mem_records.mpr ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩⟩
  | succ q ih =>
    have hh : V.card-(q+1)*r ≤ V.card-q*r :=
      by rw [Nat.succ_mul]; omega
    rw [pow_succ]
    refine (Nat.mul_le_mul ((Nat.pow_le_pow_left hh q).trans ih) hh).trans ?_
    refine le_trans ?_ (records_succ L V q)
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ ht => extensions_lower ht h

theorem records_mono {T : Finset α} (h : V ⊆ T) (L : α → Finset β) (q : ℕ) :
    records L V q ⊆ records L T q := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_records.mp ht
  exact mem_records.mpr ⟨fun i => h (h₁ i),h₂⟩

theorem records_filter (V : Finset α) (L : α → Finset β) (p : α → Prop) (q : ℕ) :
    records L (V.filter p) q = (records L V q).filter fun t => ∀ i, p (t i) := by
  ext t
  simp only [mem_records,mem_filter,forall_and]
  tauto

end
end Erdos1183.Terminal.Run
