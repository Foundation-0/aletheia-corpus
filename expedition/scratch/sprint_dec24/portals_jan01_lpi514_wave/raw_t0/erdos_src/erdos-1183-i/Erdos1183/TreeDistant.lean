import Erdos1183.TreeRemote

/-! A single group alternative for all defining weights greater than
Q times the active window. The exponent k is the floor of the binary
logarithm of the exact incoming ideal count. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {b Q h g p s n k A T u v r j : ℕ}

structure Report (wt : α → ℕ) (Q h b n k r j : ℕ) : Prop where
  base : ∃ e a, Line wt Q h b (k-cubeLoss r j) n e a (k-(r+j+2))
  final : (∃ e a, Line wt Q h b (k-cubeLoss r j) n e a (k-3)) ∨
    Pair wt Q h b (k-cubeLoss r j) n k

theorem room (hr : 2*b + cubeLoss r j ≤ k) (hs : k ≤ s + cubeLoss r j)
    (hk : k ≤ A+(r+j+2)) :
    5 ≤ k ∧ 2*b ≤ k-cubeLoss r j ∧ k-cubeLoss r j ≤ s ∧
    10*(r+(5+j)) ≤ A ∧ k-slack r j ≤ A+1-10*(r+(5+j)) ∧
    k-4 ≤ k-slack r j + slack r j ∧
    (k-cubeLoss r j)+(slack r j+1)*slack r j ≤ k-slack r j := by
  have hh : slack r j = 12*(r+j+8) := rfl
  unfold cubeLoss at *
  omega

theorem Batch.report (H : Batch wt Q h b g p s k) (C : Cost wt Q h b g T)
    (hr : 2*b + cubeLoss (localCost Q g T) (bits g p) ≤ k)
    (hs : k ≤ s + cubeLoss (localCost Q g T) (bits g p))
    (hm : (ideals α).card ≤ 4*(remote wt Q h b s n).card) :
    Report wt Q h b n k (localCost Q g T) (bits g p) := by
  have hn : (remote wt Q h b s n).Nonempty :=
    card_pos.mp (by have := H.lower;have := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := k);omega)
  obtain ⟨A,hp⟩ := H.toLimits.primary hn
  have hk := hp.lower_bound H C hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := room hr hs hk
  obtain ⟨e,a,hl⟩ := primary_line H hp h₃
  refine ⟨⟨e,a,hl.row_le (by omega)⟩,?_⟩
  by_cases ha : k-3 ≤ A
  · exact .inl ⟨e,a,hl.row_le ha⟩
  let D := keep wt Q h b s (fun d => Q*n < d)
  have hd : D.card ≤ 2^bits g p := (card_filter_le _ _).trans (H.toLimits.count _)
  have he : ∀ z ∈ D, ∀ e, Terminal.Step z.1 Q e → n < e :=
    fun _ hz _ he => he.above H.qpos (mem_rows.mp (mem_keep.mp hz).1).2
  have hh := group_alternative (F := remote wt Q h b s n)
    D Prod.fst (members wt Q h b) (n < ·) (fun _ hi => mem_group.mp hi)
    hd (fun z hz => hp.estimate H.toLimits C hz) he h₄ h₅ H.pos
    (fun _ h => (Nat.zero_le n).trans_lt h)
    (enough h₁ (lt_of_not_ge ha) (H.lower.trans hm)) h₆ h₇
  rcases hh with hx|hx
  · exact .inr (pair H.compat h₂ H.upper hx)
  · have hl := long_line H.compat h₂ hx
    rw [show k-4+1 = k-3 by omega] at hl
    exact .inl hl

theorem retained_room (k g p r : ℕ) :
    k ≤ retained k g p + cubeLoss r (bits (g+2) p) := by
  have h₁ : g+2 ≤ bits (g+2) p := Nat.le_add_right _ _
  have h₂ : slack r (bits (g+2) p) = 12*(r+bits (g+2) p+8) := rfl
  unfold retained expense cubeLoss
  omega

end Erdos1183.Tree.Incoming
