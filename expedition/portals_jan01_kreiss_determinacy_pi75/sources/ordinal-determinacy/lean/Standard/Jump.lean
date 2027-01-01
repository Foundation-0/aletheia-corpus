import Standard.Tags

namespace UniversalDet.Standard.Space
noncomputable section
open ZFSet Limit Order
variable {Ω : Cardinal.{0}} {a b c η ζ κ : Ord} {j : Z → Z} {S : Z → Prop} {F : Ord → Ord}
    (r : Space Ω F a b η)
include r

theorem escape (e : Embeds (entry S F a η) (entry S F c ζ) j)
    (kb : κ < b) (u : MovesPast j κ κ) (big : Ordinal.omega0 < κ) :
    F κ < up j κ := by
  have p : RankMap η ζ j := pure_map e
  have first := u.2
  rw [p.image (kb.trans r.room),Ordinal.toZFSet_mem_toZFSet_iff] at first
  by_contra! small
  let f : ℕ → Ord := Nat.rec κ (fun _ x => up j x)
  have step (n : ℕ) : f n < b ∧ f n < f (n+1) ∧ f (n+1) ≤ F (f n) := by
    induction n with
    | zero => exact ⟨kb,first,small⟩
    | succ n ih =>
      obtain ⟨t,h,k⟩ := ih
      have l := r.closed _ t
      refine ⟨k.trans_lt l,p.strict h ((k.trans_lt l).trans r.room),?_⟩
      change up j (f (n+1)) ≤ F (up j (f n))
      rw [← r.transport e t]
      exact k.eq_or_lt.elim (fun eq => le_of_eq (congrArg _ eq))
        (fun lt => (p.strict lt (l.trans r.room)).le)
  have hf (n : ℕ) := (step n).1
  have h := stream_mem r.lim r.high r.room hf
  have t := p.seq (isTransitive_vonNeumann _) (isTransitive_vonNeumann _) u big
    (ord_mem (r.high.trans r.room)) (fun n => (f n).toZFSet)
    (fun n => ord_mem ((hf n).trans r.room)) h
  have eq : j (stream f) = stream (later f) := t.trans
    (congrArg seqZ (funext fun n => p.image ((hf n).trans r.room)))
  have same := r.read e 3 h
  rw [eq,stream_colour,stream_colour] at same
  exact no_shift (strictMono_nat_of_lt_succ fun n => (step n).2.1) same

theorem jump (e : Embeds (entry S F a η) (entry S F c ζ) j)
    (ne : a ≠ c) (top : ζ < Ω.ord) :
    ∃ κ < Ω.ord, κ.card.ord = κ ∧ ∃ t < Ω.ord, ∃ q : Z → Z,
      Elementary S (vonNeumann (F κ)) (vonNeumann t) q ∧ MovesPast q κ (F κ) := by
  have p : RankMap η ζ j := pure_map e
  have moved : j a.toZFSet ≠ a.toZFSet := by
    rw [r.identify e]
    exact fun eq => ne (Ordinal.toZFSet_injective eq.symm)
  obtain ⟨κ,ha,big,u⟩ := p.first_moved (r.high.trans r.room) (r.index.trans r.room) moved
  have h := ha.trans_lt r.index
  have k := h.trans r.room
  have t := r.closed κ h
  exact ⟨κ,k.trans r.top,p.initial r.lim k u,_,
    (p.inside (t.trans r.room)).trans top,j,r.cut e t,u.1,
    by rw [p.image k]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (r.escape e h u big)⟩

end
end UniversalDet.Standard.Space
