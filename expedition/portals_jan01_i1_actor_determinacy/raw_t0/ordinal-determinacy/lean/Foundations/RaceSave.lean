import Foundations.RaceAppend

/-! The finite cache remains functional and all the data of its
new record are obtained by the internal tables. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}

theorem State.old {c : State} {i : ℕ} (t : Round) (x q b : Z) (l : i < c.n) :
    (c.append t x q b).past i = c.past i := ite_eq_right l.ne

theorem State.last (c : State) (t : Round) (x q b : Z) :
    (c.append t x q b).past c.n = t.past c x := ite_eq_left rfl

theorem Advance.sound {c : State} {t : Round} {x q b : Z} (d : Advance M P X c t x q b) :
    Sound M P X (c.append t x q b) := by
  have h := d.pre.src
  have f : ∀ z, pair (natZ c.n) z ∉ c.cache := fun z i => (lt_irrefl _) (h.short _ z i)
  refine ⟨d.on,?_,?_,?_,?_⟩
  · intro a y z i k
    rcases mem_insert_iff.mp i with i|i <;> rcases mem_insert_iff.mp k with k|k
    · exact (pair_inj.mp (i.trans k.symm)).2
    · obtain ⟨rfl,_⟩ := pair_inj.mp i
      exact (f _ k).elim
    · obtain ⟨rfl,_⟩ := pair_inj.mp k
      exact (f _ i).elim
    exact h.unique i k
  · intro i y l
    rcases mem_insert_iff.mp l with j|j
    · rw [natZ_inj.mp (pair_inj.mp j).1]
      exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.short _ _ j)
  · intro i l
    rcases Nat.lt_succ_iff.mp l |>.eq_or_lt with rfl|v
    · rw [State.last]
      exact mem_insert _ _
    rw [State.old _ _ _ _ v]
    exact mem_insert_iff.mpr (.inr (h.save _ v))
  intro i l
  rcases Nat.lt_succ_iff.mp l |>.eq_or_lt with rfl|v
  · rw [State.last]; exact d.store
  rw [State.old _ _ _ _ v]
  exact d.preserve v

variable {d : Stream M P Λ} {c : Λ → State} {t : Λ → Round} {x q b : Λ → Z}

theorem Round.Read.past (r : Round.Read d c t) (e : Can d x) :
    Past.Read d (fun l => (t l).past (c l) (x l)) :=
  ⟨r.land,r.ans,r.bid,e,r.low,r.graph⟩

theorem State.Read.append (h : State.Read d c) (r : Round.Read d c t)
    (e : Can d x) (i : Can d q) (j : Can d b) :
    State.Read d (fun l => (c l).append (t l) (x l) (q l) (b l)) :=
  ⟨⟨r.frame.deck,r.frame.board,r.frame.ranks,i,j⟩,
    (h.count.add h.count).change (fun _ => (natZ_step _).symm),
    (h.count.pair (r.past e).code).add h.cache⟩

theorem State.Read.fromKey {d' : Stream M P Γ} (z : State.Read d c) (f : Γ → Λ)
    (e : Can d' (fun l => d.key (f l))) : State.Read d' (fun l => c (f l)) :=
  State.unpack (z.code.fromKey f e)

theorem Round.Read.fromKey {d' : Stream M P Γ} (z : Round.Read d c t) (f : Γ → Λ)
    (e : Can d' (fun l => d.key (f l))) :
    Round.Read d' (fun l => c (f l)) (fun l => t (f l)) :=
  ⟨Frame.unpack (z.frame.code.fromKey f e),Bid.unpack (z.bid.code.fromKey f e),
    z.ans.fromKey f e,Landing.unpack (z.land.code.fromKey f e),z.low.fromKey f e,
    z.graph.fromKey f e⟩

end
end UniversalDet.Foundations.Race
