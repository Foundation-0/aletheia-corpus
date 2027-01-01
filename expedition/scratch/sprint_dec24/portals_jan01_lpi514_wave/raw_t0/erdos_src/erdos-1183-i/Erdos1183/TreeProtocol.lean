import Erdos1183.TreeTravel
import Erdos1183.TreeReport

/-! Construct the remote screen from a physical band and two signed-word
tests. A radix-one band only needs the ordinary unfiltered count. -/

namespace Erdos1183.Tree.Remote
open Finset Terminal Terminal.Giant Incoming Row Slot Word
open scoped Classical BigOperators
noncomputable section

variable {α β : Type*} [PartialOrder α] [DecidableEq α] [Fintype α] [DecidableEq β]
    {P : Node α} {wt : α → ℕ}
    {U : Layout} {H e a i l j m n C F r d R k Q h b : ℕ}
    {v : RunRow} {T : Shelf U H e} {G : ℕ → β} {E : Finset ℕ}

theorem blank (C R : ℕ) (E : Finset ℕ) (P : Node α) (wt : α → ℕ) (G : ℕ → β)
    (v : RunRow) : Filtered P wt G v C E R ∅ := by
  constructor <;> intro X _ hx <;> rw [subset_empty.mp hx] <;> simp

theorem Travel.screen (h : Travel U H a l e i m v)
    (hr : Read P wt (fun x : ℕ => U.plus H a l x) v C F r E R)
    (hn : 2*(Nat.sqrt (P.length wt)+1)*2^(r+d) ≤ P.length wt)
    (hb : ∀ hi : i ∈ U.hidden H e,
      (v.gaps:ℤ) ≤ T.M i ∧ d ≤ T.loss i ∧
      Within (fun x : ℕ => U.plus H a l x) v (P.levels wt) d ∧
      256*(v.gaps+1)^2*2^(r+d) ≤ T.Y i ∧
      Filtered P wt (fun x : ℕ => U.plus H a l x) v C E R
        (phase (T.channel ⟨i,hi⟩) (T.Y i) (P.length wt) v)) :
    Nonempty (Screen P wt (fun x : ℕ => U.plus H a l x) v C F r (T.slots (P.length wt))) := by
  by_cases hi : i ∈ U.hidden H e
  · obtain ⟨hm,hl,hh,hy,hf⟩ := hb hi
    exact ⟨⟨E,R,_,d,hr,hf,hh,
      phase_cost (T.margins _) (by exact_mod_cast h.step.pos) hy hn,
      fun _ hj hd hp => h.single hi hm (Node.level_lt hj) hd hp hl⟩⟩
  · refine ⟨⟨E,R,∅,d,hr,blank ..,?_,?_,?_⟩⟩
    · intro j _
      have he : deficit (fun x : ℕ => U.plus H a l x) v j = 0 :=
        Classical.byContradiction fun hd => hi (h.hidden hd)
      omega
    · rw [allowance,card_empty,Nat.zero_add]
      rw [Nat.mul_assoc] at hn
      omega
    · exact fun _ _ hd => (hi (h.hidden hd)).elim



def rowTests (T : Shelf U H e) (P : Node α) (wt : α → ℕ)
    (a l r C F : ℕ) (v : RunRow) :=
  ∃ i m d E R, Travel U H a l e i m v ∧
    Read P wt (fun x : ℕ => U.plus H a l x) v C F r E R ∧
    2*(Nat.sqrt (P.length wt)+1)*2^(r+d) ≤ P.length wt ∧
    ∀ hi : i ∈ U.hidden H e, (v.gaps:ℤ) ≤ T.M i ∧ d ≤ T.loss i ∧
      Within (fun x : ℕ => U.plus H a l x) v (P.levels wt) d ∧
      256*(v.gaps+1)^2*2^(r+d) ≤ T.Y i ∧
      Filtered P wt (fun x : ℕ => U.plus H a l x) v C E R
        (phase (T.channel ⟨i,hi⟩) (T.Y i) (P.length wt) v)

theorem measure (hc : 10*(r+T.near.card+2) ≤ k)
    (hr : ∀ v, Named P wt Q h b (k-r) k v → rowTests T P wt a l r C F v)
    (hp : ∀ v w, Coupled P wt Q h b (k-r) k v w →
      PairTest P wt (fun x : ℕ => U.plus H a l x) (fun x : ℕ => U.W H e x) v w C r
        (T.slots (P.length wt))) :
    Measure P wt Q h b k r (fun x : ℕ => U.plus H a l x) (fun x : ℕ => U.W H e x)
      C F (T.slots (P.length wt)) := by
  refine ⟨T.classify hc,?_,hp⟩
  intro v hv
  obtain ⟨_,_,_,_,_,ht,hh,hn,hg⟩ := hr v hv
  exact ht.screen hh hn hg

end
end Erdos1183.Tree.Remote

