import Erdos1183.TerminalRunCharge
import Erdos1183.TerminalExternalCharge

/-! Exact costs of the bins that require a geometric estimate. -/

namespace Erdos1183.Terminal.Run.Cuts
open Finset
open scoped Classical
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {W : Finset (Finset β)} {V : ℕ → Finset (Finset β)}
variable {J : Tree.Extension α} {C : Cuts} {L : Finset Tree.Tile}
variable {m h k n i s : ℕ} {err : ℕ → ℕ}

def activeCost (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (L : Finset Tree.Tile)
    (h m i s : ℕ) := m*(C.targets J wt L h (i,s)).card

def activeFlag (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (L : Finset Tree.Tile)
    (h m k err i s : ℕ) :=
  ∃ u v, Piece J wt L (C.H i) (C.M i) (2^i) h (C.targets J wt L h (i,s)) u v ∧
    ((C.larger wt h i u v ∧ err < C.activeCost J wt L h m i s) ∨
      (¬C.larger wt h i u v ∧ err+k*weight wt (light J u v) < C.activeCost J wt L h m i s))

def activeFlags (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (L : Finset Tree.Tile)
    (h m k err i : ℕ) :=
  (range (C.size (weight wt univ) i)).filter (C.activeFlag J wt L h m k err i)

def activeBill (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (L : Finset Tree.Tile)
    (h m k err i : ℕ) :=
  ∑ s ∈ C.activeFlags J wt L h m k err i, C.activeCost J wt L h m i s

theorem sum_by_band (C : Cuts) (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ p ∈ C.bins n, f p = ∑ i ∈ C.bands, ∑ s ∈ range (C.size n i), f (i,s) := by
  let A := fun i => (range (C.size n i)).image fun s => (i,s)
  have hd : (C.bands : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hn
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    obtain ⟨t,_,he⟩ := mem_image.mp hq
    exact hn (congrArg Prod.fst he.symm)
  rw [bins,sum_biUnion hd]
  refine sum_congr rfl ?_
  intro i _
  unfold A
  rw [sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]

theorem active_total (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (L : Finset Tree.Tile)
    (h m k : ℕ) (err : ℕ → ℕ)
    (hc : C.Includes wt L h) (hh : 0 < h) (hb : Blocked α L h) :
    m*(Tree.highOutside (HighFamily wt h) L).card ≤
      (∑ i ∈ C.bands, C.activeBill J wt L h m k (err i) i) +
      (∑ i ∈ C.bands, C.size (weight wt univ) i*err i) +
      k*((C.gap+1)*Tree.uncovered wt J.entry L) := by
  let f := fun p : ℕ × ℕ => if C.activeFlag J wt L h m k (err p.1) p.1 p.2
    then C.activeCost J wt L h m p.1 p.2 else 0
  have hp : C.Pays J wt L h m k f err := by
    rintro ⟨i,s⟩ _ u v hP
    change Piece J wt L (C.H i) (C.M i) (2^i) h (C.targets J wt L h (i,s)) u v at hP
    simp only [f]
    split
    · unfold activeCost
      constructor <;> intro _ <;> omega
    · rename_i hno
      constructor
      · intro hl
        rw [zero_add]
        exact le_of_not_gt fun hn => hno ⟨u,v,hP,Or.inl ⟨hl,hn⟩⟩
      · intro hl
        rw [zero_add]
        exact le_of_not_gt fun hn => hno ⟨u,v,hP,Or.inr ⟨hl,hn⟩⟩
  have he : ∑ p ∈ C.bins (weight wt univ), f p =
      ∑ i ∈ C.bands, C.activeBill J wt L h m k (err i) i := by
    rw [sum_by_band]
    refine sum_congr rfl ?_
    intro i _
    rw [activeBill,activeFlags,sum_filter]
  have := hp.total hc hh hb
  rwa [he] at this

def incomingCost (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (V : ℕ → Finset (Finset β)) (i s : ℕ) :=
  (bundle (allAt J wt (C.H i) (C.M i) s) (V i)).card

def incomingFlag (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (V : ℕ → Finset (Finset β)) (k err i s : ℕ) :=
  ∃ u v, Batch J wt (C.H i) (C.M i) s u v ∧
    err+(if Exposed C V i then k else 0)*weight wt (light J u v) < C.incomingCost J wt V i s

def incomingFlags (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (V : ℕ → Finset (Finset β)) (k err i : ℕ) :=
  (range (C.size (weight wt univ) i)).filter (C.incomingFlag J wt V k err i)

def incomingBill (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (V : ℕ → Finset (Finset β)) (k err i : ℕ) :=
  ∑ s ∈ C.incomingFlags J wt V k err i, C.incomingCost J wt V i s

omit [PartialOrder β] [Fintype β] in
theorem incoming_total (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (V : ℕ → Finset (Finset β)) (k : ℕ) (err : ℕ → ℕ) (hcov : W ⊆ C.bands.biUnion V) :
    W.card*(ideals α).card ≤
      (∑ i ∈ C.bands, C.incomingBill J wt V k (err i) i) +
      (∑ i ∈ C.bands, C.size (weight wt univ) i*err i) + (C.gap+1)*(k*weight wt univ) := by
  let pay := fun i s => if C.incomingFlag J wt V k (err i) i s
    then C.incomingCost J wt V i s else 0
  have he : ∑ i ∈ C.bands, ∑ s ∈ range (C.size (weight wt univ) i), pay i s =
      ∑ i ∈ C.bands, C.incomingBill J wt V k (err i) i := by
    refine sum_congr rfl ?_
    intro i _
    rw [incomingBill,incomingFlags,sum_filter]
  rw [← he]
  refine external_total (J := J) hcov ?_
  intro i _ _ s _ u v h
  unfold pay
  split
  · unfold incomingCost
    omega
  · rename_i hn
    rw [zero_add]
    exact le_of_not_gt fun hh => hn ⟨u,v,h,hh⟩

end
end Erdos1183.Terminal.Run.Cuts
