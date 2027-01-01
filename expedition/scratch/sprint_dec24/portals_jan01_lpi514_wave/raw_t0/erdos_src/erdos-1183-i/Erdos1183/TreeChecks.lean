import Erdos1183.TreeReport
import Erdos1183.TerminalRemoteFibre

/-! Word-level tests only see the prescribed labels and primitive
successes. They apply to any subset of actual ranks after sampling. -/

namespace Erdos1183.Tree.Remote
open Finset Terminal Terminal.Neighbourhood Incoming
open scoped Classical BigOperators
noncomputable section

variable {α β γ : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    [DecidableEq β] [DecidableEq γ] {P : Node α} {wt : α → ℕ}
    {S X E Φ : Finset ℕ} {v w : RunRow} {G : ℕ → β} {W : ℕ → γ}
    {R F C r d Q h b u k n : ℕ} {A : Slots}

def accepted (S : Finset ℕ) (n : ℕ) (G : ℕ → β) (v : RunRow) (d : ℕ) :=
  (success S n [v]).filter fun j => deficit G v j ≤ d

def pairAccepted (S : Finset ℕ) (n : ℕ) (G : ℕ → β) (W : ℕ → γ)
    (v w : RunRow) (A : Slots) :=
  (success S n [v,w]).filter fun j =>
    deficit G v j = 0 ∧ deficit G w j = 0 ∧ target A W v w j

structure Ordinary (S : Finset ℕ) (n : ℕ) (G : ℕ → β) (v : RunRow)
    (C r : ℕ) (E : Finset ℕ) (R : ℕ) : Prop where
  main : ∀ d, (accepted S n G v d).card*2^(v.gaps+1) ≤ C*(n+1)*2^d
  rare : ∀ d, (E ∩ accepted S n G v d).card*R*2^(v.gaps+1+r) ≤ C*(n+1)*2^d

structure Prescribed (S : Finset ℕ) (n : ℕ) (G : ℕ → β) (v : RunRow)
    (C : ℕ) (E : Finset ℕ) (R : ℕ) (Φ : Finset ℕ) : Prop where
  main : ∀ d, (Φ ∩ accepted S n G v d).card*2^(v.gaps+1) ≤ C*allowance Φ (n+1)*2^d
  rare : ∀ d, (E ∩ (Φ ∩ accepted S n G v d)).card*R*2^(v.gaps+1) ≤ C*allowance Φ (n+1)*2^d

def Paired (S : Finset ℕ) (n : ℕ) (G : ℕ → β) (W : ℕ → γ) (v w : RunRow)
    (C r : ℕ) (A : Slots) :=
  (pairAccepted S n G W v w A).card*2^(v.gaps+1+r) ≤ C*(n+1)

theorem sub (hv : Named P wt Q h b u k v) (hs : P.places wt ⊆ S)
    (hx : X ⊆ P.levels wt) (hd : Within G v X d) :
    X ⊆ accepted S (weight wt P.active) G v d :=
  fun j hj => mem_filter.mpr ⟨hv.success hs (hx hj),hd j hj⟩

theorem Ordinary.read (ht : Ordinary S (weight wt P.active) G v C r E R)
    (hv : Named P wt Q h b u k v) (hs : P.places wt ⊆ S)
    (hf : Horizontal P wt E F R) : Read P wt G v C F r E R := by
  refine ⟨hf,?_,?_⟩
  · intro X hx d hd
    exact (Nat.mul_le_mul_right _ (card_le_card (sub hv hs hx hd))).trans (ht.main d)
  · intro X hx d hd
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_le_card (inter_subset_inter (Subset.refl _) (sub hv hs hx hd))))).trans (ht.rare d)


theorem Prescribed.filtered (ht : Prescribed S (weight wt P.active) G v C E R Φ)
    (hv : Named P wt Q h b u k v) (hs : P.places wt ⊆ S) : Filtered P wt G v C E R Φ := by
  constructor
  · intro X hx hp d hd
    exact (Nat.mul_le_mul_right _ (card_le_card (subset_inter hp
      (sub hv hs hx hd)))).trans (ht.main d)
  · intro X hx hp d hd
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_le_card (inter_subset_inter (Subset.refl _) (subset_inter hp
        (sub hv hs hx hd)))))).trans (ht.rare d)

theorem Paired.pair (ht : Paired S (weight wt P.active) G W v w C r A)
    (hp : Coupled P wt Q h b u k v w) (hs : P.places wt ⊆ S) :
    PairTest P wt G W v w C r A := by
  intro X hx hd hv hf
  apply le_trans _ ht
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_success.mpr ⟨Nat.lt_succ_iff.mp (Node.level_lt (hx hj)),?_⟩,
    Nat.eq_zero_of_le_zero (hd _ hj),Nat.eq_zero_of_le_zero (hv _ hj),hf j hj⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact (hp.first.support (hx hj)).trans hs
  · exact (hp.second.support (hx hj)).trans hs

end
end Erdos1183.Tree.Remote

