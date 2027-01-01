import Erdos1183.TreePair

/-! The large-step stop lemma. Projection only needs to exclude
attained slow matches at the displayed prices. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α β γ : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {P : Node α} {wt : α → ℕ}
    {G : ℕ → β} {W : ℕ → γ}
    {C F r k Q h b u j g p s T : ℕ} {A : Slots}

structure Measure (P : Node α) (wt : α → ℕ) (Q h b k r : ℕ)
    (G : ℕ → β) (W : ℕ → γ) (C F : ℕ) (A : Slots) : Prop where
  classify : Classify P wt G W r k A
  screen : ∀ v, Named P wt Q h b (k-r) k v → Nonempty (Screen P wt G v C F r A)
  pair : ∀ v w, Coupled P wt Q h b (k-r) k v w → PairTest P wt G W v w C r A

structure Cleared (P : Node α) (wt : α → ℕ) (Q h b k r C F : ℕ) (A : Slots) : Prop where
  far : noFar P wt A
  self : ∀ v, Named P wt Q h b (k-r) k v → Rejected P wt v C F r A
  pair : ∀ v w, Coupled P wt Q h b (k-r) k v w → matchPrice P wt v w C F r A

def quoteCost (C F : ℕ) := 9*budget C F

theorem Report.bound (hh : Report (P.carrywt wt) Q h b (P.length wt) k r j)
    (hc : P.copies ≤ 2^(k+1))
    (h1 : Measure P wt Q h b k (cubeLoss r j) G W C F A)
    (h2 : Cleared P wt Q h b k (cubeLoss r j) C F A) :
    P.score ≤ quoteCost C F * P.length wt := by
  rcases hh.actual with ⟨v,hv,hu⟩ | ⟨v,w,hp⟩
  · obtain ⟨sv⟩ := h1.screen v hv
    have hl := hv.1
    have ht := sv.combined hc (by omega : k ≤ v.gaps+cubeLoss r j) (h2.self v hv) hu
    unfold quoteCost
    rw [Nat.mul_assoc]
    omega
  · obtain ⟨sv⟩ := h1.screen v hp.first
    obtain ⟨sw⟩ := h1.screen w hp.second
    have ht := hp.paid h1.classify h2.far hc (by omega) sv sw
      (h2.self v hp.first) (h2.self w hp.second) (h2.pair v w hp) (h1.pair v w hp)
    unfold quoteCost
    rw [Nat.mul_assoc]
    omega


theorem Batch.remote_bound (H : Batch (P.carrywt wt) Q h b g p s k)
    (B : Cost (P.carrywt wt) Q h b g T)
    (hr : 2*b + cubeLoss (localCost Q g T) (bits g p) ≤ k)
    (hs : k ≤ s + cubeLoss (localCost Q g T) (bits g p))
    (hm : P.copies ≤ 4*(remote (P.carrywt wt) Q h b s (P.length wt)).card)
    (h1 : Measure P wt Q h b k (cubeLoss (localCost Q g T) (bits g p)) G W C F A)
    (h2 : Cleared P wt Q h b k (cubeLoss (localCost Q g T) (bits g p)) C F A) :
    P.score ≤ quoteCost C F * P.length wt := by
  rw [Node.copy_count] at hm
  apply (H.report B hr hs hm).bound _ h1 h2
  rw [Node.copy_count]
  exact H.upper.le

end Erdos1183.Tree.Incoming

namespace Erdos1183.Tree.Board
open Finset Incoming
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {R : Board α β κ Ω ι} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {L M : ℕ} {v : Stage α}

theorem Gate.linear (h : R.Gate e₀ L f)
    (hm : (M:ℝ) ≤ R.rate+1) (hv : v.P.score ≤ M * v.P.length R.wt) : R.Closed v := by
  have he : 0 ≤ v.P.cost R.wt R.fee := by
    rw [h.price]
    exact Node.cost_nn _ _ (Defect.nonneg h.nonneg _)
  apply (le_trans _ (le_add_of_nonneg_left (h.nn v)))
  have hl : (v.P.score:ℝ) ≤ M * (v.P.length R.wt:ℝ) := by exact_mod_cast hv
  exact hl.trans (mul_le_mul hm (le_add_of_nonneg_right he) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hm))

end Erdos1183.Tree.Board

