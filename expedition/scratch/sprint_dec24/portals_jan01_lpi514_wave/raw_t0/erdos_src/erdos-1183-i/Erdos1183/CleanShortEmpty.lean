import Erdos1183.TerminalBoxBounds
import Erdos1183.TerminalShortSingle
import Erdos1183.TerminalLists

/-! Rows not named by two sites and a translation have no
successful shifts. The empty set admits the same fixed fibre. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Growth.Time Word Neighbourhood
open scoped Classical
noncomputable section

variable {R : Plan} {σ : Scope} {U : Layout} {S A : Finset ℕ}
    {M k c m b l r C N n p q : ℕ} {v : RunRow}

theorem BoxBounds.short_none (h : BoxBounds U m l r k c b N) (hm : M ≤ N)
    (hf : C*(fibreCost k 1+1) ≤ R.base)
    (hs : success S M [v] = ∅) :
    Nonempty (ShortSingle U S M m (back r) r k C v R σ) := by
  have hh : SquareLaw (U.plus m (back r) r) (verticalPositions S M v) k v.gaps v.step := by
    intro a X Y hx hy ht _
    obtain ⟨x,hx'⟩ := card_pos.mp (h.positive.trans_eq hx.symm)
    obtain ⟨y,hy'⟩ := card_pos.mp (h.positive.trans_eq hy.symm)
    simpa only [verticalPositions,hs,image_empty,notMem_empty] using ht x hx' y hy'
  let D : ShortFibre U S M m (back r) r k v :=
    ⟨c,boxPeriod k,h.back_le,h.high,hm.trans h.width,h.positive,
      fun _ ht hu => Nat.dvd_factorial ht hu,hh⟩
  refine ⟨⟨D,by simp [hs],?_,hf⟩⟩
  simp [ShortFibre.centers,centerStarts,hs]

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

theorem BoxBounds.short_all (h : BoxBounds U m l r k c b (n^2))
    (hf : C*(fibreCost k 1+1) ≤ R.base) (ha : ∀ ω ∈ E, X ω ⊆ A)
    (hm : ∀ M, M < σ.M → M ≤ n^2)
    (hv : ∀ v, R.Main v → 0 < v.gaps ∧ v.gaps ≤ n^2)
    (ht : ∀ v, R.Main v → ∀ M, M < σ.M → Costs μ E q p (fun ω =>
      Nonempty (ShortSingle U (X ω) M m (back r) r k C v R σ))) :
    Costs μ E q ((listRows A n).card*((n^2+1)*p))
      (fun ω => ShortTests U (X ω) m (back r) r k C R σ) := by
  unfold ShortTests
  apply Costs.cover (listRows A n)
  · intro v _
    refine Costs.conditional (fun hv => ?_)
    have hh := Costs.bounded (μ := μ) (E := E) (q := q) (a := p) (n^2+1)
      (fun M ω => M < σ.M → Nonempty (ShortSingle U (X ω) M m (back r) r k C v R σ))
      (fun M _ => Costs.conditional (fun hM => ht v hv M hM))
    exact hh.imply fun _ _ hl M hM => hl M (Nat.lt_succ_of_le (hm M hM)) hM
  intro ω hω v hz hV M hM
  refine h.short_none (hm M hM) hf ?_
  apply eq_empty_of_forall_notMem
  intro j hj
  exact hz (listRows.successful (ha ω hω) (hm M hM) hj (by simp) (hv v hV).1 (hv v hV).2)

end
end Erdos1183.Terminal.Run
