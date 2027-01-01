import Erdos1183.TerminalRowRoom

/-! Deterministic rank and cap information on supported rows. The
bound for very long steps loses a factor of two. -/

namespace Erdos1183.World.RowRoom
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Giant
open scoped Classical
noncomputable section

variable {B D C n i d k j M N : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {P : World} {S U : Finset ℕ} {v : RunRow} {ω : Ω}
variable (z : RowRoom A D C P.H P.B n) (h : Trial A P S U N C n μ E X)

include z in
theorem locate (hd : P.book.D (idx n-C) ≤ d) (hu : d ≤ n^2) :
    ∃ i, Anchor.Step P n (idx n-C) (idx n+3) i d := by
  obtain ⟨i,hi,ht,hb⟩ := Remote.locate (U := P.book) (v := ⟨0,d,0⟩) (m := idx n+2+1)
    (by omega) hd (hu.trans_lt (z.width P.kit))
  have hh : i ≤ idx n+3 := by omega
  exact ⟨i,hi,hh,hb,(Nat.mul_le_mul (local_pad z.large hh) hu).trans_eq (by ring)⟩

include h in
theorem letters (v : RunRow) (j : ℕ) :
    keyCount (Anchor.fair P (idx n-C)) (v.sites j) ≤
      (Angle.letters (fullRead P (idx n-C)) v j).card := by
  rw [Angle.letters_eq]
  exact image_refined (G := fun x : ℕ => Anchor.fair P (idx n-C) x)
    (W := fun x : ℕ => fullRead P (idx n-C) x) h.samples.finer _

include z h

theorem rank (hd : P.book.D (idx n-C) ≤ v.step) (hu : v.step ≤ n^2)
    (hω : ω ∈ E) (hv : v.sites j ⊆ X ω) :
    v.gaps+1 ≤ keyCount (Anchor.fair P (idx n-C)) (v.sites j) + lead A n/1024 := by
  obtain ⟨i,hi⟩ := z.locate hd hu
  have hc := (z.field h).distinct hi ((h.guarded ω hω).restrict (le_max_left ..)) (h.subset ω hω) hv
  have hm := (z.mask i hi.lo hi.hi).2.2.2
  omega

theorem ranked (hd : P.book.D (idx n-C) ≤ v.step) (hu : v.step ≤ n^2)
    (ht : lead A n ≤ k)
    (hω : ω ∈ E) (hv : v.sites j ⊆ X ω) :
    Ranked (fullRead P (idx n-C)) v (k/128) j := by
  have hc := z.rank h hd hu hω hv
  have hl := letters h v j
  unfold Ranked
  omega

theorem half (hd : P.book.D (idx n-C) ≤ v.step) (hu : v.gaps ≤ Run.volume n)
    (ht : v.gaps = 2*k) (hk : 0 < k)
    (hω : ω ∈ E) (hv : v.sites j ⊆ X ω) :
    k ≤ (Angle.letters (fullRead P (idx n-C)) v j).card := by
  have hc := (z.fair h).half (P.ready _ z.early).back (by omega : 0 < v.gaps)
    hu hd (z := v.base+j) (hv.trans (h.subset ω hω))
  have hl := letters h v j
  change v.gaps+1 ≤ 2*keyCount (Anchor.fair P (idx n-C)) (v.sites j) at hc
  omega

theorem square_price (hd : P.book.D (idx n-C) ≤ v.step) (hu : v.step ≤ n^2)
    (ht : 2*lead A n ≤ v.gaps) (hm : M ≤ n^2) :
    Costs μ E (bill D (F.c+3) n) 1 (fun ω =>
      ∃ Z : ShortFibre P.book (X ω) M P.top (back (idx n-2)) (idx n-2) A.k v,
        Z.centers = boxCenters P.book (idx n-2) A.k (idx n+2) M v (X ω)) := by
  refine (z.box h).square h.samples hm z.cap (sqBits.bound (by have := z.large;omega) hm)
    z.square h.subset ?_
  intro ω hω j hj
  have hh := z.rank h hd hu hω ((mem_success.mp hj).2 v (by simp))
  change lead A n/4 ≤ keyCount (Anchor.fair P (idx n-C)) (v.sites j)
  omega

end
end Erdos1183.World.RowRoom
