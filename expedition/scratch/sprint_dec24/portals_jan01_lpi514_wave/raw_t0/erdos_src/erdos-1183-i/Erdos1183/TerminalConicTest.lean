import Erdos1183.TerminalConicPairs
import Erdos1183.TerminalConicCost
import Erdos1183.TerminalIncompatEntropy

/-! A single full-word exclusion on three named offsets suffices for
the horizontal overlap hypothesis. All requests are at actual sites.
Neither step nor their ratio needs a bound in this argument. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a x d r K m T A C V : ℕ} {S X : Finset ℕ}

def rectangle (a x d K r : ℕ) : Finset ℕ :=
  (range (K+1)).biUnion (column a x d r)

theorem mem_rectangle {y : ℕ} :
    y ∈ rectangle a x d K r ↔ ∃ i ≤ K, ∃ j ≤ r, a+i*x+j*d = y := by
  simp only [rectangle,mem_biUnion,mem_range,Nat.lt_succ_iff,column,mem_row]

theorem names (hk : 0 < K) (hr : 0 < r) (hs : rectangle a x d K r ⊆ S) :
    a ∈ S ∧ a+x ∈ S ∧ a+d ∈ S := by
  exact ⟨hs (mem_rectangle.mpr ⟨0,by omega,0,by omega,by simp⟩),
    hs (mem_rectangle.mpr ⟨1,hk,0,by omega,by simp⟩),
    hs (mem_rectangle.mpr ⟨0,by omega,1,hr,by simp⟩)⟩

def GridThin (key : ℤ → γ) (S : Finset ℕ) (d s K : ℕ) :=
  ∀ a x, rectangle a x d K (s/2) ⊆ S →
    ((rectangle a x d K (s/2)).image fun y : ℕ => key y).card ≤ (K+1)*s/32

theorem GridThin.sub (h : GridThin key S d s K) (hx : X ⊆ S) :
    GridThin key X d s K := fun a x ha => h a x (ha.trans hx)

theorem GridThin.strip (h : GridThin key S d s K) (H : Broad s N M) (U : Frame ι M key)
    (hs : 2^32*(K+1)^9 ≤ s) (hd : 0 < d)
    (hb : ∀ b e, b ≤ max K V → b*e = d → RowBound S e A)
    (ha : A < (s-s/2)*(C+1)) :
    Strip S (bases S d s) d s (s/2) K V C A := by
  have hK : K ≤ s := le_trans (Nat.le_succ K) <|
    (Nat.le_self_pow (by decide : (9:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans hs)
  have hr : s/2 ≤ s := Nat.div_le_self _ _
  refine Conic.strip H U (arcStep_pos (Nat.succ_pos K)) hK hr hd
    (fun _ hz => mem_bases.mp hz) ?_ ?_ (enough_volume (Nat.succ_pos K) hs) hb ha
  · intro a _
    have ht := row_count (a:=a) H U hd hr
    omega
  · intro a x hx
    have hl : rectangle a x d K (s/2) ⊆ S := by
      intro y hy
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hy
      exact mem_bases.mp (hx (mem_row.mpr ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),rfl⟩))
        (row_sub hr hc)
    refine le_trans (card_le_card ?_) (h a x hl)
    intro z hz
    obtain ⟨i,hi,hsym⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hsym
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,hi,hy⟩,rfl⟩

end Erdos1183.Terminal.Conic
