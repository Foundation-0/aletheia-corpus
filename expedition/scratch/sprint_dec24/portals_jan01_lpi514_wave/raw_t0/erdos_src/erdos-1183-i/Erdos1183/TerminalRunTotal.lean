import Erdos1183.TerminalRunTree
import Erdos1183.TreePaid

/-! Total cost of the active bands with a real budget per crossing.
No source or carry height is implicit in the summation. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {h d a k : ℕ} {S : Finset ℕ} {I : Finset α}
variable {C : Cuts} {Q : Tree.Node α}

def Cuts.Spans (C : Cuts) (S : Finset ℕ) (n h : ℕ) : Prop :=
  ∀ d, 0 < d → h*d ≤ n → ∀ b, row b d h ⊆ S → Nat.log 2 d ∈ C.bands

theorem Cuts.Spans.mem (hc : C.Spans S (weight wt univ) h)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hd : 0 < d) (hr : Rich wt d h I) : Nat.log 2 d ∈ C.bands := by
  obtain ⟨G,hp,hg⟩ := hr
  have hw : weight wt G = G.card*d := by
    calc
      _ = ∑ _ ∈ G, d := sum_congr rfl hp.equal
      _ = _ := by simp
  refine hc d hd ?_ _ (hp.cube.row_shift hs hg)
  exact (Nat.mul_le_mul_right _ hg).trans (hw ▸ weight_mono wt (subset_univ G))

theorem Cuts.Spans.includes (hc : C.Spans S (weight wt univ) h)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (L : Finset Tree.Tile) :
    C.Includes wt L h := fun _ _ _ hd hr => hc.mem hs hd hr

def Cuts.errors (C : Cuts) (n : ℕ) (err : ℕ → ℕ) :=
  ∑ i ∈ C.bands, C.size n i*err i

theorem high_of_bands (s : Tree.Dyadic.Site Q wt)
    (fail : ℕ → Tree.Tile → Prop) (cover : ℕ → ℕ → Tree.Tile → Prop)
    (err : ℕ → ℕ) (price : ℕ → ℝ) {B cross : ℝ}
    (hc : ∀ L, C.Includes (Q.subwt wt) L s.win.hcut)
    (hh : 0 < s.win.hcut)
    (hb : ∀ o ∈ s.proposed.origins, ∀ l < s.q.a/4,
      Blocked ↥Q.active ((s.step fail cover).covered o l) s.win.hcut)
    (hp : ∀ i ∈ C.bands, ∀ L, (C.activeBill s.J (Q.subwt wt) L s.win.hcut
      Q.copies k (err i) i : ℝ) ≤ price i)
    (hbudget : (∑ i ∈ C.bands, price i) + C.errors (weight (Q.subwt wt) univ) err ≤
      cross+B*(Tree.Rate.error (Q.length wt)*Q.length wt))
    (hmajor : ((k*(C.gap+1):ℕ):ℝ) ≤ B) :
    s.High fail cover B cross := by
  intro o ho l hl
  let L := (s.step fail cover).covered o l
  have h := C.active_total s.J (Q.subwt wt) L _ Q.copies k err
    (hc L) hh (hb o ho l hl)
  have ht := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_sum,← Nat.mul_assoc,
    Nat.cast_mul] at ht
  refine ht.trans ?_
  rw [mul_add B,← add_assoc cross,add_right_comm cross]
  exact add_le_add ((add_le_add (sum_le_sum (fun i hi => hp i hi L)) (le_refl _)).trans hbudget)
    (mul_le_mul_of_nonneg_right hmajor (Nat.cast_nonneg _))

end
end Erdos1183.Terminal.Run
