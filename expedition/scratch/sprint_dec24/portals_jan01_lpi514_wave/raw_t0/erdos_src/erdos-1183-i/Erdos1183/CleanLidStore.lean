import Erdos1183.CleanLidVisible

/-!
The intrinsic pre-remote cap inventory. Only the word observed at
the close of the previous epoch is used. For arbitrary old samples
whose inventory fails the numerical bound the selector returns
the empty inventory.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {R Q : Record} {r : Ray} {c : Cut}
    {A U i m h x : ℕ}

def stock (P : World) (S : Finset ℕ) (A U : ℕ) (R : Record) (i m h : ℕ) :=
  (P.rays S i).filter fun r =>
    r.n = m ∧ r.n = r.size P ∧ A ≤ i ∧ i < 2*A ∧ budget i ≤ 1048576*i*h ∧
    ∃ c ∈ cuts m, R.amount P r c (nextEpoch U) = h

theorem mem_stock : r ∈ stock P S A U R i m h ↔
    r.i = i ∧ r.n = m ∧ r.Full P S ∧ A ≤ i ∧ i < 2*A ∧ budget i ≤ 1048576*i*h ∧
    ∃ c ∈ cuts m, R.amount P r c (nextEpoch U) = h := by
  rw [stock,mem_filter,mem_rays]
  exact ⟨fun ⟨⟨hi,hf⟩,hm,hn,ht⟩ => ⟨hi,hm,⟨hf,hn⟩,ht⟩,
    fun ⟨hi,hm,hf,ht⟩ => ⟨⟨hi,hf.toFits⟩,hm,hf.exactLen,ht⟩⟩

theorem stock_of_holds (hr : r.Full P S) (hl : A ≤ r.i) (hu : r.i < 2*A)
    (hc : c ∈ cuts r.n) (hh : R.Holds P (r,c) (nextEpoch U)) :
    r ∈ stock P S A U R r.i r.n (R.amount P r c (nextEpoch U)) :=
  mem_stock.mpr ⟨rfl,rfl,hr,hl,hu,(hh.quoted hr).2,c,hc,rfl⟩

theorem stock_mono (ht : T ⊆ S) :
    stock P T A U R i m h ⊆ stock P S A U R i m h := by
  intro r hr
  obtain ⟨hi,hm,hf,hb⟩ := mem_stock.mp hr
  exact mem_stock.mpr ⟨hi,hm,⟨hf.toFits.expand ht,hf.exactLen⟩,hb⟩

def through (P : World) (U m x : ℕ) (X : Finset Ray) :=
  X.filter fun r => ∃ j < m, P.phase.slow U (r.point j) = P.phase.slow U x

def Counted (P : World) (S : Finset ℕ) (A U : ℕ) (R : Record) :=
  ∀ i m h x, Row.Few (through P U m x (stock P S A U R i m h))
    (word P U m) (2^priorBits i h)

theorem Counted.subset (a : Counted P S A U R) (ht : T ⊆ S) : Counted P T A U R :=
  fun i m h x => (a i m h x).restrict (filter_subset_filter _ (stock_mono ht))

theorem counted_local
    (a : ∀ i m h, ∀ x ∈ S, Row.Few (through P U m x (stock P S A U R i m h))
      (word P U m) (2^priorBits i h)) :
    Counted P S A U R := by
  intro i m h x
  rcases (through P U m x (stock P S A U R i m h)).eq_empty_or_nonempty with he|⟨r,hr⟩
  · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨hr,j,hj,he⟩ := mem_filter.mp hr
  obtain ⟨_,hm,hf,_⟩ := mem_stock.mp hr
  have ht := (hj.trans_eq hm.symm).le.trans hf.bound
  unfold through
  rw [← he]
  exact a i m h _ (hf.legal _ ht)

def inventory (ht : T ⊆ S) (A U : ℕ) (R : Record) : Recall P S A U where
  rows := if Counted P T A U R then stock P T A U R else fun _ _ _ => ∅
  spec := by
    intro i m h r hr
    split at hr
    · obtain ⟨hi,hm,hf,ha,hb,hq,c,_,hc⟩ := mem_stock.mp hr
      exact ⟨hi,hm,hf.toFits.expand ht,ha,hb,hc.symm ▸ hm ▸ R.amount_bound P r c _,hq⟩
    exact False.elim (notMem_empty _ hr)
  through := by
    intro i m h x _
    split
    · exact ‹Counted P T A U R› i m h x
    exact ⟨∅,by simp,by simp⟩

theorem inventory_rows (ht : T ⊆ S) (a : Counted P T A U R) :
    (inventory ht A U R : Recall P S A U).rows = stock P T A U R :=
  ite_eq_left a

end
end Erdos1183.World.Lid
