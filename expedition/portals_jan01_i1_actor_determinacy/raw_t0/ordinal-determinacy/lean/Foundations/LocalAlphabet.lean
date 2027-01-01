import Foundations.LocalSets

/-! A local comparison principle for the canonical alphabet at η.
No equality of the expanded models occurs among the hypotheses. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
variable {s : OrdinaryTower D δ} {u : OrdinaryTower V δ}

theorem alphabet (d : ModelsZFC D) (v : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (sub : D ⊆ V) (old : OldPlays D V) (stat : StationaryBelow D V δ)
    (ds : UnboundedSupercompacts D) (vs : UnboundedSupercompacts V)
    (sup : Cross.Supply D) (sup' : Cross.Supply V)
    (sd : SupercompactIn D δ) (sv : SupercompactIn V δ)
    (r : RepresentsAll s) (t : RepresentsAll u)
    (fix : ∀ X ∈ D, X.IsOrdinal → Fixed s X) (loc : Local s V)
    (lt : η < δ) : sets D η.toZFSet = sets V η.toZFSet := by
  have cd : (D : Set Z).Countable := cnt.mono (fun _ h => sub h)
  have hd := sd.2.1.1
  have lim := sd.2.1.limit d.1 sd.1.le
  have he := d.1.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  let Y := (η+1).toZFSet
  have yr : Y.rank < δ := (Ordinal.rank_toZFSet _).trans_lt (lim.succ_lt lt)
  have hy : Y ∈ D := by unfold Y; rw [Ordinal.toZFSet_add_one]; exact d.1.adjoin he he
  have ey : η.toZFSet ∈ Y := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ _)
  have o := isOrdinal_toZFSet (η+1)
  have ne : Y.Nonempty := ⟨_,ey⟩
  let b := GHCode.board s d cd lim hy o ne
  let c : Board D Y δ V := ⟨d.1,v,cnt,sub,old,lim,hy,o,ne,u⟩
  have scores : SameScores b c := fun _ hf _ e => preserve b c sd yr loc r t hf e
  have fy := fix _ hy o
  have oe := isOrdinal_toZFSet η
  ext S
  rw [mem_sets,mem_sets]
  constructor
  · rintro ⟨⟨k,hs⟩,l⟩
    have h := (Cross.canonical_iff d cd ds sup sd s r ⟨hs,fun _ a => oe.mem (k a)⟩).mp l
    exact ⟨⟨k,sub hs⟩,(Cross.canonical_iff v cnt vs sup' sv u t ⟨sub hs,fun _ a => oe.mem (k a)⟩).mpr
      (up b c hd r scores he oe ey (fix _ he oe) fy hs k h)⟩
  rintro ⟨⟨k,hs⟩,l⟩
  have h := (Cross.canonical_iff v cnt vs sup' sv u t ⟨hs,fun _ a => oe.mem (k a)⟩).mp l
  obtain ⟨j,w⟩ := local_descent b c hd r scores fy stat loc yr hs
    (fun _ a => o.isTransitive _ ey (k a)) h
  exact ⟨⟨k,j⟩,(Cross.canonical_iff d cd ds sup sd s r ⟨j,fun _ a => oe.mem (k a)⟩).mpr w⟩

end
end UniversalDet.Foundations.Sealing
