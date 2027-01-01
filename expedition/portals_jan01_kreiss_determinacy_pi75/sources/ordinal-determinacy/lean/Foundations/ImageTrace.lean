import Foundations.Parameter
import UniversalDet.SearchLevy

/-! The homogeneity argument of Berkeley Lemma 2.6. Only a common
collapse for each target and a single fixed name for the set are
needed. Equality of images of ordinal sets then uses preservation of
the ground ordinals. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M A S z : Z} {δ : Ord} {s : OrdinaryTower M δ}

def Comparison (s : OrdinaryTower M δ) :=
  ∀ k, ∃ H, FullCollapse M δ H ∧ N (s.images k).target = N H

theorem compare_of_paper (h : PaperAt s N language) : Comparison s := by
  intro k
  obtain ⟨H,q,_,e⟩ := h.common k
  exact ⟨_,q,(h.same k).trans e⟩

theorem image_test (m : ModelsZFC M) (hd : δ.toZFSet ∈ M) (cmp : Comparison s)
    {T : Z} {ψ : Form (Fin 2)} (d : Defined (N M) A S ψ)
    (ht : T ∈ M) (hz : z ∈ M) (k : s.Index) (u : (s.images k).map S = T) :
    z ∈ (s.images k).map A ↔ (Collapse.truth δ).top M (language.formula ψ) (twoVars z T) := by
  obtain ⟨H,h,e⟩ := cmp k
  have j := (target_model m (s.images k)).1
  have a := d.move (expanded_map (i := s.images k) (describes m.1) (describes j))
  have t := a.test (transitive j) z
  rw [u,e] at t
  have b := Language.test_iff (describes (full_collapse_zf m.1 hd h)) ψ (h.1 hz) (h.1 ht)
  have v : InModel M (twoVars z T) := by intro i; fin_cases i; exact hz; exact ht
  exact t.symm.trans (b.symm.trans
    ((Collapse.truth δ).homogeneous M H m.1 hd h _ _ v).symm)

theorem trace_of_name (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (hd : δ.toZFSet ∈ M) (cmp : Comparison s)
    {ψ : Form (Fin 2)} (hs : OrdSet (N M).carrier S) (u : Fixed s S)
    (d : Defined (N M) A S ψ) (hz : z ∈ M) (i k : s.Index) :
    z ∈ (s.images i).map A ↔ z ∈ (s.images k).map A := by
  obtain ⟨T,t,w⟩ := s.common_old cnt (sub M hs.1) hs.2 u
  exact (image_test m hd cmp d t hz i (w i)).trans
    (image_test m hd cmp d t hz k (w k)).symm

theorem image_old (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (supply : Cross.Supply M)
    (sc : SupercompactIn M δ) (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) (cmp : Comparison s)
    (ha : A ∈ (N M).carrier) (hz : z ∈ M) (i k : s.Index) :
    z ∈ (s.images i).map A ↔ z ∈ (s.images k).map A := by
  obtain ⟨_,a,b,d⟩ := parameter_at m cnt unb supply sc s r ord ha
  exact trace_of_name m cnt sc.2.1.1 cmp a b d hz i k

theorem image_member_old (s : OrdinaryTower M δ) (ha : OrdSet M A)
    (i : s.Index) (k : z ∈ (s.images i).map A) : z ∈ M := by
  have h := s.target i ((s.images i).trans _ ((s.images i).elem.maps ha.1) k)
  have o := s.image_ordinals i ha.1 ha.2 z k
  rw [← o.toZFSet_rank_eq] at h ⊢
  exact old_ordinal s.base h

theorem fixed_inner (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (supply : Cross.Supply M)
    (sc : SupercompactIn M δ) (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) (cmp : Comparison s)
    (ha : OrdSet (N M).carrier A) : Fixed s A := by
  have a : OrdSet M A := ⟨sub M ha.1,ha.2⟩
  intro i k
  ext z
  exact ⟨fun l => (image_old m cnt unb supply sc s r ord cmp ha.1
    (image_member_old s a i l) i k).mp l,fun l =>
      (image_old m cnt unb supply sc s r ord cmp ha.1 (image_member_old s a k l) i k).mpr l⟩

end
end UniversalDet.Foundations.Berkeley
