import VerificationMaster.Fixed
import Foundations.OneInput

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

open GHCode
theorem to_fixed (s : OrdinaryTower M δ) (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sc : SupercompactIn M δ) (reps : RepresentsAll s) (fixed : Fixed s Y)
    (hy : Y ∈ M) (o : Y.IsOrdinal) (a : A ∈ M) (q : A ⊆ Y)
    (test : Decision M δ.toZFSet Y A) : Fixed s A := by
  have h : OrdSet M A := ⟨a,fun _ l => o.mem (q l)⟩
  suffices sub : ∀ k l, (s.images k).map A ⊆ (s.images l).map A from
    fun k l => ZFSet.ext fun _ => ⟨fun i => sub k l i,fun i => sub l k i⟩
  intro k l x hx
  have ord := image_ordinal s m.1 h k hx
  rw [←ord.toZFSet_rank_eq] at hx ⊢
  have ha := old_ordinal s.base (s.target k ((s.images k).trans _ ((s.images k).elem.maps a) hx))
  have w : Expressible (fun _ (v : Fin 2 → Z) => ∀ i ∈ v 0, i ∈ v 1) := by firstOrder
  have v : InModel M ![A,Y] := by intro i; fin_cases i; exact a; exact hy
  have vals : ∀ i, x.rank.toZFSet ∈ (s.images i).map Y := by
    intro i
    rw [fixed i k]
    exact (w.transfer (s.images k).elem m.1.trans (s.images k).trans _ v).mp (fun _ l => q l) _ hx
  have ne : Y.Nonempty := by
    have c : Expressible (fun _ (v : Fin 1 → Z) => ∃ z ∈ v 0, z = z) := by firstOrder
    obtain ⟨z,hz,_⟩ := (c.transfer (s.images k).elem m.1.trans (s.images k).trans
      (fun _ => Y) (fun _ => hy)).mpr ⟨_,vals k,rfl⟩
    exact ⟨_,hz⟩
  let b := board s m cnt (sc.2.1.limit m.1 sc.1.le) hy o ne
  obtain ⟨f,hf,r⟩ := VerificationMaster.GH.represent b sc.2.1.1 reps ha vals
  have u := test _ _ (given m.1 hf) (stable b sc.2.1.1 reps hf ⟨_,r⟩)
  rcases (either m.1 (f := f)).mp u with p|p
  · have z : (b.score f l).toZFSet ∈ (s.images l).map A := (b.tests_iff true hf.1 a).mp p l
    rwa [r l] at z
  have z : (b.score f k).toZFSet ∉ (s.images k).map A := (b.tests_iff false hf.1 a).mp p k
  rw [r k] at z
  exact (z hx).elim

theorem countable_test (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (u : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (hy : Y ∈ M) (o : Y.IsOrdinal) (a : A ∈ M) (q : A ⊆ Y) :
    Decision M δ.toZFSet Y A ↔ GHCode.Canonical M A := by
  have t := Concrete.tower_theorem M m cnt u
  obtain ⟨s,h⟩ := t _ sc
  rw [Cross.canonical_iff m cnt u t.hereditary sc s h.1.reps ⟨a,fun _ l => o.mem (q l)⟩]
  exact ⟨to_fixed s m cnt sc h.1.reps (h.2.1 Y hy o) hy o a q,
    of_fixed s m cnt sc h.1.reps hy o a⟩

end
end VerificationMaster.GH
