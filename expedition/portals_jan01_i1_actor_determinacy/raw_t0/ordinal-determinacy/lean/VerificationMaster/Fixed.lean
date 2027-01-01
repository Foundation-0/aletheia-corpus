import VerificationMaster.Stable

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

open GHCode
def Side (M F I A : Z) := 
  (Sieve.onClub (Sieve.inside M) I (fun s => ∃ a, Sieve.atGraph F s a ∧ a ∈ A) ∨
   Sieve.onClub (Sieve.inside M) I (fun s => ∃ a, Sieve.atGraph F s a ∧ a ∉ A))

def Decision (M D Y A : Z) :=
  ∀ F I, Sieve.testAt (Sieve.inside M) D Y F I → Sieve.stable (Sieve.inside M) D Y F → Side M F I A

theorem signed (m : ModelsZF M) (yes : Bool) :
    Sieve.onClub (Sieve.inside M) f.support (fun s => ∃ a, Sieve.atGraph f.graph s a ∧ sign yes a A) ↔
      Tests yes M f A := by
  constructor
  · rintro ⟨B,v,p⟩
    have c := (club_iff m f.inside).mp v
    refine ⟨B,c,?_⟩
    intro x h
    obtain ⟨y,r,k⟩ := p _ h
    exact mem_sep.mpr ⟨c.domain h,_,(pair_mem_prod.mp (f.fn.1 (at_iff.mp r))).2,at_iff.mp r,k⟩
  rintro ⟨B,v,p⟩
  refine ⟨B,(club_iff m f.inside).mpr v,?_⟩
  intro x h
  obtain ⟨_,y,_,r,k⟩ := mem_sep.mp (p h)
  exact ⟨y,at_iff.mpr r,k⟩

theorem either (m : ModelsZF M) :
    Side M f.graph f.support A ↔ Tests true M f A ∨ Tests false M f A :=
  or_congr (signed m true) (signed m false)

variable (s : OrdinaryTower M δ) (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
  (sc : SupercompactIn M δ) (reps : RepresentsAll s)
include m cnt sc reps

theorem of_fixed (hy : Y ∈ M) (o : Y.IsOrdinal) (a : A ∈ M) (fix : Fixed s A) :
    Decision M δ.toZFSet Y A := by
  intro F I p q
  have d := sc.2.1.1
  obtain ⟨f,v,rfl,rfl⟩ := parse m.1 d p
  have h : (∅ : Z) ∈ CountableIn M f.support :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (by simp),m.1.empty⟩,.inl (by simp)⟩
  obtain ⟨x,r,_⟩ := f.fn.2 _ h
  have ne : Y.Nonempty := ⟨x,(pair_mem_prod.mp (f.fn.1 r)).2⟩
  have lim := sc.2.1.limit m.1 sc.1.le
  let b := board s m cnt lim hy o ne
  have t := height_of_fixed s m cnt lim d reps a fix
  have u := (height_iff m.1 d).mp t _ hy o ne
  exact (either m.1 (f := f)).mpr ((bounded_iff b d reps).mp u f v.1 ((stable_iff b d reps v).mp q))
end
end VerificationMaster.GH
