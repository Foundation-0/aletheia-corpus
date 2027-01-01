import SmallRange.Result

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Limit.Packing Literature.Reduction

theorem trace_eq (u : IsMeasure M I U) (D : Z) : U ∩ D = U ∩ powers D I := by
  ext X
  rw [mem_inter,mem_inter,mem_powers]
  exact and_congr_right fun h => (and_iff_left (u.parts h).2).symm

theorem trace_law (m : ModelsZF D) (s : D ⊆ M) (i : I ∈ D)
    (u : IsMeasure M I U) (t : U ∩ D ∈ D) : IsMeasure D I (U ∩ D) := by
  have p {A : Z} (a : A ∈ powers D I) : A ∈ powers M I :=
    mem_powers.mpr ⟨s (mem_powers.mp a).1,(mem_powers.mp a).2⟩
  refine ⟨⟨?_,mem_inter.mpr ⟨u.unit,i⟩,fun h => u.proper (mem_inter.mp h).1,
    ?_,?_,?_,?_⟩,t⟩
  · intro X h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_powers.mpr ⟨b,(u.parts a).2⟩
  · intro A h B l e
    exact mem_inter.mpr ⟨u.upward _ (mem_inter.mp h).1 _ (p l) e,(mem_powers.mp l).1⟩
  · intro A h B l
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨c,d⟩ := mem_inter.mp l
    exact mem_inter.mpr ⟨u.inter _ a _ c,m.intersection b d⟩
  · intro A a
    have d := (mem_powers.mp a).1
    exact (u.decides _ (p a)).imp (fun x => mem_inter.mpr ⟨x,d⟩)
      (fun x => mem_inter.mpr ⟨x,m.difference i d⟩)
  intro x h l
  exact mem_inter.mpr ⟨u.complete x (s h) (fun n => (mem_inter.mp (l n)).1),meet_mem m i t h l⟩

theorem carried (m : ModelsZF M) (t : Theta M K) (u : IsMeasure M I U)
    (s : Supported M K U) : Carried M U := by
  obtain ⟨X,h,b,e,G,g,f,y⟩ := s
  obtain ⟨x,q⟩ := u.nonempty h
  obtain ⟨i,d,_⟩ := y _ q
  have j := t.2.2.2.2 _ e ⟨i,d⟩
  have c := TA.pad_func (I := b) f q
  refine ⟨X,h,j.comp m (cantor_mem m)
    ⟨_,TA.pad_mem m (m.trans _ t.1 e) (u.parts h).1 g q,c,?_⟩⟩
  intro z k
  obtain ⟨a,l,r⟩ := y _ k
  exact ⟨_,l,ev_eq (isFunc_iff.mp c).2.1 (TA.pad_keeps l k r)⟩

theorem carried_of_trace (m : ModelsZF M) (t : Theta M K) (r : Regular M K)
    (o : I.IsOrdinal) (u : IsMeasure M I U) (a : A ∈ M) (s : A ⊆ K)
    (c : ChoiceIn (L M A)) (h : U ∩ L M A ∈ L M A) : Carried M U := by
  have d := L.model m a
  have j := L.all m a (dom u) o
  have f := trace_law d (Construct.subset _ _ _) j u h
  obtain ⟨κ,rfl,k,z,l⟩ := r
  have w := L.all m a k.1 (isOrdinal_toZFSet _)
  have b : CardinalIn (L M A) κ :=
    ⟨w,by rintro β e ⟨F,p,v⟩; exact k.2 β e ⟨F,Construct.subset _ _ _ p,v⟩⟩
  have p : Iteration.RegularBound (L M A) κ :=
    fun i e G q => l i e G (Construct.subset _ _ _ q)
  obtain ⟨X,g,β,e,F,y,v,q⟩ := section_support m a c b z p s f
  exact carried m t u ⟨X,(mem_inter.mp g).1,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr e,
    F,Construct.subset _ _ _ y,v,q⟩

def incidence (X F U : Z) := X.sep (fun i => ∃ y ∈ U, pair i y ∈ F)

theorem trace_mem (m : ModelsZF D) (i : I ∈ D) (u : IsMeasure M I U)
    (f : F ∈ D) (v : UniqueValues F) (s : Iteration.Covers X (powers D I) F)
    (t : incidence X F U ∈ D) : U ∩ D ∈ D := by
  have e : U ∩ D = (powers D I).sep (fun y => ∃ j ∈ incidence X F U, pair j y ∈ F) := by
    ext y
    rw [trace_eq u,mem_inter,mem_sep]
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨j,a,b⟩ := s _ k
      exact ⟨k,_,mem_sep.mpr ⟨a,_,h,b⟩,b⟩
    rintro ⟨h,j,a,b⟩
    obtain ⟨_,_,x,z⟩ := mem_sep.mp a
    exact ⟨(v z b) ▸ x,h⟩
  rw [e]
  apply Rel.sep m (m.power _ i)
  model

end
end VerificationMaster.SmallRange
