import Foundations.HullSyntax

/-! Evaluation can be defined by a union of compatible tables.
The table admits exactly the stated constructors. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {i d e g f : Z}

theorem grow (h : Eval J W A R N F i x) (s : F ⊆ G) : Eval J W A R N G i x := by
  rcases h with a | a | ⟨d,b,c,n,l,k,j,p,v,q,e,u,r,t,y,z,a,h,b',w,l₁,l₂,f⟩ | ⟨d,b,c,j,w,h⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl ⟨d,b,c,n,l,k,j,p,v,q,e,u,r,t,y,z,a,h,b',w,s l₁,s l₂,f⟩))
  refine .inr (.inr (.inr ⟨d,b,c,j,w,?_⟩))
  intro n l
  obtain ⟨u,i,a,v,r,t,g⟩ := h _ l
  exact ⟨u,i,a,v,r,t,s g⟩

theorem within (k : F ∈ M) (h : Sound J W A R N F) : F ⊆ graph M J W A R N := by
  intro p b
  obtain ⟨i,u,x,v,rfl,_⟩ := h _ b
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,v⟩,_,k,h,b⟩

theorem sound : Sound J W A R N (graph M J W A R N) := by
  intro p b
  obtain ⟨F,k,h,f⟩ := (mem_sep.mp b).2
  obtain ⟨i,u,x,v,e,a⟩ := h _ f
  exact ⟨_,u,_,v,e,grow a (within k h)⟩

theorem unpack (b : pair i x ∈ graph M J W A R N) :
    Eval J W A R N (graph M J W A R N) i x := by
  obtain ⟨_,_,_,_,e,h⟩ := sound _ b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact h

theorem pack (m : ModelsZF M) (j : J ∈ M) (w : W ∈ M) (g : graph M J W A R N ∈ M)
    (u : i ∈ J) (v : x ∈ W) (h : Eval J W A R N (graph M J W A R N) i x) :
    pair i x ∈ graph M J W A R N := by
  have s : graph M J W A R N ⊆ insert (pair i x) (graph M J W A R N) :=
    fun _ e => mem_insert_iff.mpr (.inr e)
  refine within (m.adjoin (m.ordered (m.trans _ j u) (m.trans _ w v)) g) ?_ (mem_insert _ _)
  intro p b
  rcases mem_insert_iff.mp b with rfl | l
  · exact ⟨_,u,_,v,rfl,grow h s⟩
  obtain ⟨_,c,_,e,r,t⟩ := sound _ l
  exact ⟨_,c,_,e,r,grow t s⟩

theorem lt_right (a b : Z) : b.rank < (pair a b).rank :=
  (rank_lt_of_mem (show b ∈ ({a,b} : Z) from mem_pair.mpr (.inr rfl))).trans
    (rank_lt_of_mem (show ({a,b} : Z) ∈ pair a b by simp [pair]))

theorem lt_left (a b : Z) : a.rank < (pair a b).rank :=
  (rank_lt_of_mem (show a ∈ ({a,b} : Z) from mem_pair.mpr (.inl rfl))).trans
    (rank_lt_of_mem (show ({a,b} : Z) ∈ pair a b by simp [pair]))

end
end UniversalDet.Foundations.Hull
