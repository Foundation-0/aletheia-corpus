import Goldberg.Ordered

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


def Later (x y : Z) := left y ∈ left x ∨ (left y = left x ∧ right y ∈ right x)
def lexEdges (I : Z) := (prod (prod I I) (prod I I)).sep fun z => Later (left z) (right z)

theorem lex_old (m : ModelsZF D) (i : I ∈ D) : lexEdges I ∈ D := by
  have a := m.product i i
  apply Rel.sep m (m.product a a)
  unfold Later left right
  model

theorem lex_step (a : x ∈ prod I I) (b : y ∈ prod I I) :
    pair x y ∈ lexEdges I ↔ Later x y := by
  simp only [lexEdges,mem_sep,pair_mem_prod,a,b,left_pair,right_pair,true_and]

theorem both_coords (a : x ∈ prod I I) : left x ∈ I ∧ right x ∈ I ∧ pair (left x) (right x) = x := by
  obtain ⟨_,h,_,j,rfl⟩ := mem_prod.mp a
  rw [left_pair,right_pair]
  exact ⟨h,j,rfl⟩

theorem lex_total (o : I.IsOrdinal) (a : x ∈ prod I I) (b : y ∈ prod I I) :
    Later x y ∨ x = y ∨ Later y x := by
  obtain ⟨d,e,l⟩ := both_coords a
  obtain ⟨f,g,p⟩ := both_coords b
  rcases (o.mem d).mem_trichotomous (o.mem f) with w|w|w
  · exact .inr (.inr (.inl w))
  · rcases (o.mem e).mem_trichotomous (o.mem g) with u|u|u
    · exact .inr (.inr (.inr ⟨w,u⟩))
    · exact .inr (.inl (l.symm.trans ((congrArg₂ pair w u).trans p)))
    exact .inl (.inr ⟨w.symm,u⟩)
  exact .inl (.inl w)

theorem lex_trans (o : I.IsOrdinal) (a : x ∈ prod I I)
    (p : Later x y) (q : Later y z) : Later x z := by
  obtain ⟨d,e,_⟩ := both_coords a
  rcases p with u|⟨u,v⟩ <;> rcases q with r|⟨r,s⟩
  · exact .inl ((o.mem d).mem_trans r u)
  · exact .inl (r.symm ▸ u)
  · exact .inl (u ▸ r)
  exact .inr ⟨r.trans u,(o.mem e).mem_trans s v⟩

theorem lex_ordered (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) :
    Order D (prod I I) (lexEdges I) := by
  apply order_of_proper m (m.product i i) (lex_old m i)
  refine ⟨?_,?_,?_⟩
  · intro x a y b z c p q
    exact (lex_step a c).mpr (lex_trans o a ((lex_step a b).mp p) ((lex_step b c).mp q))
  · intro x a y b z c p q r
    rcases (lex_total o a b).resolve_left (fun l => p ((lex_step a b).mpr l)) with e|e
    · subst x; exact q r
    exact q ((lex_step b c).mpr (lex_trans o b e ((lex_step a c).mp r)))
  intro B t h
  have sub := (mem_powers.mp t).2
  have firsts : im B left ⊆ I := by
    intro z v
    obtain ⟨_,w,rfl⟩ := im_iff.mp v
    exact (both_coords (sub w)).1
  obtain ⟨x,_,e⟩ := h
  obtain ⟨l,w⟩ := Heights.minimum o firsts ⟨_,im_iff.mpr ⟨_,e,rfl⟩⟩
  obtain ⟨y,b,f⟩ := im_iff.mp l
  let C := B.sep fun z => left z = left y
  have seconds : im C right ⊆ I := by
    intro z v
    obtain ⟨_,u,rfl⟩ := im_iff.mp v
    exact (both_coords (sub (mem_sep.mp u).1)).2.1
  obtain ⟨j,v⟩ := Heights.minimum o seconds ⟨_,im_iff.mpr ⟨y,mem_sep.mpr ⟨b,rfl⟩,rfl⟩⟩
  obtain ⟨z,t',r⟩ := im_iff.mp j
  obtain ⟨zb,zy⟩ := mem_sep.mp t'
  refine ⟨_,sub zb,zb,?_⟩
  intro u a h p
  rcases (lex_step (sub zb) a).mp p with k|⟨k,t⟩
  · rw [zy,f] at k
    exact mem_irrefl _ (w _ (im_iff.mpr ⟨_,h,rfl⟩) k)
  rw [r] at t
  exact mem_irrefl _ (v _ (im_iff.mpr ⟨u,mem_sep.mpr ⟨h,k.trans zy⟩,rfl⟩) t)

end
end VerificationMaster.Goldberg
