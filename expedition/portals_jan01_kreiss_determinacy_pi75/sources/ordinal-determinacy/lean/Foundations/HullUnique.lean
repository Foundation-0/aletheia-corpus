import Foundations.HullEval

/-! The children of every term have smaller set rank. Thus the
union of all sound tables gives at most one value at each code. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {i d e g f : Z}

def Below (F i : Z) := ∀ u : Z, u.rank < i.rank → ∀ ⦃a b⦄,
  pair u a ∈ F → pair u b ∈ F → a = b

theorem compute_unique (r : R ⊆ ops M W) (n : UniqueValues N)
    (k : Below F (pair (natZ 2) d))
    (a : Compute omegaZ J W R N F d x) (b : Compute omegaZ J W R N F d y) : x = y := by
  obtain ⟨l,_,h,p,s,t,_,rfl,u,_,v,_,rfl,_,_,_,_,f,g,e⟩ := a
  obtain ⟨_,_,_,_,s',_,_,eq,_,_,_,_,eq',_,_,_,_,f',g',e'⟩ := b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain rfl := n s s'
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq'
  have lt := (lt_right l (pair u v)).trans (lt_right (natZ 2) _)
  obtain rfl := k _ ((lt_left u v).trans lt) f f'
  obtain rfl := k _ ((lt_right u v).trans lt) g g'
  exact isFunc_unique (book_iff.mp (r p)).2 e e'

theorem collect_unique (k : Below F (pair (natZ 3) f))
    (a : Collect omegaZ J W F f x) (b : Collect omegaZ J W F f y) : x = y := by
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp a.2.1
  obtain ⟨q,rfl⟩ := isFunc_iff_play.mp b.2.1
  apply congrArg playZ
  funext n
  apply Subtype.ext
  obtain ⟨_,_,_,_,i,h,r⟩ := a.2.2 _ (natZ_in_omega n)
  obtain ⟨_,_,_,_,j,l,s⟩ := b.2.2 _ (natZ_in_omega n)
  obtain rfl := isFunc_unique a.1 i j
  obtain rfl := (at_nat p n).mp h
  obtain rfl := (at_nat q n).mp l
  exact k _ ((lt_right _ _).trans ((rank_lt_of_mem i).trans (lt_right _ _))) r s

theorem deterministic (r : R ⊆ ops M W) (n : UniqueValues N)
    (k : Below F i) (a : Eval J W A R N F i x) (b : Eval J W A R N F i y) : x = y := by
  rcases a with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨d,_,rfl,h⟩ | ⟨d,_,rfl,h⟩ <;>
    rcases b with ⟨e,g⟩ | ⟨e,g⟩ | ⟨_,_,e,g⟩ | ⟨_,_,e,g⟩ <;>
    obtain ⟨t,p⟩ := pair_inj.mp e <;> apply natZ_inj.mp at t <;> try contradiction
  · exact p
  · exact h.trans g.symm
  · subst_vars
    exact compute_unique r n k h g
  · subst_vars
    exact collect_unique k h g

theorem unique (r : R ⊆ ops M W) (n : UniqueValues N) :
    UniqueValues (graph M J W A R N) := by
  intro i
  induction i using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h i ih =>
    intro x y a b
    exact deterministic r n ih (unpack a) (unpack b)

end
end UniversalDet.Foundations.Hull
