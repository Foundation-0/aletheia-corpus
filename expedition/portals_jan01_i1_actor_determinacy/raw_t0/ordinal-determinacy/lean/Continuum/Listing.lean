import Continuum.ClubList
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet

theorem realize (g : IsFunc K C F) : ∃ f : Z → Z, F = graphOn K f := by
  have h : ∀ i : Z, ∃ y, i ∈ K → pair i y ∈ F := by
    intro i
    by_cases k : i ∈ K
    · obtain ⟨y,a,_⟩ := g.2 _ k
      exact ⟨y,fun _ => a⟩
    exact ⟨∅,fun a => (k a).elim⟩
  choose f p using h
  refine ⟨f,?_⟩
  ext z
  constructor
  · intro a
    obtain ⟨i,b,y,_,rfl⟩ := mem_prod.mp (g.1 a)
    exact pair_graphOn.mpr ⟨b,isFunc_unique g a (p _ b)⟩
  intro a
  obtain ⟨i,b,rfl⟩ := mem_graphOn.mp a
  exact p _ b

theorem dominates (o : K.IsOrdinal) (m : ∀ i ∈ K, f i ∈ K)
    (a : ∀ i ∈ K, ∀ j ∈ K, i ∈ j → f i ∈ f j) (u : i ∈ K) : i ⊆ f i := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro j h
    have v := o.isTransitive _ u h
    have l := a _ v _ u h
    rcases (o.mem v).mem_trichotomous (o.mem (m _ v)) with g|g|g
    · exact (o.mem (m _ u)).isTransitive _ l g
    · exact g.symm ▸ l
    exact (mem_irrefl _ (ih j h v g)).elim

structure Listing (M K C : Z) (f : Z → Z) : Prop where
  model : ModelsZF M
  dom : K ∈ M
  ord : K.IsOrdinal
  club : Omega.Closed K C
  cod : C ∈ M
  graph : graphOn K f ∈ M
  maps : ∀ i ∈ K, f i ∈ C
  inc : ∀ i ∈ K, ∀ j ∈ K, i ∈ j → f i ∈ f j
  onto : ∀ x ∈ C, ∃ i ∈ K, x = f i

theorem listing (m : ModelsZFC M) (k : Omega.Big M κ) (c : Omega.Club M κ C) :
    ∃ f, Listing M K₀ C f := by
  obtain ⟨F,h,g,v⟩ := list_exists m k c
  obtain ⟨f,rfl⟩ := realize g
  have w (i) (hi : i ∈ K₀) := v i hi (f i) (pair_graphOn.mpr ⟨hi,rfl⟩)
  have a (i) (hi : i ∈ K₀) := c.sub (w _ hi).1
  have o := isOrdinal_toZFSet κ
  have l (i) (hi : i ∈ K₀) (j) (hj : j ∈ K₀) (u : i ∈ j) : f i ∈ f j :=
    (w _ hj).2.1 _ hi _ (a _ hi) (take_pair.mpr ⟨pair_graphOn.mpr ⟨hi,rfl⟩,u⟩)
  refine ⟨f,m.1,k.card.1,o,(Omega.closed_iff c.mem).mpr c,c.mem,h,fun _ i => (w _ i).1,l,?_⟩
  intro x hx
  have s := c.sub hx
  by_contra n
  have bad (i) (hi : i ∈ K₀) : f i ∈ x := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      rcases (o.mem (a _ hi)).mem_trichotomous (o.mem s) with e|e|e
      · exact e
      · exact (n ⟨_,hi,e.symm⟩).elim
      apply False.elim
      refine (w _ hi).2.2 _ hx ?_ e
      intro j hj y _ p
      obtain ⟨q,b⟩ := take_pair.mp p
      rw [(pair_graphOn.mp q).2]
      exact ih _ b hj
  exact mem_irrefl _ (dominates o a l s (bad _ s))

end
end CanonicalContinuum.Cone
