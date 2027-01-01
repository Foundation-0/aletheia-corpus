import Miller.Basic

/-! Greedy antichains for an internal forcing preorder. Choice in the
model supplies an ordinal enumeration. The binary recursion on that
ordinal, and its image in the forcing, both belong to the model. -/
namespace UniversalDet.Miller.Chain
noncomputable section
open ZFSet Forcing Iteration Search.Code
open MitchellChoice.Tri
variable {M P R p q I F Y S A i j t x : Z}

/-- A previously selected index blocks the current index exactly
when a common strengthening exists. All quantifiers are bounded. -/
def blocked : MitchellChoice.Tri.Rule := fun M t i _ Y =>
  ∃ F ∈ M, ∃ R ∈ M, t = pair F R ∧
    ∃ j ∈ i, j ∈ Y ∧ ∃ u ∈ M, ∃ v ∈ M, ∃ z ∈ M,
      pair i u ∈ F ∧ pair j v ∈ F ∧ pair z u ∈ R ∧ pair z v ∈ R

theorem coded : Coded blocked := by
  intro α t i x y
  unfold blocked
  firstOrder

theorem local_rule : LocalRule blocked M t I := by
  intro i _ _ _ _ _ Y _ Y' _ _ k
  unfold blocked
  refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun j =>
      and_congr_right fun hj => ?_
  exact and_congr_left fun _ => k j hj

theorem blocked_iff (b : Base M P R) (hf : F ∈ M)
    (hi : i ∈ I) (f : IsFunc I S F)
    (e : pair i x ∈ F) :
    blocked M (pair F R) i I Y ↔
      ∃ j ∈ i, j ∈ Y ∧ ∃ y, pair j y ∈ F ∧ Compatible R x y := by
  constructor
  · rintro ⟨_,_,_,_,eq,j,hj,k,u,_,v,_,z,_,a,c,d,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain rfl := (f.2 _ hi).unique a e
    exact ⟨j,hj,k,v,c,z,d,h⟩
  rintro ⟨j,hj,k,y,c,z,d,h⟩
  exact ⟨F,hf,R,b.order.order,rfl,j,hj,k,x,b.point (b.right d),y,b.point (b.right h),
    z,b.point (b.left d),e,c,d,h⟩

/-- An internal ordinal surjection already suffices in ZF. Use the
all-ones word as the input to the strict-past recursion. The output
at i is one precisely when no earlier accepted entry blocks i. -/
theorem greedy (b : Base M P R) (hs : S ∈ M) (sub : S ⊆ P)
    (hi : I ∈ M) (o : I.IsOrdinal) (hf : F ∈ M) (f : Onto I S F) :
    ∃ A ∈ M, A ⊆ S ∧ Antichain R A ∧ ∀ s ∈ S, ∃ a ∈ A, Compatible R s a := by
  have m := b.model
  obtain ⟨Y,hy,yi,h⟩ := solve m (m.ordered hf b.order.order) o hi
    (show I ⊆ I from fun _ u => u) coded local_rule hi
  have law (i) (u : i ∈ I) (x) (e : pair i x ∈ F) :
      i ∈ Y ↔ ¬ ∃ j ∈ i, j ∈ Y ∧ ∃ y, pair j y ∈ F ∧ Compatible R x y := by
    rw [h i u,blocked_iff b hf u f.1 e]
    exact ⟨fun v => v.mp u,fun z => iff_of_true u z⟩
  let A := S.sep fun x => ∃ i ∈ Y, pair i x ∈ F
  have ha : A ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
    exact code.sep m hs ![Y,F] (by intro j; fin_cases j; exact hy; exact hf)
  refine ⟨A,ha,sep_subset,?_,?_⟩
  · intro x hx y h₁ comp
    obtain ⟨_,i,u,e⟩ := mem_sep.mp hx
    obtain ⟨_,j,v,d⟩ := mem_sep.mp h₁
    rcases (o.mem (yi u)).mem_trichotomous (o.mem (yi v)) with r|r|r
    · obtain ⟨z,a,c⟩ := comp
      exact ((law _ (yi v) _ d).mp v ⟨i,r,u,x,e,z,c,a⟩).elim
    · subst j
      exact (f.1.2 _ (yi u)).unique e d
    exact ((law _ (yi u) _ e).mp u ⟨j,r,v,y,d,comp⟩).elim
  intro x hx
  obtain ⟨i,u,e⟩ := f.2 _ hx
  by_cases r : i ∈ Y
  · have z := b.reflexive (sub hx)
    exact ⟨x,mem_sep.mpr ⟨hx,i,r,e⟩,x,z,z⟩
  obtain ⟨j,_,v,y,d,c⟩ := not_not.mp (mt (law i u x e).mpr r)
  exact ⟨y,mem_sep.mpr ⟨(pair_mem_prod.mp (f.1.1 d)).2,j,v,d⟩,c⟩

/-- The maximality condition is on all of S, even if S also includes
conditions not extending p. -/
theorem maximal (m : ModelsZFC M) (b : Base M P R) (hs : S ∈ M) (sub : S ⊆ P) :
    ∃ A ∈ M, A ⊆ S ∧ Antichain R A ∧ ∀ s ∈ S, ∃ a ∈ A, Compatible R s a := by
  obtain ⟨I,hi,o,e,he⟩ := Listing.wellorder m.1 m.2 hs
  exact greedy b hs sub hi o he (Bounds.bijection e).1

theorem select (m : ModelsZFC M) (b : Base M P R) (hp : p ∈ P) (hs : S ∈ M)
    (sub : S ⊆ P) (dense : ∀ q ∈ P, relates R q p → ∃ s ∈ S, relates R s q) :
    ∃ A ∈ M, A ⊆ S ∧ Antichain R A ∧ Predense P R p A := by
  obtain ⟨A,ha,u,c,k⟩ := maximal m b hs sub
  refine ⟨A,ha,u,c,?_⟩
  intro q hq qp
  obtain ⟨s,v,sq⟩ := dense _ hq (b.chain qp (b.reflexive hp))
  obtain ⟨a,t,z,zs,za⟩ := k s v
  exact ⟨a,t,z,b.chain zs sq,za⟩

example (m : ModelsZFC M) (b : Base M P R) (hp : p ∈ P) (hs : S ∈ M)
    (sub : S ⊆ P) (dense : ∀ q ∈ P, relates R q p → ∃ s ∈ S, relates R s q) :
    ∃ A ∈ M, A ⊆ S ∧
      (∀ a ∈ A, ∀ d ∈ A, (∃ z, relates R z a ∧ relates R z d) → a = d) ∧
      ∀ q ∈ P, relates R q p → ∃ a ∈ A, ∃ z, relates R z q ∧ relates R z a :=
  select m b hp hs sub dense

end
end UniversalDet.Miller.Chain
