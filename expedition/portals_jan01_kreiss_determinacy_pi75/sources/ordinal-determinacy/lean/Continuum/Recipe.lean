import Continuum.Operations
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
open CanonicalContinuum.Coding UniversalDet.Search.Code
variable {D J H : Z}


theorem pairs {S : Z → Z → Prop} (h : D ⊆ prod X Y)
    (e : ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ D ↔ S x y) :
    (∃ x ∈ X, ∃ y ∈ Y, z = pair x y ∧ S x y) ↔ z ∈ D := by
  constructor
  · rintro ⟨x,a,y,b,rfl,k⟩
    exact (e _ a _ b).mpr k
  intro a
  obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (h a)
  exact ⟨x,i,y,j,rfl,(e _ i _ j).mp a⟩

theorem Def.incl (h : Def M T P) (m : ModelsZF M) : Def M T (inclusion P) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
    ∃ x ∈ v (some 0), ∃ y ∈ v (some 0), v none = pair x y ∧ ∀ z ∈ x, z ∈ y) := by firstOrder
  have b := (inclusion_base m h.1).order
  apply Def.by_members m b.order e (fun _ => P) (fun _ => h)
  intro z _
  apply pairs b.domain
  intro x i y j
  rw [inclusion,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)]

theorem cell_order (b : Board M I R K) (a : Def M T I) (r : Def M T R)
    (k : Def M T K) : Def M T (order I R K) := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ x ∈ v (some 0), ∃ y ∈ v (some 0), v none = pair x y ∧
      prior (v (some 1)) (v (some 2)) (v (some 3)) x y) := by
    unfold prior relates
    firstOrder
  have m := b.base.model
  apply Def.by_members m b.frame.order e ![prod I K,I,R,K] (by
    intro i; fin_cases i; exact a.product k m; exact a; exact r; exact k)
  exact fun _ _ => pairs b.frame.domain (fun _ _ _ _ => ordered)

theorem matches_test (b : Board M I R K) :
    Test I K I (prod I K) (order I R K) (space M (prod I K))
      (space M (space M (prod I K))) (space M K) X ↔ X ∈ poset M I R K I := by
  rw [whole_iff]
  constructor
  · rintro ⟨C,c,k,U,u,p,⟨s,t,w⟩,h⟩
    have r := (in_space.mp c).1
    have q : U = prod I C := by
      ext z
      by_cases v : z ∈ prod I K
      · obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp v
        rw [p _ hi _ hj,pair_mem_prod,and_iff_right hi,iff_true_intro hi,true_implies]
      refine iff_of_false (fun g => v ((in_space.mp u).1 g)) ?_
      intro g
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp g
      exact v (pair_mem_prod.mpr ⟨hi,r hj⟩)
    subst U
    exact ⟨C,(in_space.mp c).2,k,b.frame,(in_space.mp u).2,(in_space.mp u).1,
      (in_space.mp h).2,fun _ v => s _ v,t,w⟩
  rintro ⟨C,c,k,s⟩
  refine ⟨C,in_space.mpr ⟨fun _ h => k.1 _ h,c⟩,k,_,in_space.mpr ⟨s.cells,s.free⟩,?_,
    ⟨fun _ h => s.matrices h,s.total,s.det⟩,in_space.mpr ⟨s.matrices,s.body⟩⟩
  intro i hi j _
  rw [pair_mem_prod,and_iff_right hi,iff_true_intro hi,true_implies]

theorem recipe (b : Board M I R K) (a : Def M T I) (r : Def M T R)
    (k : Def M T K) : Def M T (poset M I R K I) := by
  have m := b.base.model
  have d := a.product k m
  have u := d.power m
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      Test (v (some 0)) (v (some 1)) (v (some 0)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v none)) := by
    unfold Test SplitTest Matrix.Agree Past relates Omega.Closed Omega.Unbounded Limit.NoLast
    firstOrder
  apply Def.by_members m (b.poset_mem a.1) e
    ![I,K,prod I K,order I R K,space M (prod I K),space M (space M (prod I K)),space M K] (by
      intro i; fin_cases i
      · exact a
      · exact k
      · exact d
      · exact cell_order b a r k
      · exact u
      · exact u.power m
      · exact k.power m)
  exact fun _ _ => matches_test b

end
end CanonicalContinuum.Definition
