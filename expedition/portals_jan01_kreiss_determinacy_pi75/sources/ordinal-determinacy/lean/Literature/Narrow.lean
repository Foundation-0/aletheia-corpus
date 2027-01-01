import Literature.OrdinalValue
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
open Pullback.CutTree
namespace Narrow


structure Bound (D I X : Z) : Prop where
  old : X ∈ D
  trans : X.IsTransitive
  dom : I ∈ X
  omega : omegaZ ∈ X
  cantor : Cantor D ∈ X
  alg : powers D I ∈ X
  small : traces D I ∈ X
  lists : powers D (prod omegaZ (powers D I)) ∈ X
  plays : maps D omegaZ (Cantor D) ∈ X
  tabs : powers D (powers D I) ∈ X
  rels : powers D (prod (Cantor D) (Cantor D)) ∈ X
  fields : powers D (prod (Cantor D) I) ∈ X

theorem shrink (m : ModelsZF D) (b : Bound D I X) (sub : K ⊆ I) (g : Available D K) :
    ∃ R ∈ X, ∃ E ∈ X, game X K (Cantor D) (powers D K) omegaZ R E := by
  obtain ⟨R,r,E,e,u,w,t⟩ := g
  have c := cantor_mem m
  have i := m.trans _ b.old b.dom
  let R' := prod (Cantor D) (Cantor D) ∩ R
  let E' := prod (Cantor D) I ∩ E
  have a : R' ∈ X := b.trans _ b.rels (mem_powers.mpr
    ⟨m.intersection (m.product c c) r,fun _ z => (mem_inter.mp z).1⟩)
  have d : E' ∈ X := b.trans _ b.fields (mem_powers.mpr
    ⟨m.intersection (m.product c i) e,fun _ z => (mem_inter.mp z).1⟩)
  have h (x) (v : x ∈ Cantor D) (j) (l : j ∈ K) : pair x j ∈ E' ↔ pair x j ∈ E := by
    unfold E'
    rw [mem_inter,and_iff_right (pair_mem_prod.mpr ⟨v,sub l⟩)]
  refine ⟨_,a,_,d,?_,?_,?_⟩
  · obtain ⟨s,p,o⟩ := u
    exact ⟨_,p,fun _ z => (h _ p _ z).mpr (o _ z)⟩
  · intro s p A l
    obtain ⟨v,y,z,j⟩ := w _ p _ l
    refine ⟨_,y,mem_inter.mpr ⟨pair_mem_prod.mpr ⟨p,y⟩,z⟩,?_⟩
    rcases j with f|f
    · exact .inl fun _ k => by rw [h _ y _ k,h _ p _ k]; exact f _ k
    exact .inr fun _ k => by rw [h _ y _ k,h _ p _ k]; exact f _ k
  intro v y q z l n
  apply t _ y q (m.trans _ b.old z) l
  intro i a j b k s u t f r e
  have m := n _ a _ b k _ u _ f r e
  exact ⟨(mem_inter.mp m.1).2,(mem_inter.mp m.2).2⟩

theorem into_small (m : ModelsZF D) (b : Bound D I X) (h : Hull H X)
    (k : K ∈ H) (c : Cantor D ∈ H) (l : powers D K ∈ H)
    (o : omegaZ ∈ H) (s : K ⊆ I) (a : Available D K) :
    ∃ R ∈ H, ∃ E ∈ H, game D K (Cantor D) (powers D K) omegaZ R E := by
  have p : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ E ∈ W, game W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) E) := by
    apply Expressible.bound
    exact CutTree.code _ _ _ _ _ _
  obtain ⟨R,r,t⟩ := h.reflect p ![K,Cantor D,powers D K,omegaZ]
    (by intro i; fin_cases i; exact k; exact c; exact l; exact o) (shrink m b s a)
  obtain ⟨E,e,u,v,w⟩ := h.reflect (CutTree.code (some (0 : Fin 5)) (some 1) (some 2) (some 3) (some 4) none)
    ![K,Cantor D,powers D K,omegaZ,R]
    (by intro i; fin_cases i; exact k; exact c; exact l; exact o; exact r) t
  exact ⟨_,r,_,e,u,v,fun _ j _ y z => w _ j _ (b.trans _ b.plays (maps_iff.mpr ⟨y,z⟩)) z⟩

end Narrow

end Fusion

end
end UniversalDet.Literature
