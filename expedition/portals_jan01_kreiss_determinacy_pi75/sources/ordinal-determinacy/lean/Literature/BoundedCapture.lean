import Literature.Narrow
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

open Search.Code.Foundation

theorem stop_small (w : ModelsZFC W) (lr : RealInner W D)
    (b : Bound D I X) (h : Hull H X) (k : K ∈ H) (c : Cantor D ∈ H) (r : R ∈ H) (e : E ∈ H)
    (g : game D K (Cantor D) (powers D K) omegaZ R E) (a' : a ∈ K) :
    ∃ s ∈ H, s ∈ Cantor D ∧ pair s a ∈ E ∧
      ∀ t ∈ H, t ∈ Cantor D → pair s t ∈ R → pair t a ∉ E := by
  have m := lr.1
  have inside {x} (a : x ∈ H) := m.trans _ b.old (h.sub a)
  have ka := m.trans _ (inside k) a'
  have rd := inside r
  have ed := inside e
  have cd := inside c
  have sr : surviving D R E a ∈ D := by
    apply Rel.sep m (m.product cd cd)
    unfold left
    model
  have gd := Reduction.external_good w lr cd sr (absolute w lr g.2.2 a')
  have q : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      v none ∈ v (some 0) ∧ ∀ a ∈ v (some 1), pair (v none) a ∈ v (some 2)) := by firstOrder
  obtain ⟨s,l,i,z⟩ := g.1.elim (fun y t => h.reflect q ![Cantor D,K,E]
    (by intro j; fin_cases j; exact c; exact k; exact e) ⟨y,h.trans _ (h.sub c) t.1,t⟩)
  obtain ⟨u,b,j⟩ := (good_iff.mp (gd i)).2
  let p := fun u => u ∈ D ∧ ∃ s ∈ H, s ∈ Cantor D ∧ pair s a ∈ E ∧
    Label D (Cantor D) (surviving D R E a) s u
  obtain ⟨v,⟨d,s,l,i,t,z⟩,no⟩ := ZFSet.mem_wf.has_min {u | p u} ⟨_,b,_,l,i,z _ a',j⟩
  refine ⟨_,l,i,t,?_⟩
  intro y w c r k
  obtain ⟨x,j,b⟩ := z.next i d c ((edge i c).mpr ⟨r,t⟩)
  exact no _ ⟨m.trans _ d j,_,w,c,k,b⟩ j


theorem picked_small (m : ModelsZF D) (bnd : Bound D I X) (h : Hull H X) (k : K ∈ H) (c : Cantor D ∈ H)
    (i : powers D I ∈ H) (r : R ∈ H) (e : E ∈ H) (u : s ∈ H) :
    picked D I K R E s ∈ H := by
  have inside {x} (a : x ∈ H) := m.trans _ bnd.old (h.sub a)
  have a := inside k
  have b := inside c
  have d := inside r
  have f := inside e
  have z := inside u
  have old : picked D I K R E s ∈ D := by
    apply Rel.sep m (inside i)
    unfold answer other
    model
  have p : Expressible (fun W (v : Option (Fin 6) → Z) =>
      ∀ A ∈ W, A ∈ v none ↔ A ∈ v (some 0) ∧
        answer (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5)) A) := by
    unfold answer other
    firstOrder
  have bx : picked D I K R E s ∈ X := bnd.trans _ bnd.tabs (mem_powers.mpr ⟨old,sep_subset⟩)
  apply h.unique p ![powers D I,K,Cantor D,R,E,s]
    (by intro j; fin_cases j; exact i; exact k; exact c; exact r; exact e; exact u) bx
  intro Z' x
  change (∀ A ∈ X, A ∈ Z' ↔ A ∈ powers D I ∧ answer K (Cantor D) R E s A) ↔ _
  constructor
  · intro q
    ext A
    exact ⟨fun t => mem_sep.mpr ((q A (h.trans _ x t)).mp t),
      fun t => (q A (h.trans _ bx t)).mpr (mem_sep.mp t)⟩
  rintro rfl A _
  exact mem_sep

theorem realize_small (w : ModelsZFC W) (lr : RealInner W D)
    (bnd : Bound D I X) (h : Hull H X) (k : K ∈ H) (c : Cantor D ∈ H) (l : powers D K ∈ H)
    (o : omegaZ ∈ H) (i : powers D I ∈ H)
    (sub : K ⊆ I) (g : Available D K) (a' : a ∈ K) :
    ∃ T ∈ H, T ⊆ powers D I ∧ Realizes I H T a := by
  have m := lr.1
  obtain ⟨R,r,E,e,t⟩ := into_small m bnd h k c l o sub g
  obtain ⟨s,u,v,z,no⟩ := stop_small w lr bnd h k c r e t a'
  refine ⟨_,picked_small m bnd h k c i r e u,sep_subset,sub a',?_⟩
  intro A b q
  rw [picked,mem_sep,and_iff_right (mem_powers.mpr ⟨m.trans _ bnd.old (h.sub b),q⟩)]
  constructor
  · intro hA
    have d := m.intersection (m.trans _ bnd.old (h.sub b)) (m.trans _ bnd.old (h.sub k))
    have hk := h.inter b k (h.trans _ (h.sub i) (mem_powers.mpr ⟨d,fun _ y => q (mem_inter.mp y).1⟩))
    have p : Expressible (fun _ (v : Option (Fin 6) → Z) =>
      v none ∈ v (some 0) ∧ pair (v (some 1)) (v none) ∈ v (some 2) ∧
        (side (v (some 3)) (v (some 4)) (v (some 1)) (v none) (v (some 5)) ∨
         other (v (some 3)) (v (some 4)) (v (some 1)) (v none) (v (some 5)))) := by
      unfold side other
      firstOrder
    obtain ⟨j,t',g'⟩ := t.2.1 _ v (A ∩ K) (mem_powers.mpr ⟨d,fun _ y => (mem_inter.mp y).2⟩)
    obtain ⟨y,f,b',r',l'⟩ := h.reflect p ![Cantor D,s,R,K,E,A ∩ K]
      (by intro n; fin_cases n; exact c; exact u; exact r; exact k; exact e; exact hk)
      ⟨j,h.trans _ (h.sub c) t',t',g'⟩
    have j' : other K E s y (A ∩ K) := l'.resolve_left fun l =>
      no _ f b' r' ((l _ a').mpr ⟨z,mem_inter.mpr ⟨hA,a'⟩⟩)
    exact ⟨y,b',r',fun x hx => by simpa only [mem_inter,hx,and_true] using j' x hx⟩
  · rintro ⟨j,t',g'⟩
    have p : Expressible (fun _ (v : Option (Fin 6) → Z) =>
      v none ∈ v (some 0) ∧ pair (v (some 1)) (v none) ∈ v (some 2) ∧
        other (v (some 3)) (v (some 4)) (v (some 1)) (v none) (v (some 5))) := by
      unfold other
      firstOrder
    obtain ⟨y,f,b',r',l'⟩ := h.reflect p ![Cantor D,s,R,K,E,A]
      (by intro n; fin_cases n; exact c; exact u; exact r; exact k; exact e; exact b)
      ⟨j,h.trans _ (h.sub c) t',t',g'⟩
    exact Classical.byContradiction fun bad => no _ f b' r' ((l' _ a').mpr ⟨z,bad⟩)



end Narrow

end Fusion

end
end UniversalDet.Literature
