import Literature.Stop
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback
namespace CutTree
variable {E S O : Z}


def answer (K C R E s A : Z) := ∃ t ∈ C, pair s t ∈ R ∧ other K E s t A

def picked (D I K R E s : Z) :=
  (powers D I).sep (answer K (Cantor D) R E s)

theorem picked_old (m : ModelsZF D) (h : Hull H D) (k : K ∈ H) (c : Cantor D ∈ H)
    (i : powers D I ∈ H) (r : R ∈ H) (e : E ∈ H) (u : s ∈ H) :
    picked D I K R E s ∈ H := by
  have a := h.sub k
  have b := h.sub c
  have d := h.sub r
  have f := h.sub e
  have z := h.sub u
  have old : picked D I K R E s ∈ D := by
    apply Rel.sep m (h.sub i)
    unfold answer other
    model
  have p : Expressible (fun W (v : Option (Fin 6) → Z) =>
      ∀ A ∈ W, A ∈ v none ↔ A ∈ v (some 0) ∧
        answer (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5)) A) := by
    unfold answer other
    firstOrder
  apply h.unique p ![powers D I,K,Cantor D,R,E,s]
    (by intro j; fin_cases j; exact i; exact k; exact c; exact r; exact e; exact u) old
  intro X x
  change (∀ A ∈ D, A ∈ X ↔ A ∈ powers D I ∧ answer K (Cantor D) R E s A) ↔ _
  constructor
  · intro q
    ext A
    exact ⟨fun t => mem_sep.mpr ((q A (m.trans _ x t)).mp t),
      fun t => (q A (m.trans _ old t)).mpr (mem_sep.mp t)⟩
  rintro rfl A _
  exact mem_sep

theorem realize (w : ModelsZFC W) (lr : RealInner W D)
    (h : Hull H D) (k : K ∈ H) (c : Cantor D ∈ H) (l : powers D K ∈ H)
    (o : omegaZ ∈ H) (i : powers D I ∈ H)
    (sub : K ⊆ I) (g : Available D K) (a' : a ∈ K) :
    ∃ T ∈ H, T ⊆ powers D I ∧ Realizes I H T a := by
  have m := lr.1
  obtain ⟨R,r,E,e,t⟩ := into h k c l o g
  obtain ⟨s,u,v,z,no⟩ := stopped w lr h k c r e t a'
  refine ⟨_,picked_old m h k c i r e u,sep_subset,sub a',?_⟩
  intro A b q
  rw [picked,mem_sep,and_iff_right (mem_powers.mpr ⟨h.sub b,q⟩)]
  constructor
  · intro hA
    have d := m.intersection (h.sub b) (h.sub k)
    have hk := h.inter b k d
    have p : Expressible (fun _ (v : Option (Fin 6) → Z) =>
      v none ∈ v (some 0) ∧ pair (v (some 1)) (v none) ∈ v (some 2) ∧
        (side (v (some 3)) (v (some 4)) (v (some 1)) (v none) (v (some 5)) ∨
         other (v (some 3)) (v (some 4)) (v (some 1)) (v none) (v (some 5)))) := by
      unfold side other
      firstOrder
    obtain ⟨j,t',g'⟩ := t.2.1 _ v (A ∩ K) (mem_powers.mpr ⟨d,fun _ y => (mem_inter.mp y).2⟩)
    obtain ⟨y,f,b',r',l'⟩ := h.reflect p ![Cantor D,s,R,K,E,A ∩ K]
      (by intro n; fin_cases n; exact c; exact u; exact r; exact k; exact e; exact hk)
      ⟨j,m.trans _ (h.sub c) t',t',g'⟩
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
      ⟨j,m.trans _ (h.sub c) t',t',g'⟩
    exact Classical.byContradiction fun bad => no _ f b' r' ((l' _ a').mpr ⟨z,bad⟩)

end CutTree

end Pullback

end
end UniversalDet.Literature
