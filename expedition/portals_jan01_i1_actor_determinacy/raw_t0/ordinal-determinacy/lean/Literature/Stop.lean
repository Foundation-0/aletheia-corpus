import Literature.CutTree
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

open Search.Code.Foundation

def surviving (D R E a : Z) :=
  (prod (Cantor D) (Cantor D)).sep (fun z => z ∈ R ∧ pair (left z) a ∈ E)

theorem edge (s' : s ∈ Cantor D) (t' : t ∈ Cantor D) :
    pair s t ∈ surviving D R E a ↔ pair s t ∈ R ∧ pair s a ∈ E := by
  simp only [surviving,mem_sep,pair_mem_prod,s',t',left_pair,true_and]

theorem absolute (w : ModelsZFC W) (lr : RealInner W D)
    (g : wins D K (Cantor D) omegaZ R E) (a' : a ∈ K) :
    NoPath W (Cantor D) (surviving D R E a) := by
  intro q v p
  have m := lr.1
  have f := play_isFunc q
  have c := cantor_mem m
  have old := Reduction.list_real w lr
    (image_fn m c (f := fun x => x) (by model) (fun _ r => r) (fun _ r => ⟨_,r,rfl⟩)) v f
  apply g a a' _ old f
  intro i a j _ u s _ t _ r e
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain rfl := (succ_iff n _).mp u
  have se : s = (q n).val := ((seqZ_apply _ n _).mp r).symm
  have te : t = (q (n+1)).val := ((seqZ_apply _ (n+1) _).mp e).symm
  rw [se,te]
  exact (edge (q n).property (q (n+1)).property).mp (p n)

theorem stopped (w : ModelsZFC W) (lr : RealInner W D)
    (h : Hull H D) (k : K ∈ H) (c : Cantor D ∈ H) (r : R ∈ H) (e : E ∈ H)
    (g : game D K (Cantor D) (powers D K) omegaZ R E) (a' : a ∈ K) :
    ∃ s ∈ H, s ∈ Cantor D ∧ pair s a ∈ E ∧
      ∀ t ∈ H, t ∈ Cantor D → pair s t ∈ R → pair t a ∉ E := by
  have m := lr.1
  have ka := m.trans _ (h.sub k) a'
  have rd := h.sub r
  have ed := h.sub e
  have cd := h.sub c
  have sr : surviving D R E a ∈ D := by
    apply Rel.sep m (m.product cd cd)
    unfold left
    model
  have gd := Reduction.external_good w lr cd sr (absolute w lr g.2.2 a')
  have q : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      v none ∈ v (some 0) ∧ ∀ a ∈ v (some 1), pair (v none) a ∈ v (some 2)) := by firstOrder
  obtain ⟨s,l,i,z⟩ := g.1.elim (fun y t => h.reflect q ![Cantor D,K,E]
    (by intro j; fin_cases j; exact c; exact k; exact e) ⟨y,m.trans _ cd t.1,t⟩)
  obtain ⟨u,b,j⟩ := (good_iff.mp (gd i)).2
  let p := fun u => u ∈ D ∧ ∃ s ∈ H, s ∈ Cantor D ∧ pair s a ∈ E ∧
    Label D (Cantor D) (surviving D R E a) s u
  obtain ⟨v,⟨d,s,l,i,t,z⟩,no⟩ := ZFSet.mem_wf.has_min {u | p u} ⟨_,b,_,l,i,z _ a',j⟩
  refine ⟨_,l,i,t,?_⟩
  intro y w c r k
  obtain ⟨x,j,b⟩ := z.next i d c ((edge i c).mpr ⟨r,t⟩)
  exact no _ ⟨m.trans _ d j,_,w,c,k,b⟩ j

end CutTree

end Pullback

end
end UniversalDet.Literature
