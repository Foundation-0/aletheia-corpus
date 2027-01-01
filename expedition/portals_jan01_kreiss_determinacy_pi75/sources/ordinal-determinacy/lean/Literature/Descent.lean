import Literature.Law
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}



/-- A concrete measure in the ultrapower, restricted to the indicated
domain. Membership is tested on all internal representatives. -/
def Presented (D K L N B S U : Z) :=
  ∃ F, Family D K K F ∧ (AE N fun i => AE (ev F i) fun x => pair i x ∈ S) ∧
    ∀ A ∈ powers D L, ∀ C ∈ powers D (prod K K), CodesSet D L N B A C →
      (A ∈ U ↔ AE N fun i => AE (ev F i) fun x => pair i x ∈ C)

theorem on_product (m : ModelsZF D) (k : K ∈ D)
    (emb : Emb D (prod K K) K) (ua : TA.Square.UAAt D K)
    (u : IsMeasure D (prod K K) U) (v : IsMeasure D (prod K K) V) :
    ProductTest D (prod K K) (prod K K) U V := by
  obtain ⟨f,g,p⟩ := Reduction.compress m u (K := K) ⟨_,u.unit,fun _ e => e,emb⟩
  obtain ⟨r,t,q⟩ := Reduction.compress m v (K := K) ⟨_,v.unit,fun _ e => e,emb⟩
  have u' := push_measure m u k p.code (.of_all u p.small)
  have v' := push_measure m v k q.code (.of_all v q.small)
  exact Reduction.lift m u v k p q ((square_iff m u' v').mp ((ua_at_iff m k).mp ua _ _ u' v'))


namespace Window
variable (h : Window D K L N B S)
include h


theorem lift_measure (p : Presented D K L N B S U) :
    ∃ F U', Family D K K F ∧ IsMeasure D (prod K K) U' ∧ Rolls D N F U' ∧
      Tracks D L N B U U' ∧ AE U' fun z => z ∈ S := by
  obtain ⟨F,f,b,t⟩ := p
  have m := h.zf
  have s := h.cut
  obtain ⟨Y,u,r⟩ := rolled m h.base f
  refine ⟨F,Y,f,u,r,?_,(r _ (by model)).mpr b⟩
  intro A a C c l
  have k := (u.parts c).1
  exact (t _ a _ (u.onAlgebra c) l).mpr ((r _ (by model)).mp (AE.of_mem c))

theorem coordinate (f : Family D K K F) (g : Family D K K G)
    (u : IsMeasure D (prod K K) U) (v : IsMeasure D (prod K K) V)
    (r : Rolls D N F U) (s : Rolls D N G V)
    (b : AE V fun z => z ∈ S) (c : Coupling D (prod K K) (prod K K) U V Q P) :
    AE U (GoodAt S Q) := by
  have m := h.zf
  have y := h.cut
  have d := (c.marginal m u v (p := fun z => z ∈ S) (by model)).mpr b
  have e := sync m h.ord h.base f g u v r s c
  exact (d.and u e).mono u fun _ a t => t.1.and (c.row.atIndex a) t.2

theorem propagate (emb : Emb D (prod K K) K) (ua : TA.Square.UAAt D K)
    (u : IsMeasure D L U) (v : IsMeasure D L V)
    (p : Presented D K L N B S U) (q : Presented D K L N B S V) :
    ProductTest D L L U V := by
  have m := h.zf
  obtain ⟨F,X,f,x,r,k,d⟩ := h.lift_measure p
  obtain ⟨G,Y,g,y,s,l,e⟩ := h.lift_measure q
  obtain ⟨Q,P,c⟩ := on_product m (dom h.base) emb ua x y
  have a := h.coordinate f g x y r s e c
  have b := h.coordinate g f y x s r d (c.symm m x y)
  refine ⟨_,_,h.family c.row.1 v,h.family c.col.1 u,?_⟩
  intro E t
  have he := (mem_powers.mp t).1
  obtain ⟨R,hr,z⟩ := h.lift _ t
  have eq := c.flip m x y (E := fun i j => pair i j ∈ R) (by unfold Pred₂; model)
  have z' : Encodes D L N B (fun i j => pair j i ∈ E) (fun i j => pair j i ∈ R) :=
    fun i i' p p' s j j' q q' t => z _ j' _ q' t _ i' _ p' s
  have t₁ := h.transfer u x v c.row k a (p := fun i j => pair i j ∈ E)
    (q := fun i j => pair i j ∈ R) (by unfold Pred₂; model) (by unfold Pred₂; model) z
  have t₂ := h.transfer v y u c.col l b (by unfold Pred₂; model) (by unfold Pred₂; model) z'
  exact t₁.trans (Iff.trans eq t₂.symm)

end Window

end Propagation

end
end UniversalDet.Literature
