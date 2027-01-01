import VerificationMaster.Paths

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

open Iteration
variable (d : Base M P R) (gen : Generic M P R g)
include d gen

theorem level_event (ha : a ∈ M) (hb : b ∈ M) (hx : X ∈ M) (hy : Y ∈ M) (ht : T ∈ M)
    (v : Graph g a X x) (w : Graph g b Y y)
    (h : ∀ i ∈ omegaZ, ∃ s ∈ extension M g, ∃ t ∈ extension M g, Node X Y i s t ∧
      (∀ z ∈ s, z ∈ x) ∧ (∀ z ∈ t, z ∈ y) ∧ pair s t ∈ T) :
    ∃ p ∈ g, Always P R p (fun q i => Level M P R q X Y T a b i) := by
  apply lower d gen
  · have c : Expressible (fun W (v : Option (Fin 8) → Z) =>
        ∃ i ∈ v (some 0), ¬∃ r ∈ v (some 1), relates (v (some 2)) r (v none) ∧
          Level W (v (some 1)) (v (some 2)) r (v (some 3)) (v (some 4)) (v (some 5))
            (v (some 6)) (v (some 7)) i) := by
      unfold relates
      apply Expressible.bounded
      apply Expressible.neg
      apply Expressible.bounded
      apply Expressible.conj
      · firstOrder
      apply level_code
    exact c.sep d.model d.order.conditions ![omegaZ,P,R,X,Y,T,a,b] (by
      intro i; fin_cases i; exact d.model.omega_mem; exact d.order.conditions; exact d.order.order
      exact hx; exact hy; exact ht; exact ha; exact hb)
  intro i k q hq
  obtain ⟨s,_,t,_,n,e,f,c⟩ := h _ k
  obtain ⟨r,j,r'⟩ := decide_all d gen v k n.1 e
  obtain ⟨u,l,u'⟩ := decide_all d gen w k n.2 f
  obtain ⟨p,a,t₁,t₂⟩ := gen.directed _ j _ l
  obtain ⟨z,b,zz,zp⟩ := gen.directed _ hq _ a
  have st := d.model.trans _ ht c
  exact ⟨_,gen.cond _ b,zz,_,fst_in d.model.trans st,_,snd_in d.model.trans st,n,
    r'.down d (d.chain zp t₁),u'.down d (d.chain zp t₂),c⟩

theorem from_path (ha : a ∈ M) (hx : X ∈ M) (hy : Y ∈ M) (ht : T ∈ M)
    (v : Graph g a X x) (path : Path (extension M g) omegaZ X Y T x) (hp : p ∈ g) :
    ∃ r ∈ P, relates R r p ∧ ∃ b ∈ M, Branch M omegaZ P R r X Y T a b := by
  obtain ⟨y,z,f,h⟩ := path
  obtain ⟨b,hb,w⟩ := nice d gen z f hy
  obtain ⟨i,k,c⟩ := graph_name d gen v ha hx
  obtain ⟨j,l,e⟩ := graph_name d gen w hb hy
  obtain ⟨u,t,r⟩ := level_event d gen ha hb hx hy ht v w h
  obtain ⟨q,a,ai,aj⟩ := gen.directed _ k _ l
  obtain ⟨s,g,su,sp⟩ := gen.directed _ t _ hp
  obtain ⟨z,b',zq,zs⟩ := gen.directed _ a _ g
  exact ⟨z,gen.cond _ b',d.chain zs sp,b,hb,c.down d (d.chain zq ai),e.down d (d.chain zq aj),
    fun _ y _ o h => r _ y _ o (d.chain h (d.chain zs su))⟩

end
end VerificationMaster.Nice
