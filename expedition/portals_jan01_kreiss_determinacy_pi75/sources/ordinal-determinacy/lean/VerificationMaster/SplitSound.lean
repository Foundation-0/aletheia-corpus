import VerificationMaster.Arbitrary

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Iteration

theorem Branch.down (d : Base M P R) (h : Branch M omegaZ P R p X Y T a b)
    (k : relates R q p) : Branch M omegaZ P R q X Y T a b :=
  ⟨h.1.down d k,h.2.1.down d k,fun _ w _ c t => h.2.2 _ w _ c (d.chain t k)⟩

variable (d : Base M P R) (gen : Generic M P R g)
include d gen

theorem in_filter (ha : a ∈ M) (hx : X ∈ M) (hy : Y ∈ M) (ht : T ∈ M)
    (v : Graph g a X x) (path : Path (extension M g) omegaZ X Y T x) :
    ∃ r ∈ g, ∃ b ∈ M, Branch M omegaZ P R r X Y T a b := by
  obtain ⟨y,z,f,h⟩ := path
  obtain ⟨b,hb,w⟩ := nice d gen z f hy
  obtain ⟨i,k,c⟩ := graph_name d gen v ha hx
  obtain ⟨j,l,e⟩ := graph_name d gen w hb hy
  obtain ⟨u,t,r⟩ := level_event d gen ha hb hx hy ht v w h
  obtain ⟨q,a,ai,aj⟩ := gen.directed _ k _ l
  obtain ⟨s,sg,su,sq⟩ := gen.directed _ t _ a
  exact ⟨_,sg,b,hb,c.down d (d.chain sq ai),e.down d (d.chain sq aj),
    fun _ y _ o h => r _ y _ o (d.chain h su)⟩

theorem sound (hx : X ∈ M) (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M)
    (sp : Split M omegaZ P R X Y Z' T H) : Covers (extension M g) omegaZ X Y Z' T H := by
  intro x z f
  obtain ⟨a,ha,v⟩ := nice d gen z f hx
  constructor
  · intro b c
    obtain ⟨i,k,y,h,r⟩ := in_filter d gen ha hx hy ht v b
    obtain ⟨j,l,w,q,t⟩ := in_filter d gen ha hx hz hh v c
    obtain ⟨u,e,p,s⟩ := gen.directed _ k _ l
    exact (sp u (gen.cond _ e) a ha (r.1.down d p)).1 ⟨_,h,_,q,r.down d p,t.down d s⟩
  intro no
  obtain ⟨i,k,n⟩ := graph_name d gen v ha hx
  have c : Expressible (fun W (v : Option (Fin 9) → Z) =>
    (∃ b ∈ W, Branch W (v (some 0)) (v (some 1)) (v (some 2)) (v none)
      (v (some 3)) (v (some 4)) (v (some 6)) (v (some 8)) b) ∨
    ∃ b ∈ W, Branch W (v (some 0)) (v (some 1)) (v (some 2)) (v none)
      (v (some 3)) (v (some 5)) (v (some 7)) (v (some 8)) b) := by
    apply Expressible.disj
    · apply Expressible.bound; apply branch_code
    apply Expressible.bound; apply branch_code
  have m := c.sep d.model d.order.conditions ![omegaZ,P,R,X,Y,Z',T,H,a] (by
    intro j; fin_cases j; exact d.model.omega_mem; exact d.order.conditions; exact d.order.order
    exact hx; exact hy; exact hz; exact ht; exact hh; exact ha)
  obtain ⟨p,h,r⟩ := d.below gen m k (by
    intro q l t
    obtain ⟨r,h,u,s⟩ := (sp _ (gen.cond _ k) _ ha n).2 q l t
    exact ⟨_,mem_sep.mpr ⟨h,s⟩,u⟩)
  rcases (mem_sep.mp r).2 with ⟨b,e,t⟩|⟨b,e,t⟩
  · exact graph_path d gen h ha e hx hy ht t v
  exact (no (graph_path d gen h ha e hx hz hh t v)).elim

end
end VerificationMaster.Nice
