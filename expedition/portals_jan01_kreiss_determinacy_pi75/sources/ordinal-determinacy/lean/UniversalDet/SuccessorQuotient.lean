import UniversalDet.SuccessorPrefix

/-!
# Quotient over a set prefix in one restoration

Use the full conditions extending to the prefix filter, with the
original, literal order. The generic is the original full filter.
The same set name still evaluates to the same value in this quotient.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {P R A S M g h X x y : Z}

def induced (R X : Z) := R ∩ prod X X

theorem imposed : relates (induced R X) x y ↔ relates R x y ∧ x ∈ X ∧ y ∈ X := by
  rw [induced,relates,mem_inter,pair_mem_prod]; rfl

theorem in_tail (π : Projection P R A S) (gen : Generic M P R g)
    (eq : h = g ∩ A) : g ⊆ tail P R A S h := by
  intro p k
  have hp := gen.cond _ k
  obtain ⟨q,hq,l,adm,_⟩ := π.proj _ hp
  exact mem_sep.mpr ⟨hp,q,eq ▸ mem_inter.mpr ⟨gen.upward _ k _ (π.sub hq) l,hq⟩,adm⟩

theorem tail_base (b : Base M P R) (a : Base M A S) (gen : Generic M A S h) :
    Base (extension M h) (tail P R A S h) (induced R (tail P R A S h)) := by
  have m := a.zf gen
  have sub := a.ground gen
  have k : tail P R A S h ∈ extension M h := by
    have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        ∃ q ∈ v (some 0), Admits (v (some 1)) (v (some 2)) (v (some 3)) (v none) q) := by
      unfold Admits relates
      firstOrder
    exact code.sep m (sub b.order.conditions) ![h,A,R,S] (by
      intro i; fin_cases i
      · exact a.generic_mem gen
      · exact sub a.order.conditions
      · exact sub b.order.order
      · exact sub a.order.order)
  refine ⟨m,k,m.intersection (sub b.order.order) (m.product k k),
    fun _ l => (mem_inter.mp l).2,fun _ l => imposed.mpr ⟨b.reflexive (sep_subset l),l,l⟩,?_⟩
  intro x y z l j
  obtain ⟨u,hx,_⟩ := imposed.mp l
  obtain ⟨v,_,hz⟩ := imposed.mp j
  exact imposed.mpr ⟨b.chain u v,hx,hz⟩

theorem tail_closed (m : ModelsZFC M) (b : Base M P R) (a : Base M A S)
    (π : Projection P R A S) (paste : Paste P R A S)
    (cp : LiteralClosed M P R) (ca : LiteralClosed M A S) (gen : Generic M A S h) :
    LiteralClosed (extension M h) (tail P R A S h) (induced R (tail P R A S h)) := by
  intro f hf dec
  let F : Play (Letter P) := fun i => ⟨(f i).val,sep_subset (f i).property⟩
  have mem := a.old (dc_zfc m) ca gen (eval_extension _ _) P b.order.conditions F hf
  obtain ⟨p,hp,l⟩ := joint_in_tail m b a π paste cp ca gen F mem
    (fun i => (imposed.mp (dec i)).1) (fun i => (f i).property)
  exact ⟨p,hp,fun i => imposed.mpr ⟨l i,hp,(f i).property⟩⟩

theorem tail_generic (b : Base M P R) (a : Base M A S) (π : Projection P R A S)
    (gen : Generic M P R g) (pre : Generic M A S h) (eq : h = g ∩ A) :
    Generic (extension M h) (tail P R A S h) (induced R (tail P R A S h)) g := by
  have cond := in_tail π gen eq
  refine ⟨gen.nonempty,fun _ k => cond k,
    fun _ k _ l u => gen.upward _ k _ (sep_subset l) (imposed.mp u).1,?_,?_⟩
  · intro p hp q hq
    obtain ⟨r,hr,l,j⟩ := gen.directed _ hp _ hq
    exact ⟨r,hr,imposed.mpr ⟨l,cond hr,cond hp⟩,imposed.mpr ⟨j,cond hr,cond hq⟩⟩
  intro F hF dense
  obtain ⟨t,ht,J,hJ,read⟩ := trace_set a pre (eval_extension _ _) hF b.order.conditions
  have hits : ∃ x ∈ g, x ∈ common M A P R t J := by
    apply b.meet gen (common_mem b a.order.conditions ht hJ)
    intro y hy
    obtain ⟨p,k,l⟩ := dense.2.1 _ (cond hy)
    obtain ⟨hp,q,hq,adm⟩ := mem_sep.mp (dense.1 _ k)
    obtain ⟨s,hs,e⟩ := (read _ hp).mp k
    obtain ⟨z,hz,zq,zs⟩ := pre.directed _ hq _ hs
    obtain ⟨u,hu,pu,_,lift⟩ := π.proj _ hp
    obtain ⟨r,hr,rp,rz⟩ := lift _ (pre.cond _ hz) (a.chain zq (adm _ hu pu))
    have rs := b.chain rz (π.incl _ (pre.cond _ hz) _ (pre.cond _ hs) zs)
    exact ⟨r,mem_sep.mpr ⟨hr,p,hp,s,pre.cond _ hs,_,fst_in b.model.trans (b.model.trans _ hJ e),
      rfl,e,rp,rs⟩,b.chain rp (imposed.mp l).1⟩
  obtain ⟨x,hx,e⟩ := hits
  obtain ⟨p,hp,s,hs,_,_,rfl,entry,xp,xs⟩ := (mem_sep.mp e).2
  have sh : s ∈ h := eq ▸ mem_inter.mpr ⟨gen.upward _ hx _ (π.sub hs) xs,hs⟩
  exact ⟨p,gen.upward _ hx _ hp xp,(read _ hp).mpr ⟨s,sh,entry⟩⟩

theorem quotient_world (b : Base M P R) (a : Base M A S)
    (gen : Generic M P R g) (pre : Generic M A S h) (eq : h = g ∩ A) :
    extension M g = extension (extension M h) g := by
  have m := b.zf gen
  have k : h ∈ extension M g := eq ▸ m.intersection (b.generic_mem gen)
    (b.ground gen a.order.conditions)
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hz
    exact (eval_extension _ _ _).mpr ⟨n,a.ground pre hn,rfl⟩
  intro hz
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hz
  obtain ⟨u,hu,rfl⟩ := (eval_extension _ _ _).mp hn
  exact val_mem m (b.generic_mem gen) (val_mem m k (b.ground gen hu))

end
end UniversalDet.Successor
