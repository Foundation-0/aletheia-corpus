import Foundations.PovedaProjected

/-! Factor the extension at its projected filter. Read each new dense
set of the quotient by a ground forcing table. A simultaneous lift
strengthens both the full condition and the condition reading an entry. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def jointTable (M P Q U K t J : Z) :=
  P.sep fun x => ∃ p ∈ P, ∃ s ∈ Q, ∃ z ∈ M, z = pair t p ∧ pair z s ∈ J ∧ EndExtends K p x ∧
    ∃ y ∈ Q, Restricts U x y ∧ EndExtends K s y

theorem jointTable_mem (m : ModelsZF M) (hp : P ∈ M) (hq : Q ∈ M) (hu : U ∈ M)
    (hk : K ∈ M) (ht : t ∈ M) (hj : J ∈ M) : jointTable M P Q U K t J ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 6) → Z) =>
      ∃ p ∈ v (some 0), ∃ s ∈ v (some 1),
        ∃ z ∈ W, z = pair (v (some 3)) p ∧ pair z s ∈ v (some 2) ∧ EndExtends (v (some 4)) p (v none) ∧
        ∃ y ∈ v (some 1), Restricts (v (some 5)) (v none) y ∧ EndExtends (v (some 4)) s y) := by
    unfold EndExtends Restricts
    firstOrder
  exact c.sep m hp ![P,Q,J,t,K,U] (by
    intro i; fin_cases i; exact hp; exact hq; exact hj; exact ht; exact hk; exact hu)

theorem factor_base (b : Base M P (endSteps K P)) (d : Base M Q (endSteps K Q))
    (hu : U ∈ M) (hk : K ∈ M) (pre : Generic M Q (endSteps K Q) H) :
    Base (extension M H) (preimage P U H) (induced (endSteps K P) (preimage P U H)) := by
  have m := d.zf pre
  exact Fixed.induced_base (step_base m (d.ground pre hk) (d.ground pre b.order.conditions))
    (preimage_mem m (d.ground pre b.order.conditions) (d.ground pre hu) (d.generic_mem pre)) sep_subset

theorem factor_generic (b : Base M P (endSteps K P)) (d : Base M Q (endSteps K Q))
    (hu : U ∈ M) (hk : K ∈ M) (l : Lifts K U P Q)
    (gen : Generic M P (endSteps K P) G) (pre : Generic M Q (endSteps K Q) H)
    (eq : H = projected K U Q G) :
    Generic (extension M H) (preimage P U H) (induced (endSteps K P) (preimage P U H)) G := by
  have cond : G ⊆ preimage P U H := by
    intro p hp
    exact preimage_iff.mpr ⟨gen.cond _ hp,by rw [eq]; exact projects d l gen hp⟩
  refine ⟨gen.nonempty,fun _ v => cond v,
    fun _ k _ e r => gen.upward _ k _ (preimage_iff.mp e).1 (Successor.imposed.mp r).1,?_,?_⟩
  · intro p hp q hq
    obtain ⟨r,hr,u,v⟩ := gen.directed _ hp _ hq
    exact ⟨_,hr,Successor.imposed.mpr ⟨u,cond hr,cond hp⟩,Successor.imposed.mpr ⟨v,cond hr,cond hq⟩⟩
  intro F hF dense
  obtain ⟨t,ht,J,hJ,read⟩ := trace_set d pre (eval_extension _ _) hF b.order.conditions
  have hit : ∃ x ∈ G, x ∈ jointTable M P Q U K t J := by
    apply b.meet gen (jointTable_mem b.model b.order.conditions d.order.conditions hu hk ht hJ)
    intro y hy
    obtain ⟨p,k,u⟩ := dense.2.1 _ (cond hy)
    obtain ⟨hp,q⟩ := preimage_iff.mp (dense.1 _ k)
    obtain ⟨s,hs,e⟩ := (read _ hp).mp k
    obtain ⟨z,hz,zq,zs⟩ := pre.directed _ q _ hs
    obtain ⟨r,hr,rp,er⟩ := l.lift hp (pre.cond _ hz) (end_step.mp zq).2.2
    have a : Restricts U r z := by rw [← er]; exact trace
    exact ⟨_,mem_sep.mpr ⟨hr,_,hp,_,pre.cond _ hs,_,b.model.ordered ht (b.point hp),rfl,e,rp,_,pre.cond _ hz,a,(end_step.mp zs).2.2⟩,
      b.chain (end_step.mpr ⟨hr,hp,rp⟩) (Successor.imposed.mp u).1⟩
  obtain ⟨x,hx,k⟩ := hit
  obtain ⟨p,hp,s,hs,_,_,rfl,e,u,y,hy,z,v⟩ := (mem_sep.mp k).2
  have a : s ∈ H := by
    rw [eq]
    exact mem_sep.mpr ⟨hs,_,hx,_,hy,z,v⟩
  exact ⟨_,gen.upward _ hx _ hp (end_step.mpr ⟨gen.cond _ hx,hp,u⟩),(read _ hp).mpr ⟨_,a,e⟩⟩

theorem factor_world (b : Base M P (endSteps K P)) (d : Base M Q (endSteps K Q))
    (hu : U ∈ M) (hk : K ∈ M) (gen : Generic M P (endSteps K P) G)
    (pre : Generic M Q (endSteps K Q) H) (eq : H = projected K U Q G) :
    extension M G = extension (extension M H) G := by
  have m := b.zf gen
  have a := b.ground gen
  have h : H ∈ extension M G := by
    rw [eq]
    exact projected_mem m (a hk) (a hu) (a d.order.conditions) (b.generic_mem gen)
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
    exact (eval_extension _ _ _).mpr ⟨_,d.ground pre hn,rfl⟩
  exact fun k => evaluations_subset (eval_extension _ _) m
    (evaluations_subset (eval_extension _ _) m (b.ground gen) h) (b.generic_mem gen) k

end
end UniversalDet.Foundations.Poveda
