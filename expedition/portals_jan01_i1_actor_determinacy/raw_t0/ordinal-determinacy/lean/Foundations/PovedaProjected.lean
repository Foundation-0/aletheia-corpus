import Foundations.PovedaProjection

/-! The filter induced by the exact trace map, including its full
union. Neither poset is assumed to have a greatest condition. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem end_step : relates (endSteps K P) a b ↔ a ∈ P ∧ b ∈ P ∧ EndExtends K b a := by
  rw [relates,endSteps,pair_filterPairs,pair_mem_prod,and_assoc]

theorem trace_step (l : Lifts K U P Q) (h : relates (endSteps K P) a b) :
    relates (endSteps K Q) (a ∩ U) (b ∩ U) := by
  obtain ⟨ha,hb,i,r⟩ := end_step.mp h
  refine end_step.mpr ⟨l.maps ha,l.maps hb,?_,?_⟩
  · exact fun _ k => mem_inter.mpr ⟨i _ (mem_inter.mp k).1,(mem_inter.mp k).2⟩
  exact fun _ k v _ e w =>
    mem_inter.mpr ⟨r _ (mem_inter.mp k).1 v _ (mem_inter.mp e).1 w,(mem_inter.mp e).2⟩

def projected (K U Q G : Z) :=
  Q.sep fun b => ∃ a ∈ G, ∃ c ∈ Q, Restricts U a c ∧ EndExtends K b c

theorem projected_mem (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M)
    (hq : Q ∈ M) (hg : G ∈ M) : projected K U Q G ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ a ∈ v (some 0), ∃ c ∈ v (some 1), Restricts (v (some 2)) a c ∧
        EndExtends (v (some 3)) (v none) c) := by
    unfold Restricts EndExtends
    firstOrder
  exact c.sep m hq ![G,Q,U,K] (by intro i; fin_cases i; exact hg; exact hq; exact hu; exact hk)

theorem projected_iff : b ∈ projected K U Q G ↔
    ∃ a ∈ G, relates (endSteps K Q) (a ∩ U) b := by
  constructor
  · intro h
    obtain ⟨k,a,ha,c,hc,e,l⟩ := mem_sep.mp h
    exact ⟨_,ha,by rw [trace.unique e]; exact end_step.mpr ⟨hc,k,l⟩⟩
  rintro ⟨a,ha,t⟩
  obtain ⟨p,q,l⟩ := end_step.mp t
  exact mem_sep.mpr ⟨q,_,ha,_,p,trace,l⟩

theorem projects (b : Base M Q (endSteps K Q)) (l : Lifts K U P Q)
    (gen : Generic M P (endSteps K P) G) (ha : a ∈ G) : a ∩ U ∈ projected K U Q G :=
  projected_iff.mpr ⟨_,ha,b.reflexive (l.maps (gen.cond _ ha))⟩

def preimage (P U D : Z) := P.sep fun a => ∃ b ∈ D, Restricts U a b

theorem preimage_mem (m : ModelsZF M) (hp : P ∈ M) (hu : U ∈ M) (hd : D ∈ M) :
    preimage P U D ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ b ∈ v (some 0), Restricts (v (some 1)) (v none) b) := by
    unfold Restricts
    firstOrder
  exact c.sep m hp ![D,U] (by intro i; fin_cases i; exact hd; exact hu)

theorem preimage_iff : a ∈ preimage P U D ↔ a ∈ P ∧ a ∩ U ∈ D := by
  constructor
  · intro h
    obtain ⟨u,b,hb,e⟩ := mem_sep.mp h
    exact ⟨u,by rwa [trace.unique e]⟩
  exact fun h => mem_sep.mpr ⟨h.1,_,h.2,trace⟩

theorem generic_projected (b : Base M P (endSteps K P)) (d : Base M Q (endSteps K Q))
    (hu : U ∈ M) (l : Lifts K U P Q) (gen : Generic M P (endSteps K P) G) :
    Generic M Q (endSteps K Q) (projected K U Q G) := by
  refine ⟨?_,fun _ v => (mem_sep.mp v).1,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := gen.nonempty
    exact ⟨_,projects d l gen ha⟩
  · intro x hx y _ r
    obtain ⟨a,ha,k⟩ := projected_iff.mp hx
    exact projected_iff.mpr ⟨_,ha,d.chain k r⟩
  · intro x hx y hy
    obtain ⟨a,ha,k⟩ := projected_iff.mp hx
    obtain ⟨c,hc,r⟩ := projected_iff.mp hy
    obtain ⟨p,hp,u,v⟩ := gen.directed _ ha _ hc
    exact ⟨_,projects d l gen hp,d.chain (trace_step l u) k,d.chain (trace_step l v) r⟩
  intro D hd dense
  obtain ⟨a,ha,k⟩ := b.meet gen (preimage_mem b.model b.order.conditions hu hd) (by
    intro x hx
    obtain ⟨y,hy,e⟩ := dense.2.1 _ (l.maps (gen.cond _ hx))
    obtain ⟨a,ha,t,r⟩ := l.lift (gen.cond _ hx) (dense.1 _ hy) (end_step.mp e).2.2
    exact ⟨_,preimage_iff.mpr ⟨ha,by rwa [r]⟩,end_step.mpr ⟨ha,gen.cond _ hx,t⟩⟩)
  exact ⟨_,projects d l gen ha,(preimage_iff.mp k).2⟩

theorem projected_union (b : Base M Q (endSteps K Q)) (l : Lifts K U P Q)
    (gen : Generic M P (endSteps K P) G) : ⋃₀ (projected K U Q G) = (⋃₀ G) ∩ U := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,k⟩ := mem_sUnion.mp hx
    obtain ⟨a,ha,r⟩ := projected_iff.mp hp
    obtain ⟨u,v⟩ := mem_inter.mp ((end_step.mp r).2.2.1 _ k)
    exact mem_inter.mpr ⟨mem_sUnion.mpr ⟨_,ha,u⟩,v⟩
  intro hx
  obtain ⟨u,v⟩ := mem_inter.mp hx
  obtain ⟨a,ha,r⟩ := mem_sUnion.mp u
  exact mem_sUnion.mpr ⟨_,projects b l gen ha,mem_inter.mpr ⟨r,v⟩⟩

end
end UniversalDet.Foundations.Poveda
