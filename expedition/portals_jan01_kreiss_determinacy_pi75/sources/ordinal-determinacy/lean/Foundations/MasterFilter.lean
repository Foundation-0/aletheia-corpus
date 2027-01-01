import Foundations.MasterExistence

/-! Every total master determines a specific ground generic, the same
for every target generic containing that condition. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
variable {j : Image M}

def pull (P R : Z) (j : Image M) (q : Z) :=
  P.sep fun p => relates (j.map R) q (j.map p)

theorem below_mem (mq : Master M P R j q)
    (hd : D ∈ M) (dense : Dense (fun p => p ∈ P) (relates R) D) :
    ∃ p ∈ pull P R j q, p ∈ D := by
  obtain ⟨p,hp,l⟩ := mq.2 _ (openSets_iff.mpr ⟨hd,dense⟩)
  exact ⟨p,mem_sep.mpr ⟨dense.1 p hp,l⟩,hp⟩

theorem pair_decision (b : Base M P R) (hp : p ∈ P) (hr : r ∈ P) :
    ∃ D ∈ openSets M P R, ∀ x ∈ D, (relates R x p ∧ relates R x r) ∨
      ¬ ∃ y ∈ P, relates R y x ∧ relates R y p ∧ relates R y r := by
  let D := P.sep fun x => (relates R x p ∧ relates R x r) ∨
      ¬ ∃ y ∈ P, relates R y x ∧ relates R y p ∧ relates R y r
  have hd : D ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        (relates (v (some 1)) (v none) (v (some 2)) ∧
          relates (v (some 1)) (v none) (v (some 3))) ∨
          ¬ ∃ y ∈ v (some 0), relates (v (some 1)) y (v none) ∧
            relates (v (some 1)) y (v (some 2)) ∧ relates (v (some 1)) y (v (some 3))) := by
      unfold relates
      firstOrder
    exact code.sep b.model b.order.conditions ![P,R,p,r] (by
      intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point hp; exact b.point hr)
  refine ⟨D,openSets_iff.mpr ⟨hd,fun _ h => (mem_sep.mp h).1,?_,?_⟩,fun _ h => (mem_sep.mp h).2⟩
  · intro x hx
    by_cases k : ∃ y ∈ P, relates R y x ∧ relates R y p ∧ relates R y r
    · obtain ⟨y,hy,l,t⟩ := k
      exact ⟨y,mem_sep.mpr ⟨hy,.inl t⟩,l⟩
    exact ⟨x,mem_sep.mpr ⟨hx,.inr k⟩,b.reflexive hx⟩
  intro x hx y hy le
  refine mem_sep.mpr ⟨hy,?_⟩
  rcases (mem_sep.mp hx).2 with ⟨l,v⟩|no
  · exact .inl ⟨b.chain le l,b.chain le v⟩
  right
  rintro ⟨z,hz,k,t⟩
  exact no ⟨z,hz,b.chain k le,t⟩

theorem ground_generic (b : Base M P R) (n : ModelsZF j.target) (mq : Master M P R j q) :
    Generic M P R (pull P R j q) := by
  have a := map_base b j n
  obtain ⟨x,hx,w⟩ := mq.2 _ (dense_self b)
  refine ⟨⟨x,mem_sep.mpr ⟨hx,w⟩⟩,fun _ u => (mem_sep.mp u).1,?_,?_,fun _ => below_mem mq⟩
  · intro y hy z hz le
    exact mem_sep.mpr ⟨hz,a.chain (mem_sep.mp hy).2
      (j.elem.entry b.model.trans n.trans b.order.order le)⟩
  intro u hu v hv
  obtain ⟨pu,lu⟩ := mem_sep.mp hu
  obtain ⟨pv,lv⟩ := mem_sep.mp hv
  obtain ⟨D,hd,dec⟩ := pair_decision b pu pv
  obtain ⟨z,hz,l⟩ := mq.2 D hd
  have pz := (openSets_iff.mp hd).2.1 _ hz
  refine ⟨z,mem_sep.mpr ⟨pz,l⟩,(dec z hz).resolve_right ?_⟩
  have code : Expressible (fun _ (a : Fin 5 → Z) => ∃ y ∈ a 0,
      relates (a 1) y (a 2) ∧ relates (a 1) y (a 3) ∧ relates (a 1) y (a 4)) := by
    unfold relates
    firstOrder
  exact not_not.mpr ((code.transfer j.elem b.model.trans n.trans ![P,R,z,u,v] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point pz
    exact b.point pu; exact b.point pv)).mpr ⟨q,mq.1,l,lu,lv⟩)

theorem master_lift (b : Base M P R) (n : ModelsZF j.target) (mq : Master M P R j q)
    (gen : Generic j.target (j.map P) (j.map R) h) (hq : q ∈ h) :
    SetLift M j.target P R (pull P R j q) h j.map := by
  have a := map_base b j n
  exact ⟨j.elem,b,a,ground_generic b n mq,gen,fun _ e =>
    gen.upward q hq _ (a.right (mem_sep.mp e).2) (mem_sep.mp e).2⟩

end
end UniversalDet.Foundations.Persist
