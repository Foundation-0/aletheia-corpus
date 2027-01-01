import UniversalDet.Projection

/-! A sufficient structural presentation for the class-order truth theorem
and elementary transfer. There is no forcing relation in this presentation. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration

variable {U M N V W g h A S P R : Z} {s : Presentation}

theorem external_decisions (m : U.IsTransitive) (sep : Separates U)
    (hm : M ∈ U) (hP : P ⊆ M) (o : GroundOrder U P R)
    (gen : Generic U P R g)
    (order : ∀ p ∈ M, ∀ q ∈ M, s.le M p q ↔ relates R p q) :
    Decisions M g (s.le M) := by
  intro α inst φ v hv
  have hD : P.sep (fun p => Holds M φ (bindVar p v)) ∈ U := by
    let e := Fintype.equivFin (Option α)
    let w : Fin (Fintype.card (Option α)+1) → Z := Fin.cases M (fun i => bindVar M v (e.symm i))
    let f : Option α → Option (Fin (Fintype.card (Option α)+1)) :=
      fun i => match i with
      | none => none
      | some j => some (e (some j)).succ
    have hw : InModel U w := by
      intro i
      cases i using Fin.cases with
      | zero => exact hm
      | succ j =>
        change bindVar M v (e.symm j) ∈ U
        cases e.symm j with
        | none => exact hm
        | some k => exact m _ hm (hv k)
    have eq (p : Z) : bindVar p w ∘ f = bindVar p v := by
      funext i
      cases i with
      | none => rfl
      | some j =>
        change bindVar M v (e.symm (e (some j))) = _
        rw [e.symm_apply_apply]
        rfl
    let ψ := Limit.relativize (some 0) f φ
    have k (p : Z) : Holds U ψ (bindVar p w) ↔ Holds M φ (bindVar p v) := by
      have a := Limit.sat_relativize (m _ hm) φ (some 0) f (bindVar p w) rfl
      rw [eq] at a
      exact a
    simpa only [k] using sep _ ψ w hw P o.conditions
  rcases Base.decide_open m sep o gen hD with ⟨p,hp,d⟩ | ⟨p,hp,d⟩
  · exact .inl ⟨p,hp,(mem_sep.mp d).2⟩
  · refine .inr ⟨p,hp,?_⟩
    intro q hq a k
    have l := (order q hq p (hP (gen.cond p hp))).mp a
    exact d ⟨q,mem_sep.mpr ⟨(pair_mem_prod.mp (o.domain l)).1,k⟩,l⟩

structure UnionOrder (s : Presentation) (M P R : Z) : Prop where
  model : ModelsZF M
  small : P ⊆ M
  order : ∀ p ∈ M, ∀ q ∈ M, s.le M p q ↔ relates R p q
  cover : ∀ B ∈ M, ∃ A ∈ M, ∃ S ∈ M, s.stage M A S ∧ ∀ r ∈ B, r ∈ P → r ∈ A
  initial : ∀ A ∈ M, ∀ S ∈ M, s.stage M A S →
    GroundOrder M A S ∧ Projection P R A S

namespace UnionOrder
variable (u : UnionOrder s M P R)
include u

theorem stages (m : U.IsTransitive) (sep : Separates U)
    (sub : M ⊆ U) (o : GroundOrder U P R) (gen : Generic U P R g) :
    Stages s M g := by
  refine ⟨u.model,fun _ hp => u.small (gen.cond _ hp),?_,?_,?_⟩
  · intro p hp
    have a := gen.cond _ hp
    exact (u.order p (u.small a) p (u.small a)).mpr (o.refl _ a)
  · intro B hb
    obtain ⟨A,ha,S,hs,w,z⟩ := u.cover _ hb
    refine ⟨A,ha,S,hs,w,?_⟩
    intro r hr e
    have t := u.model.trans _ hb hr
    exact z r hr (pair_mem_prod.mp (o.domain ((u.order _ t _ t).mp e))).1
  · intro A ha S hs w
    obtain ⟨b,c⟩ := u.initial _ ha _ hs w
    exact ⟨b,c.generic m sep o sub gen⟩

theorem context (m : U.IsTransitive) (sep : Separates U)
    (hm : M ∈ U) (o : GroundOrder U P R) (gen : Generic U P R g) :
    Context s.code M g Empty.elim := by
  have a := u.stages m sep (m _ hm) o gen
  refine a.context ?_ ?_ ?_ (external_decisions m sep hm u.small o gen u.order)
  · intro p hp q hq r hr l k
    exact (u.order _ hp _ hr).mpr
      (o.trans _ _ _ ((u.order _ hp _ hq).mp l) ((u.order _ hq _ hr).mp k))
  · intro p hp q hq l
    have t := (u.order _ (a.inside hp) _ hq).mp l
    exact gen.upward _ hp _ (pair_mem_prod.mp (o.domain t)).2 t
  · intro p hp q hq
    obtain ⟨r,hr,l,k⟩ := gen.directed _ hp _ hq
    exact ⟨r,hr,(u.order _ (a.inside hr) _ (a.inside hp)).mpr l,
      (u.order _ (a.inside hr) _ (a.inside hq)).mpr k⟩

theorem truth (m : U.IsTransitive) (sep : Separates U)
    (hm : M ∈ U) (o : GroundOrder U P R) (gen : Generic U P R g)
    (names : Evaluates M V g) :
    Interprets s.code.uniform M V g :=
  uniform_truth (u.context m sep hm o gen) names

end UnionOrder

theorem chain (sub : V ⊆ W)
    (emb : Elementary (fun _ => False) M N id)
    (bound : g ⊆ M) (inc : g ⊆ h)
    {F : UniformForcing} (lt : Interprets F M V g) (rt : Interprets F N W h)
    (names : Evaluates M V g)
    (same : ∀ t ∈ M, val g t = val h t) :
    Elementary (fun _ => False) V W id := by
  refine ⟨fun _ hx => sub hx,?_⟩
  intro n φ v hv
  choose f hf he using fun i => (names _).mp (hv i)
  have a : val g ∘ f = v := funext he
  have b : val h ∘ id ∘ f = id ∘ v :=
    funext fun i => (same _ (hf i)).symm.trans (he i)
  have e := transfer_names emb bound (fun _ hp => inc hp) lt rt φ hf
  rwa [a,b] at e

end
end UniversalDet.Forcing
