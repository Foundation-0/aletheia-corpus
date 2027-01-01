import Foundations.PovedaTwins
import Foundations.LocalSealing

/-! Berkeley Lemma 2.31 for the tower built from stationary sets.
This supplies the local projections in the structural reduction. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Sealing

theorem layers (w : Founded M κ g) (unb : UnboundedSupercompacts M)
    (lt : κ < δ) (sc : SupercompactIn M δ) : Layers w.target (extension M g) δ := by
  intro A ha l
  have m := w.model
  have d := Magidor.cut m.1 sc
  obtain ⟨y,hy,rfl⟩ := name_below w lt sc (rankIn_iff.mpr ⟨ha,l⟩)
  have p := (small_order w lt sc).1
  obtain ⟨U,hu,t,h,s,q⟩ := site_above m w.card lt sc (d.pair _ p _ hy)
  obtain ⟨H,k,gen,e,W,c,r⟩ := twins w unb lt sc s hu
  have b := s.base w
  have a := b.zf gen
  have u : imageSupport w.map U ∈ extension w.target H := e ▸ a.union _ (b.generic_mem gen)
  have i := evaluations_subset (eval_extension _ _) (w.forcing.zf w.gen) w.internal k
  exact ⟨_,i,interpret w (low hu) t s.sub (t _ h (mem_pair.mpr (.inl rfl))) a u
    (t _ h (mem_pair.mpr (.inr rfl))),
    closed_step b (s.closed w) gen (small_relation w unb lt sc s q),_,c,r⟩

theorem covered (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (lt : κ < δ) (sc : SupercompactIn M δ) :
    Covered w.target (extension M g) δ := by
  have d := w.model_target
  have ds := (CardinalCode.unbounded w.model.1 d.1 w.elem).mp unb
  have dc : (w.target : Set Z).Countable :=
    (extension_countable cnt g).mono (fun _ h => w.internal h)
  have v := w.forcing.zfc w.gen w.model.2
  obtain ⟨hp,hr⟩ := small_order w lt sc
  have sv := supercompact_preserved w.forcing w.gen unb sc
    (max_lt (rankIn_iff.mp hp).2 (rankIn_iff.mp hr).2)
  intro A ha l
  obtain ⟨W,sub,hw,s,U,q,e⟩ := layers w unb lt sc _ ha l
  obtain ⟨dw,_,mw,ws,cw,o⟩ := s.forget.facts d ds dc
  refine ⟨W,sub,old_above v mw dw sub o (old w cnt unb),?_,hw,s⟩
  intro X hx k B hb inc h
  apply correct q mw ws cw hx hb inc
  have z := Magidor.cut v.1 sv
  have xt := rankIn_iff.mpr ⟨sub hx,k⟩
  have t := (Cross.on_club z xt).mpr h
  rw [← e] at z xt t
  exact (Cross.on_club z xt).mp t

theorem projects_built (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) :
    Sealing.Projects (build m cnt unb sk) := by
  intro i δ lt sc
  let w : Founded M κ i.val := ⟨⟨m,sk,i.property⟩,precipitous m cnt unb sk _ i.property⟩
  exact layers w unb lt sc

theorem lemma231 (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) :
    ∃ s : OrdinaryTower M κ, s.P = space M κ ∧ s.R = Tower.order M κ ∧ Sealing.Projects s ∧
      ∀ i, ∀ δ > κ, SupercompactIn M δ →
        (s.images i).map δ.toZFSet = δ.toZFSet ∧
        Covered (s.images i).target (extension M (s.filters i)) δ := by
  refine ⟨build m cnt unb sk,rfl,rfl,projects_built m cnt unb sk,?_⟩
  intro i δ lt sc
  let w : Founded M κ i.val := ⟨⟨m,sk,i.property⟩,precipitous m cnt unb sk _ i.property⟩
  exact ⟨higher w unb lt sc,covered w cnt unb lt sc⟩

end
end UniversalDet.Foundations.Poveda
