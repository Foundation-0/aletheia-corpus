import UniversalDet.BoundedSyntax

/-! Truth for a uniform class of bounded stages. Atomic calculations
are carried out at any large enough prefix. The set covering all raw
conditions of the names need not be chosen uniformly. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration

variable {M V g B P R x y : Z} {s : Presentation}

structure Stages (s : Presentation) (M g : Z) : Prop where
  model : ModelsZF M
  inside : g ⊆ M
  self : ∀ p ∈ g, s.le M p p
  bounded : ∀ B ∈ M, ∃ P ∈ M, ∃ R ∈ M, s.block M P R B
  atStage : ∀ P ∈ M, ∀ R ∈ M, s.stage M P R → GroundOrder M P R ∧ Generic M P R (g ∩ P)

namespace Stages
variable (h : Stages s M g)
include h

theorem cutoff (t : B.IsTransitive) (blk : s.block M P R B) (hx : x ∈ B) :
    val g x = val (g ∩ P) x := by
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    ext z
    rw [mem_val,mem_val]
    constructor
    · rintro ⟨u,q,hq,k,rfl⟩
      have v := t _ hx k
      exact ⟨u,q,mem_inter.mpr ⟨hq,blk.2 _ (snd_in t v) (h.self _ hq)⟩,
        k,(ih u (first_lower k) (fst_in t v)).symm⟩
    · rintro ⟨u,q,hq,k,rfl⟩
      exact ⟨u,q,(mem_inter.mp hq).1,k,ih u (first_lower k) (fst_in t (t _ hx k))⟩

theorem local_iff (T : Z → Z → Z → Z → Z → Z → Prop) (L : Z → Z → Prop)
    (hx : x ∈ M) (hy : y ∈ M)
    (atom : ∀ P R, Base M P R → Generic M P R (g ∩ P) →
      (L (val (g ∩ P) x) (val (g ∩ P) y) ↔ ∃ p ∈ g ∩ P, T M P R x y p)) :
    L (val g x) (val g y) ↔ ∃ p ∈ g, s.localTest T M x y p := by
  constructor
  · intro e
    obtain ⟨B,hb,t,h1,h2⟩ := h.model.bound hx hy
    obtain ⟨P,hp,R,hr,k⟩ := h.bounded _ hb
    obtain ⟨o,hg⟩ := h.atStage _ hp _ hr k.1
    rw [h.cutoff t k h1,h.cutoff t k h2] at e
    obtain ⟨p,w,v⟩ := (atom P R ⟨h.model,o⟩ hg).mp e
    exact ⟨p,(mem_inter.mp w).1,B,hb,h1,h2,fun _ a _ b => t _ a b,
      P,hp,R,hr,k,(mem_inter.mp w).2,v⟩
  · rintro ⟨p,hg,B,_,h1,h2,t,P,hp,R,hr,k,l,v⟩
    have tr : B.IsTransitive := fun _ a _ b => t _ a _ b
    obtain ⟨o,hG⟩ := h.atStage _ hp _ hr k.1
    rw [h.cutoff tr k h1,h.cutoff tr k h2]
    exact (atom P R ⟨h.model,o⟩ hG).mpr ⟨p,mem_inter.mpr ⟨hg,l⟩,v⟩

theorem context
    (chain : ∀ p ∈ M, ∀ q ∈ M, ∀ r ∈ M, s.le M p q → s.le M q r → s.le M p r)
    (up : ∀ p ∈ g, ∀ q ∈ M, s.le M p q → q ∈ g)
    (dir : ∀ p ∈ g, ∀ q ∈ g, ∃ r ∈ g, s.le M r p ∧ s.le M r q)
    (dec : Decisions M g (s.le M)) :
    Context s.code M g Empty.elim := by
  refine ⟨fun i => i.elim,h.inside,h.self,chain,up,dir,dec,?_,?_⟩
  · intro x hx y hy
    apply (h.local_iff EqAt Eq hx hy (fun _ _ b a => b.equality a hx hy)).trans
    exact exists_congr fun _ => and_congr_right fun hp =>
      (s.test_spec h.model.trans hx hy (h.inside hp)).1.symm
  · intro x hx y hy
    apply (h.local_iff Reply (· ∈ ·) hx hy (fun _ _ b a => b.mem_truth a hx hy)).trans
    exact exists_congr fun _ => and_congr_right fun hp =>
      (s.test_spec h.model.trans hx hy (h.inside hp)).2.symm

end Stages
end
end UniversalDet.Forcing
