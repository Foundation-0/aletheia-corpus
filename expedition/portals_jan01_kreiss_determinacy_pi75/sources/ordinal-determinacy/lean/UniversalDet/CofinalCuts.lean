import UniversalDet.NoNewPlays
import UniversalDet.ODCapture

/-!
# Assembly from cofinally many good cuts

Keep the two local estimates (ZFC of the cut and its small names)
separate from the projection, ground elementarity and order properties.
The same generic and the same union world are used at every cut.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Order Search.Code Iteration

variable {U D G P R A S t : Z} {s : Presentation} {b : Ord}

/-- Structural properties of a bounded prefix of the restoration. -/
structure CutOrder (s : Presentation) (D P R : Z) (b : Ord) (A S t : Z) : Prop where
  high : b.toZFSet ∈ D
  limit : IsSuccLimit b
  elem : Elementary (fun _ => False) (rankIn D b) D id
  base : GroundOrder D A S
  proj : Projection P R A S
  union : UnionOrder s (rankIn D b) A S
  top : IsTop A S t
  hom : RelativeHomogeneous D A S {t}
  closed : LiteralClosed D A S

def PrefixWorld (D G A : Z) := extension D (G ∩ A)

structure Estimates (D G A : Z) (b : Ord) : Prop where
  model : ModelsZF (PrefixWorld D G A)
  cut : ModelsZFC (rankIn (PrefixWorld D G A) b)
  names : Evaluates (rankIn D b) (rankIn (PrefixWorld D G A) b) (G ∩ A)

def CofinalCuts (s : Presentation) (D G P R : Z) :=
  ∀ a : Ord, a.toZFSet ∈ D → ∃ b > a, ∃ A S t, CutOrder s D P R b A S t ∧ Estimates D G A b

namespace Presented
variable (u : Presented s U D G P R)
include u

theorem sub : D ⊆ extension D G := by
  obtain ⟨p,hp⟩ := u.generic.nonempty
  exact ground_in u.union.model (eval_extension _ _) hp (u.union.small (u.generic.cond _ hp))

theorem stage (h : CutOrder s D P R b A S t) :
    Presented s U (rankIn D b) (G ∩ A) A S := by
  have inc := u.trans _ u.ground
  have o := h.base
  exact ⟨u.trans,u.sep,inc (u.union.model.rank_mem h.high),
    ⟨inc o.conditions,inc o.order,o.domain,o.refl,o.trans⟩,
    h.proj.generic u.trans u.sep u.order (fun _ k => k) u.generic,h.union⟩

theorem restrict (h : CutOrder s D P R b A S t) :
    ∀ p ∈ rankIn D b, p ∈ G ∩ A ↔ p ∈ G := by
  intro p hp
  refine ⟨fun k => (mem_inter.mp k).1,fun k => mem_inter.mpr ⟨k,?_⟩⟩
  have l := (u.union.order _ (rankIn_iff.mp hp).1 _ (rankIn_iff.mp hp).1).mpr
    (u.order.refl _ (u.generic.cond _ k))
  have l' : s.le (rankIn D b) p p := by
    have v : InModel (rankIn D b) (bindVar p (bindVar p (Empty.elim : Empty → Z))) :=
      ((show InModel (rankIn D b) (Empty.elim : Empty → Z) from fun i => i.elim).cons hp).cons hp
    exact (Limit.cut_holds h.elem s.order _ v).mpr l
  exact (pair_mem_prod.mp (h.base.domain ((h.union.order _ hp _ hp).mp l'))).1

theorem prefix_generic (h : CutOrder s D P R b A S t) :
    Generic D A S (G ∩ A) :=
  h.proj.generic u.trans u.sep u.order (u.trans _ u.ground) u.generic

theorem result (h : CutOrder s D P R b A S t) (est : Estimates D G A b) :
    ModelsZFC (extension D G) ∧
    rankIn (PrefixWorld D G A) b = rankIn (extension D G) b ∧
    Elementary (fun _ => False) (rankIn (extension D G) b) (extension D G) id ∧
    CutSemantics s.code.uniform D (G ∩ A) (extension D G) b := by
  have k := h.top.member (u.prefix_generic h)
  have inc := ground_in u.union.model (eval_extension _ _) k
    (u.union.model.trans _ h.base.conditions h.top.1)
  exact good_cut u (u.stage h) h.elem (u.restrict h) est.names (eval_extension _ _)
    est.cut h.limit (fun a ha => inc
      (u.union.model.trans _ h.high (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)))

theorem ordinals {a : Ord} (ha : a.toZFSet ∈ extension D G) : a.toZFSet ∈ D := by
  obtain ⟨x,hx,e⟩ := (eval_extension _ _ _).mp ha
  have k := val_rank G x
  rw [e,Ordinal.rank_toZFSet] at k
  have h := u.union.model.rankOrdinal hx
  rcases k.eq_or_lt with rfl | lt
  · exact h
  · exact u.union.model.trans _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)

theorem reflect (cuts : CofinalCuts s D G P R) :
    Reflecting D (extension D G) := by
  intro x hx
  obtain ⟨n,hn,en⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨b,hb,A,S,t,h,k⟩ := cuts _ (u.union.model.rankOrdinal hn)
  obtain ⟨_,eq,e,_⟩ := u.result h k
  refine ⟨b,A,S,t,G ∩ A,PrefixWorld D G A,h.high,⟨u.union.model,h.base⟩,h.top,h.hom,
    u.prefix_generic h,eval_extension _ _,k.model,?_,?_⟩
  · rw [eq]
    exact rankIn_iff.mpr ⟨hx,en ▸ ((val_rank G n).trans_lt hb)⟩
  · rwa [eq]

theorem old (dc : DC D) (cuts : CofinalCuts s D G P R) :
    OldPlays D (extension D G) := by
  intro X hx x h
  obtain ⟨n,hn,en⟩ := (eval_extension _ _ _).mp h
  obtain ⟨b,hb,A,S,t,r,_⟩ := cuts _ (u.union.model.rankOrdinal hn)
  have eq := val_restrict r.union.model.trans (u.restrict r) n (rankIn_iff.mpr ⟨hn,hb⟩)
  have base : Base D A S := ⟨u.union.model,r.base⟩
  exact base.old dc r.closed (u.prefix_generic r) (eval_extension _ _)
    X hx x ((eval_extension _ _ _).mpr ⟨n,hn,eq.trans en⟩)

theorem model (cuts : CofinalCuts s D G P R) : ModelsZFC (extension D G) := by
  obtain ⟨_,_,_,_,_,h,h'⟩ := cuts _ u.union.model.omega_mem
  exact (u.result h h').1

end Presented
end
end UniversalDet.Forcing
