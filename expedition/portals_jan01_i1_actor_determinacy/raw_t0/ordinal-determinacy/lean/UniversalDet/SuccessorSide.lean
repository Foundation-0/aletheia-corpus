import UniversalDet.SuccessorLedger

/-!
# Two sides at a common height

All set extensions used for comparison are small at the chosen height δ.
Both opposite-filter and base towers are obtained from the ordinary
literature inputs at δ. Higher towers are used only for stationary
preservation.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration Order
variable {s : Presentation} {D U G H P R Y S : Z} {δ : Ord} {N : Z → Expanded} {L : Language}

structure Tag (s : Presentation) (U D P R : Z) (δ : Ord) : Prop where
  small : Limit.SmallCuts s D P R δ
  cut : ∃ A S t, CutOrder s D P R δ A S t ∧
    ∀ G, Generic U P R G → ExtendibleIn (extension D G) δ ∧ Estimates D G A δ

theorem Tag.limit (t : Tag s U D P R δ) : IsSuccLimit δ := by
  obtain ⟨_,_,_,h,_⟩ := t.cut
  exact h.limit

theorem Tag.large (t : Tag s U D P R δ) (g : Generic U P R G) :
    ExtendibleIn (extension D G) δ := by
  obtain ⟨_,_,_,_,k⟩ := t.cut
  exact (k G g).1

theorem uniform_cuts (h : Limit.CommonCuts s U D P R) : UniformCuts s U D P R := by
  intro i hi
  obtain ⟨δ,lt,_,A,T,t,k,e⟩ := h i hi
  exact ⟨δ,lt,A,T,t,k,fun H gen => (e H gen).2⟩

theorem large_of_common (u : Presented s U D G P R) (h : Limit.CommonCuts s U D P R) :
    UnboundedExtendibles (extension D G) := by
  intro i hi
  obtain ⟨δ,lt,_,_,_,_,_,e⟩ := h i (u.ordinals hi)
  exact ⟨δ,lt,(e _ u.generic).1⟩

abbrev LocalIndex (s : Presentation) (D P R : Z) (δ : Ord) :=
  {i : Index s D P R // i.level < δ ∧ max i.A.rank i.S.rank < δ}

structure Side (s : Presentation) (U D P R G H Y : Z) (δ : Ord)
    (N : Z → Expanded) (L : Language) where
  joint : Joint s U D P R G H
  tag : Tag s U D P R δ
  splices : Splices s D P R
  common : Limit.CommonCuts s U D P R
  small : Y.rank < δ
  inner : Inner (extension D G) N L
  input : ComparisonInput (extension D G) N
  base : Board D Y δ (extension D G)
  facts : CanonicalAt base.tower N
  view : ∀ i : LocalIndex s D P R δ, Board D Y δ (i.val.stage G H)
  preservation : ∀ i, Persists base.tower (view i).tower N

namespace Side

theorem assemble (c : Joint s U D P R G H) (tag : Tag s U D P R δ)
    (sp : Splices s D P R) (high : Limit.CommonCuts s U D P R)
    (hy : Y ∈ D) (ord : Y.IsOrdinal) (ne : Y.Nonempty) (lt : Y.rank < δ)
    (inner : Inner (extension D G) N L) (input : ComparisonInput (extension D G) N) :
    Nonempty (Side s U D P R G H Y δ N L) := by
  obtain ⟨u,h⟩ := input _ (tag.large c.left.generic)
  let b : Board D Y δ (extension D G) :=
    ⟨c.left.union.model,c.model,c.small,c.left.sub,c.left.old c.dc c.cuts,
      tag.limit,hy,ord,ne,u⟩
  have stages (i : LocalIndex s D P R δ) :
      ∃ w : Board D Y δ (i.val.stage G H), Persists b.tower w.tower N := by
    obtain ⟨v,k⟩ := h.small _ _ _ _ (c.base i.val) i.val.cut.top (c.closed i.val)
      i.property.2 (c.generic i.val)
    exact ⟨⟨b.ground,c.lifted i.val,c.countable i.val,c.ground i.val,c.old i.val,tag.limit,
      hy,ord,ne,v⟩,k⟩
  choose w k using stages
  exact ⟨c,tag,sp,high,lt,inner,input,b,h,w,k⟩

variable (a : Side s U D P R G H Y δ N L)

include a in
theorem high (i : Index s D P R) : Towers (i.stage G H) :=
  towers_of_small (large_of_common a.joint.left a.common) a.input (a.joint.base i)
    i.cut.top (a.joint.closed i) (a.joint.generic i)

include a in
theorem appear {x : Z} (hx : x ∈ extension D H) (lt : x.rank < δ) :
    ∃ i : LocalIndex s D P R δ, x ∈ i.val.stage G H := by
  obtain ⟨A,T,t,k,e⟩ := a.tag.cut
  have c := a.joint
  have est := (e _ c.right.generic).2
  have eq := (c.right.result k est).2.1
  have mem : x ∈ rankIn (PrefixWorld D H A) δ := by
    rw [eq]
    exact rankIn_iff.mpr ⟨hx,lt⟩
  obtain ⟨n,hn,rfl⟩ := (est.names _).mp mem
  obtain ⟨d,h₁,h₂,B,V,w,low,h⟩ := a.tag.small _ (rankIn_iff.mp hn).2
  let i : Index s D P R := ⟨d,B,V,w,h⟩
  have old := (rankIn_iff.mp hn).1
  have e₁ := val_restrict k.union.model.trans (c.right.restrict k) _ hn
  have e₂ := val_restrict h.union.model.trans (c.right.restrict h) n
    (rankIn_iff.mpr ⟨old,h₁⟩)
  refine ⟨⟨i,h₂,low⟩,?_⟩
  rw [e₁,← e₂]
  exact val_mem (c.lifted i).1 (c.filter i) (c.ground i old)

include a in
theorem appears {f : Probe D Y δ} (h : f.Visible (extension D H)) :
    ∃ i : LocalIndex s D P R δ, f.Visible (i.val.stage G H) :=
  a.appear h (f.bounded a.tag.limit a.small)

end Side
end
end UniversalDet.Successor
