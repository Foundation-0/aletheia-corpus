import Continuum.MixedStages
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
open UniversalDet.Foundations UniversalDet.Foundations.Berkeley

theorem Linked.meet (c : Linked s₀ s₁ U D G P R H Q T)
    (l : X ∈ extension D G) (r : X ∈ extension D H) : X ∈ D := by
  induction X using ZFSet.inductionOn with
  | _ x ih =>
    have m := c.left.present.union.model
    have ord := c.left.present.ordinals (c.left.zfc.1.rankOrdinal l)
    have low : x ⊆ rankIn D x.rank := fun y e =>
      rankIn_iff.mpr ⟨ih y e (c.left.zfc.1.trans _ l e)
        (c.right.zfc.1.trans _ r e),rank_lt_of_mem e⟩
    obtain ⟨b,A,S,t,h,hx⟩ := bounded_name c.right.present c.right.cuts r
    obtain ⟨n,hn,e⟩ := (eval_extension _ _ _).mp hx
    subst x
    exact Successor.intersection ⟨m,h.base⟩ h.top c.left.zfc.1 c.left.present.sub
      (c.across _ _ _ _ h) hn (m.rank_mem ord) low l

structure Mixed (s₀ s₁ : Presentation) (U D G P R H Q T Y : Z) (δ : UniversalDet.Ord) where
  joint : Linked s₀ s₁ U D G P R H Q T
  tag : Tag s₀ U D P R δ
  other : Tag s₁ U D Q T δ
  small : Y.rank < δ
  inner : Search.Code.Small.Inner (extension D G) N language
  base : Board D Y δ (extension D G)
  reps : RepresentsAll base.tower
  view : ∀ i : LocalIndex s₁ D Q T δ, Board D Y δ (i.val.stage G H)
  preservation : ∀ i, Persists base.tower (view i).tower N
  detects : ∀ i S, OrdSet (i.val.stage G H) S → Fixed (view i).tower S →
    S ∈ (N (extension D G)).carrier

namespace Mixed

theorem assemble (c : Linked s₀ s₁ U D G P R H Q T)
    (tag : Tag s₀ U D P R δ) (other : Tag s₁ U D Q T δ)
    (hy : Y ∈ D) (ord : Y.IsOrdinal) (ne : Y.Nonempty) (lt : Y.rank < δ) :
    Nonempty (Mixed s₀ s₁ U D G P R H Q T Y δ) := by
  have m := c.left.zfc
  have cnt := extension_countable c.left.count G
  have large := c.left.large
  have inner := (Berkeley.search m cnt large Concrete.tower_theorem).canonical.toInner
  have sc := supercompact_of_extendible m.1 (tag.large c.left.present.generic)
  have us := unbounded_supercompacts m.1 large
  obtain ⟨u,h⟩ := Concrete.tower_theorem _ m cnt us δ sc
  let b : Board D Y δ (extension D G) :=
    ⟨c.left.present.union.model,m,cnt,c.left.present.sub,c.left.old,tag.limit,hy,ord,ne,u⟩
  have fixed := fun S (a : OrdSet (N (extension D G)).carrier S) =>
    fixed_inner m cnt us (Concrete.tower_theorem _ m cnt us).hereditary sc u
      h.1.reps h.2.1 h.comparison a
  have stages (i : LocalIndex s₁ D Q T δ) :
      ∃ w : Board D Y δ (i.val.stage G H), Persists b.tower w.tower N ∧
        ∀ S, OrdSet (i.val.stage G H) S → Fixed w.tower S →
          S ∈ (N (extension D G)).carrier := by
    have v := c.lifted i.val
    have d := c.countable i.val
    have q := c.base i.val
    have g := c.generic i.val
    have l := c.closed i.val
    have t := i.val.cut.top
    have e := supercompact_preserved q g us sc i.property.2
    have all := unbounded_preserved q g us
    have supply := Concrete.tower_theorem _ v d all
    obtain ⟨w,k⟩ := supply _ e
    refine ⟨⟨b.ground,v,d,c.ground i.val,c.old i.val,tag.limit,hy,ord,ne,w⟩,
      Persist.persists m cnt tag.limit sc.2.1.1 u h.1.reps (Berkeley.sub _) fixed q t l
        (max_lt_iff.mp i.property.2).1 g w k.1.reps,?_⟩
    intro S hs fs
    rw [(Canonical.closed m cnt large q t l g).expanded]
    exact canonical_mem v.1 hs.1
      ((Cross.canonical_iff v d all supply.hereditary e w k.1.reps hs).mpr fs)
  choose w k using stages
  exact ⟨c,tag,other,lt,inner,b,h.1.reps,w,fun i => (k i).1,fun i => (k i).2⟩

variable (a : Mixed s₀ s₁ U D G P R H Q T Y δ)

include a in
theorem high (i : Successor.Index s₁ D Q T) : Towers (i.stage G H) :=
  towers_of_small a.joint.left.large
    (Berkeley.comparison a.joint.left.zfc (extension_countable a.joint.left.count G)
      a.joint.left.large Concrete.tower_theorem (Berkeley.persistence Concrete.tower_theorem))
    (a.joint.base i) i.cut.top (a.joint.closed i) (a.joint.generic i)

include a in
theorem appear {x : Z} (hx : x ∈ extension D H) (lt : x.rank < δ) :
    ∃ i : LocalIndex s₁ D Q T δ, x ∈ i.val.stage G H := by
  obtain ⟨A,T',t,k,e⟩ := a.other.cut
  have c := a.joint
  have est := (e _ c.right.present.generic).2
  have eq := (c.right.present.result k est).2.1
  have mem : x ∈ rankIn (PrefixWorld D H A) δ := by
    rw [eq]
    exact rankIn_iff.mpr ⟨hx,lt⟩
  obtain ⟨n,hn,rfl⟩ := (est.names _).mp mem
  obtain ⟨d,h₁,h₂,B,V,w,low,h⟩ := a.other.small _ (rankIn_iff.mp hn).2
  let i : Successor.Index s₁ D Q T := ⟨d,B,V,w,h⟩
  have old := (rankIn_iff.mp hn).1
  have e₁ := val_restrict k.union.model.trans (c.right.present.restrict k) _ hn
  have e₂ := val_restrict h.union.model.trans (c.right.present.restrict h) n
    (rankIn_iff.mpr ⟨old,h₁⟩)
  refine ⟨⟨i,h₂,low⟩,?_⟩
  rw [e₁,← e₂]
  exact val_mem (c.lifted i).1 (c.filter i) (c.ground i old)

include a in
theorem appears {f : Probe D Y δ} (h : f.Visible (extension D H)) :
    ∃ i : LocalIndex s₁ D Q T δ, f.Visible (i.val.stage G H) :=
  a.appear h (f.bounded a.other.limit a.small)

end Mixed
end
end CanonicalContinuum.Long
