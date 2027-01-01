import Continuum.TaggedOrder
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b : Z}

variable {e : Z → Z}

structure Copy (D Y X R : Z) (e : Z → Z) : Prop where
  ord : D.IsOrdinal
  long : Limit.NoLast D
  maps : ∀ p ∈ nodes D Y, e p ∈ X
  onto : ∀ x ∈ X, ∃ p ∈ nodes D Y, x = e p
  one : ∀ p ∈ nodes D Y, ∀ q ∈ nodes D Y, e p = e q → p = q
  order : ∀ p ∈ nodes D Y, ∀ q ∈ nodes D Y, relates (labels D Y) p q ↔ relates R (e p) (e q)

def lt (R p q : Z) := relates R p q ∧ p ≠ q
def Marker (X R p : Z) := ∃ q ∈ X, ∃ r ∈ X, lt R p q ∧ lt R q r
def Row (X R p : Z) := ¬ Marker X R p ∧ ∀ q ∈ X, ¬ lt R q p
def LastMark (X R p q : Z) :=
  Marker X R p ∧ lt R p q ∧ ∀ r ∈ X, Marker X R r → lt R r q → relates R r p

namespace Copy
variable (c : Copy D Y X R e)
include c

theorem less (a : p ∈ nodes D Y) (b : q ∈ nodes D Y) :
    lt R (e p) (e q) ↔ strict D Y p q := by
  constructor
  · rintro ⟨l,w⟩
    exact (labels_iff.mp ((c.order _ a _ b).mpr l)).2.resolve_left fun i => w (congrArg e i)
  intro h
  exact ⟨(c.order _ a _ b).mp (labels_iff.mpr ⟨⟨a,b⟩,.inr h⟩),
    fun f => strict_ne h (c.one _ a _ b f)⟩

theorem marker_iff (hp : p ∈ nodes D Y) : Marker X R (e p) ↔ ∃ i ∈ D, p = mark i := by
  constructor
  · rintro ⟨q,b,r,v,l,k⟩
    obtain ⟨q,hq,rfl⟩ := c.onto q b
    obtain ⟨r,hr,rfl⟩ := c.onto r v
    rcases (c.less hq hr).mp k with ⟨_,_,_,_,rfl,_⟩|⟨_,_,_,_,_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩
    · obtain ⟨_,i,h,_⟩ := to_mark ((c.less hp hq).mp l)
      exact ⟨_,i,h⟩
    · obtain ⟨_,i,h,_⟩ := to_mark ((c.less hp hq).mp l)
      exact ⟨_,i,h⟩
    exact (no_to_atom ((c.less hp hq).mp l)).elim
  rintro ⟨i,hi,rfl⟩
  obtain ⟨j,hj,a⟩ := c.long.2 _ hi
  obtain ⟨k,hk,b⟩ := c.long.2 _ hj
  exact ⟨_,c.maps _ (mark_in hj),_,c.maps _ (mark_in hk),
    (c.less (mark_in hi) (mark_in hj)).mpr (.inl ⟨i,hi,j,hj,rfl,rfl,a⟩),
    (c.less (mark_in hj) (mark_in hk)).mpr (.inl ⟨j,hj,k,hk,rfl,rfl,b⟩)⟩

theorem row_iff (hp : p ∈ nodes D Y) : Row X R (e p) ↔ ∃ x ∈ Y, p = atom x := by
  constructor
  · rintro ⟨n,w⟩
    rcases node_cases hp with m|v|⟨x,hx,i,hi,a,rfl⟩
    · exact (n ((c.marker_iff hp).mpr m)).elim
    · exact v
    exact (w _ (c.maps _ (atom_in hx)) ((c.less (atom_in hx) hp).mpr
      (.inr (.inr ⟨x,hx,i,hi,rfl,rfl⟩)))).elim
  rintro ⟨x,hx,rfl⟩
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨_,_,k⟩ := (c.marker_iff hp).mp h
    exact atom_mark k
  intro q b l
  obtain ⟨u,hu,rfl⟩ := c.onto _ b
  exact no_to_atom ((c.less hu hp).mp l)

theorem marks_lt (a : i ∈ D) (b : j ∈ D) : lt R (e (mark i)) (e (mark j)) ↔ i ∈ j := by
  rw [c.less (mark_in a) (mark_in b)]
  constructor
  · intro h
    obtain ⟨_,_,u,v⟩ := to_mark h
    exact (mark_eq.mp u).symm ▸ v
  exact fun h => .inl ⟨i,a,j,b,rfl,rfl,h⟩

theorem marks_le (a : i ∈ D) (b : j ∈ D) :
    relates R (e (mark i)) (e (mark j)) ↔ (i = j ∨ i ∈ j) := by
  rw [← c.order _ (mark_in a) _ (mark_in b),labels_iff,
    and_iff_right (And.intro (mark_in a) (mark_in b)),mark_eq,
    ← c.less (mark_in a) (mark_in b),c.marks_lt a b]

theorem tip_labels (v : x ∈ Y) (a : i ∈ D) (h : i ∈ x) (b : j ∈ D) :
    lt R (e (mark j)) (e (tip x i)) ↔ (j = i ∨ j ∈ i) := by
  rw [c.less (mark_in b) (tip_in v a h)]
  constructor
  · rintro (⟨_,_,_,_,_,k,_⟩|⟨_,_,_,_,_,_,p,q,r⟩|⟨_,_,_,_,p,_⟩)
    · exact (tip_mark k).elim
    · rw [mark_eq.mp p,(tip_eq.mp q).2]
      exact r
    exact (mark_atom p).elim
  exact fun r => .inr (.inl ⟨j,b,x,v,i,a,rfl,rfl,r⟩)

theorem last (v : x ∈ Y) (a : i ∈ D) (h : i ∈ x) (b : j ∈ D) :
    LastMark X R (e (mark j)) (e (tip x i)) ↔ j = i := by
  constructor
  · rintro ⟨_,l,m⟩
    have u := (c.tip_labels v a h b).mp l
    have q := mark_in (Y := Y) a
    have w := (c.marks_le a b).mp (m _ (c.maps _ q) ((c.marker_iff q).mpr ⟨_,a,rfl⟩)
      ((c.tip_labels v a h a).mpr (.inl rfl)))
    exact u.elim id fun y => w.elim Eq.symm fun z => (mem_asymm y z).elim
  rintro rfl
  refine ⟨(c.marker_iff (mark_in b)).mpr ⟨_,b,rfl⟩,(c.tip_labels v b h b).mpr (.inl rfl),?_⟩
  intro r hr t l
  obtain ⟨p,hp,rfl⟩ := c.onto _ hr
  obtain ⟨k,kd,rfl⟩ := (c.marker_iff hp).mp t
  exact (c.marks_le kd b).mpr ((c.tip_labels v b h kd).mp l)

end Copy
end
end CanonicalContinuum.Tag
