import Continuum.ShiftSplices

/- Adapts UniversalDet.LimitAction to the mixed concrete frames. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord

open UniversalDet.Forcing UniversalDet.Search.Code
namespace Concrete
variable {Q : Type*} [Preorder Q] {T : Frame Ord Q Z Z}
    {D G A S : Z} {C : Coding D T} {a : Alphabet C} {worlds : Bundle C}
    {γ : Ord → Ord} {B : Ord → Prop} {δ b c : Ord} {j : Z → Z}
    {s : Forcing.Presentation} (w : Concrete a worlds γ B)
include w

theorem earlier_eq (gen : GenericOver a D G) (kb : B b) (hb : b < T.endPt)
    (e : Elementary (fun _ => False) (rankIn D b) (rankIn D T.endPt) id)
    (u : UnionOrder s (rankIn D b) A S)
    (v : UnionOrder s (rankIn D T.endPt) C.poset a.relation) (o : GroundOrder D A S) :
    a.earlier b = A := by
  have t := a.groundOrder w.model
  ext x
  constructor
  · intro hx
    have k := w.low gen kb hb hx
    have h := (map_order e u v k k).mpr (t.refl _ (mem_sep.mp hx).1)
    exact (pair_mem_prod.mp (o.domain h)).1
  · intro hx
    have k := u.small hx
    have h := (map_order e u v k k).mp (o.refl _ hx)
    exact w.earlier_of_low hb (pair_mem_prod.mp (t.domain h)).1 (rankIn_iff.mp k).2

theorem action (gen : GenericOver a D G) (kd : B δ) (kb : B b)
    (hd : δ < b) (hb : b < T.endPt)
    (l : Seed.Link D (rankIn D b) (rankIn D T.endPt) δ c j)
    (u : UnionOrder s (rankIn D b) A S)
    (v : UnionOrder s (rankIn D T.endPt) C.poset a.relation) :
    ∃ φ : Q → Q, (∀ p q, T.proj b p ≤ T.proj b q → φ p ≤ φ q) ∧
      (∀ p, T.proj c (φ p) = T.proj δ p) ∧
      ∀ p, C.code (φ p) = j (C.code (T.proj b p)) := by
  have k := l.critical
  have hc := (Ordinal.rank_toZFSet c).symm.trans_lt (rankIn_iff.mp l.high).2
  have low (p : Q) : C.code (T.proj b p) ∈ rankIn D b :=
    w.low gen kb hb ((a.earlier_iff hb _).mpr (proj_proj w.pres le_rfl hb.le p))
  have step (p q : Q) (h : T.proj b p ≤ T.proj b q) :
      relates a.relation (j (C.code (T.proj b p))) (j (C.code (T.proj b q))) := by
    apply (map_order k.elem u v (low p) (low q)).mp
    exact (map_order l.prepared.inclusion u v (low p) (low q)).mpr
      ((a.relates_code _ _).mpr h)
  have get (p : Q) : ∃ q, C.code q = j (C.code (T.proj b p)) :=
    C.range _ (pair_mem_prod.mp ((a.groundOrder w.model).domain (step p p le_rfl))).1
  choose φ eq using get
  refine ⟨φ,?_,?_,eq⟩
  · intro p q h
    apply (a.relates_code _ _).mp
    rw [eq,eq]
    exact step p q h
  · intro p
    have he := hd.trans hb
    have lt := w.low gen kd he ((a.earlier_iff he _).mpr (proj_proj w.pres le_rfl he.le p))
    have fixed := k.low l.prepared.low (rankIn_iff.mpr ⟨(rankIn_iff.mp lt).1,(rankIn_iff.mp lt).2.trans hd⟩) (rankIn_iff.mp lt).2
    apply code_injective w.pres a
    rw [w.literal _ hc.le,eq,← l.height,← map_take k.elem k.source k.target k.high (low p),
      ← w.literal _ he.le,proj_proj w.pres hd.le hb.le,fixed]

end Concrete

end
end CanonicalContinuum.Flat.Shift
