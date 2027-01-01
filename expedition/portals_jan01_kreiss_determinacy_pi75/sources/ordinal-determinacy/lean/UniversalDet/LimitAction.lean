import UniversalDet.LimitConcrete

/-!
# The action of a ground embedding on literal condition codes

The order on a smaller rank is the restriction of the larger order,
both by the inclusion and via the ground embedding. Its image is a
condition of the larger forcing, and restriction to the jump is
computed by taking the earlier graph at the critical point.
-/
namespace UniversalDet.Iteration
noncomputable section
open ZFSet Forcing Search.Code

def IsSlice (M i F G : Z) :=
  (∀ p ∈ G, p ∈ F ∧ ∃ u ∈ i, ∃ x ∈ M, p = pair u x) ∧
  (∀ u ∈ i, ∀ x ∈ M, pair u x ∈ F → pair u x ∈ G)

theorem slice_iff {M I F G : Z} (m : ModelsZF M) (hf : F ∈ M) :
    IsSlice M I F G ↔ G = takeBelow I F := by
  constructor
  · intro h
    ext p
    constructor
    · intro hp
      obtain ⟨k,u,hu,x,_,rfl⟩ := h.1 _ hp
      exact take_pair.mpr ⟨k,hu⟩
    · intro hp
      unfold takeBelow filterPairs at hp
      obtain ⟨k,u,x,rfl,hu⟩ := mem_sep.mp hp
      exact h.2 _ hu _ (snd_in m.trans (m.trans _ hf k)) k
  · rintro rfl
    refine ⟨?_,fun _ hu _ _ k => take_pair.mpr ⟨k,hu⟩⟩
    intro p hp
    unfold takeBelow filterPairs at hp
    obtain ⟨k,u,x,rfl,hu⟩ := mem_sep.mp hp
    exact ⟨k,u,hu,x,snd_in m.trans (m.trans _ hf k),rfl⟩

theorem map_take {M N I F : Z} {j : Z → Z} (e : Elementary (fun _ => False) M N j)
    (m : ModelsZF M) (n : ModelsZF N) (hi : I ∈ M) (hf : F ∈ M) :
    j (takeBelow I F) = takeBelow (j I) (j F) := by
  have q : Expressible (fun W (v : Fin 3 → Z) => IsSlice W (v 0) (v 1) (v 2)) := by
    unfold IsSlice
    firstOrder
  apply (slice_iff n (e.maps hf)).mp
  exact (q.transfer e m.trans n.trans ![I,F,takeBelow I F] (by
    intro i; fin_cases i; exact hi; exact hf; exact take_mem m hi hf)).mp
      ((slice_iff m hf).mpr rfl)

theorem map_order {s : Forcing.Presentation} {M N A S P R x y : Z} {j : Z → Z}
    (e : Elementary (fun _ => False) M N j) (u : UnionOrder s M A S)
    (v : UnionOrder s N P R) (hx : x ∈ M) (hy : y ∈ M) :
    relates S x y ↔ relates R (j x) (j y) :=
  (u.order _ hx _ hy).symm.trans
    (((Forcing.Presentation.binary_code s.order (0 : Fin 2) 1).transfer e
      u.model.trans v.model.trans ![x,y] (by intro i; fin_cases i; exact hx; exact hy)).trans
        (v.order _ (e.maps hx) _ (e.maps hy)))

namespace Frame.Concrete
variable {Q : Type*} [Preorder Q] {T : Frame Ord Q Z Z}
    {D G A S : Z} {C : Coding D T} {a : Alphabet C} {worlds : Tower C}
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

end Frame.Concrete
end
end UniversalDet.Iteration
