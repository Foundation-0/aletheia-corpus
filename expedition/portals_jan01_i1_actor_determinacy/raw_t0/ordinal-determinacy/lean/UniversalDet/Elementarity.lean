import UniversalDet.Statement

/-! Elementary maps on actual transitive ranks. The calculation of the
image of a countable sequence needs total control of its graph, not just
the inclusion of all coordinate images. -/
namespace UniversalDet
noncomputable section
open ZFSet

namespace Form
variable {α : Type}
def imp (p q : Form α) : Form α := .neg (.conj p (.neg q))
def all (p : Form (Option α)) : Form α := .neg (.ex (.neg p))

theorem sat_all (W : Z) (S : Z → Prop) (v : α → Z) (p : Form (Option α)) :
    (all p).sat W S v ↔ ∀ x ∈ W, p.sat W S (bindVar x v) := by
  simp [all, Form.sat]

theorem sat_imp (W : Z) (S : Z → Prop) (v : α → Z) (p q : Form α) :
    (imp p q).sat W S v ↔ (p.sat W S v → q.sat W S v) := by
  simp [imp, Form.sat]

def unordered (a b t : α) : Form α :=
  .conj (.mem a t) (.conj (.mem b t)
    (all (imp (.mem none (some t))
      (imp (.neg (.eq none (some a))) (.eq none (some b))))))

theorem sat_unordered {W : Z} (hW : W.IsTransitive) (S : Z → Prop) (v : α → Z)
    (a b t : α) (ht : v t ∈ W) :
    (unordered a b t).sat W S v ↔ v t = ({v a, v b} : Z) := by
  simp only [unordered, sat_all, sat_imp, Form.sat, bindVar]
  constructor
  · rintro ⟨ha,hb,h⟩
    ext y
    rw [mem_pair]
    constructor
    · intro hy
      exact or_iff_not_imp_left.mpr (h y (hW _ ht hy) hy)
    · rintro (rfl|rfl) <;> assumption
  · intro e
    rw [e]
    refine ⟨mem_pair.mpr (.inl rfl), mem_pair.mpr (.inr rfl), ?_⟩
    exact fun _ _ hy hn => (mem_pair.mp hy).resolve_left hn

def ordered (a b t : α) : Form α :=
  .ex (.ex (.conj (unordered (some (some a)) (some (some a)) (some none))
    (.conj (unordered (some (some a)) (some (some b)) none)
      (unordered (some none) none (some (some t))))))

theorem sat_ordered {W : Z} (hW : W.IsTransitive) (S : Z → Prop) (v : α → Z)
    (a b t : α) (ht : v t ∈ W) :
    (ordered a b t).sat W S v ↔ v t = pair (v a) (v b) := by
  unfold ordered
  simp only [Form.sat]
  constructor
  · rintro ⟨u,hu,w,hw,h1,h2,h3⟩
    have e1 := (sat_unordered hW S _ _ _ _ hu).mp h1
    have e2 := (sat_unordered hW S _ _ _ _ hw).mp h2
    have e3 := (sat_unordered hW S (bindVar w (bindVar u v)) (some none) none (some (some t)) ht).mp h3
    simp only [bindVar, pair_eq_singleton] at e1 e2 e3
    rw [e3, e1, e2]
    rfl
  · intro eq
    have hu : ({v a} : Z) ∈ W := hW _ ht (eq.symm ▸ mem_pair.mpr (.inl rfl))
    have hw : ({v a,v b} : Z) ∈ W := hW _ ht (eq.symm ▸ mem_pair.mpr (.inr rfl))
    refine ⟨_,hu,_,hw,?_,?_,?_⟩
    · apply (sat_unordered hW S _ _ _ _ hu).mpr
      simp [bindVar]
    · exact (sat_unordered hW S _ _ _ _ hw).mpr rfl
    · exact (sat_unordered hW S (bindVar {v a, v b} (bindVar {v a} v)) (some none) none (some (some t)) ht).mpr eq

end Form

variable {M N : Z} {S : Z → Prop} {j : Z → Z}
theorem Elementary.maps (e : Elementary S M N j) {a : Z} (ha : a ∈ M) :
    j a ∈ N := e.1 a ha

theorem Elementary.mem (e : Elementary S M N j) {a b : Z} (ha : a ∈ M) (hb : b ∈ M) :
    a ∈ b ↔ j a ∈ j b := by
  let v : Fin 2 → Z := fun i => if i.val = 0 then a else b
  have hv : InModel M v := fun i => by unfold v; split <;> assumption
  exact e.2 2 (.mem 0 1) v hv

theorem Elementary.tag (e : Elementary S M N j) {a : Z} (ha : a ∈ M) :
    S a ↔ S (j a) :=
  e.2 1 (.pred 0) (fun _ => a) (fun _ => ha)

theorem Elementary.ordered (e : Elementary S M N j)
    (hm : M.IsTransitive) (hn : N.IsTransitive) {x y : Z}
    (hx : x ∈ M) (hy : y ∈ M) (hp : pair x y ∈ M) :
    j (pair x y) = pair (j x) (j y) := by
  let v : Fin 3 → Z := fun i =>
    if i.val = 0 then x else if i.val = 1 then y else pair x y
  have hv : InModel M v := fun i => by unfold v; split_ifs <;> assumption
  exact (Form.sat_ordered hn S (j ∘ v) 0 1 2 (e.maps hp)).mp
    ((e.2 3 (.ordered 0 1 2) v hv).mp ((Form.sat_ordered hm S v 0 1 2 hp).mpr rfl))

end
end UniversalDet
