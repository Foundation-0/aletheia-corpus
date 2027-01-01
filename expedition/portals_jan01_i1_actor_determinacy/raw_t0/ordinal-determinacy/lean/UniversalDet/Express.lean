import UniversalDet.PlayGraphs

/-! A compositional witness that a predicate on a finite environment is first
order. The witness works in every transitive set. Existence of the formula
is proved constructively from the formula constructors and derived macros. -/
namespace UniversalDet
noncomputable section
open ZFSet

def Expressible {α : Type} (P : Z → (α → Z) → Prop) : Prop :=
  ∃ p : Form α, ∀ W : Z, W.IsTransitive → ∀ (S : Z → Prop) (v : α → Z),
    InModel W v → (p.sat W S v ↔ P W v)

namespace Expressible
variable {α : Type} {P Q : Z → (α → Z) → Prop} {M N : Z}
    {S : Z → Prop} {q : Z → Z}

theorem transfer {n : ℕ} {P : Z → (Fin n → Z) → Prop}
    (h : Expressible P) (e : Elementary S M N q)
    (m : M.IsTransitive) (d : N.IsTransitive)
    (v : Fin n → Z) (hv : InModel M v) :
    P M v ↔ P N (q ∘ v) := by
  obtain ⟨p,hp⟩ := h
  exact (hp M m S v hv).symm.trans ((e.2 _ p v hv).trans
    (hp N d S (q ∘ v) (fun i => e.maps (hv i))))

theorem sep {n : ℕ} {P : Z → (Option (Fin n) → Z) → Prop}
    (h : Expressible P) (m : ModelsZF M)
    {a : Z} (ha : a ∈ M) (v : Fin n → Z) (hv : InModel M v) :
    a.sep (fun x => P M (bindVar x v)) ∈ M := by
  obtain ⟨p,hp⟩ := h
  apply m.chooseSubset ha ZFSet.sep_subset v hv p
  intro z hz
  rw [mem_sep, and_iff_right hz]
  apply hp M m.trans
  rintro (_|i)
  · exact m.trans _ ha hz
  · exact hv i

theorem eq (a b : α) : Expressible (fun _ v => v a = v b) :=
  ⟨.eq a b,fun _ _ _ _ _ => Iff.rfl⟩
theorem member (a b : α) : Expressible (fun _ v => v a ∈ v b) :=
  ⟨.mem a b,fun _ _ _ _ _ => Iff.rfl⟩
theorem ordered (a b t : α) : Expressible (fun _ v => v t = pair (v a) (v b)) :=
  ⟨.ordered a b t,fun _ m S v hv => Form.sat_ordered m S v a b t (hv t)⟩
theorem link (a b f : α) : Expressible (fun _ v => pair (v a) (v b) ∈ v f) :=
  ⟨.link a b f,fun _ m S v hv => Form.sat_link m S v a b f (hv f)⟩
theorem mapping (i x f : α) : Expressible (fun _ v => IsFunc (v i) (v x) (v f)) :=
  ⟨.mapping i x f,fun _ m S v hv => Form.sat_mapping m S v i x f (hv i) (hv x) (hv f)⟩

theorem conj (h : Expressible P) (k : Expressible Q) :
    Expressible (fun W v => P W v ∧ Q W v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,hr⟩ := k
  exact ⟨.conj p r,fun W m S v hv => and_congr (hp W m S v hv) (hr W m S v hv)⟩
theorem neg (h : Expressible P) : Expressible (fun W v => ¬ P W v) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.neg p,fun W m S v hv => not_congr (hp W m S v hv)⟩
theorem impl (h : Expressible P) (k : Expressible Q) :
    Expressible (fun W v => P W v → Q W v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,hr⟩ := k
  exact ⟨.imp p r,fun W m S v hv =>
    (Form.sat_imp W S v p r).trans (imp_congr (hp W m S v hv) (hr W m S v hv))⟩
theorem iff (h : Expressible P) (k : Expressible Q) :
    Expressible (fun W v => P W v ↔ Q W v) := by
  simpa only [iff_iff_implies_and_implies] using (h.impl k).conj (k.impl h)
theorem disj (h : Expressible P) (k : Expressible Q) :
    Expressible (fun W v => P W v ∨ Q W v) := by
  simpa only [not_imp_comm, not_imp_not, or_iff_not_imp_left] using h.neg.impl k

theorem bound {R : Z → (α → Z) → Z → Prop}
    (h : Expressible (fun W (v : Option α → Z) => R W (v ∘ some) (v none))) :
    Expressible (fun W v => ∃ x ∈ W, R W v x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.ex p,?_⟩
  intro W m S v hv
  rw [Form.sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  exact hp W m S (bindVar x v) (fun i => by cases i with
    | none => exact hx
    | some j => exact hv j)
theorem univ {R : Z → (α → Z) → Z → Prop}
    (h : Expressible (fun W (v : Option α → Z) => R W (v ∘ some) (v none))) :
    Expressible (fun W v => ∀ x ∈ W, R W v x) := by
  have b := bound (R := fun W v x => ¬ R W v x) h.neg
  simpa only [not_exists, not_and, not_not] using b.neg

theorem bounded {R : Z → (α → Z) → Z → Prop} (i : α)
    (h : Expressible (fun W (v : Option α → Z) => R W (v ∘ some) (v none))) :
    Expressible (fun W v => ∃ x ∈ v i, R W v x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.under i p,?_⟩
  intro W m S v hv
  rw [Form.sat_under m _ _ _ _ (hv i)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  exact hp W m S (bindVar x v) (fun j => by cases j with
    | none => exact m _ (hv i) hx
    | some k => exact hv k)
theorem boundedAll {R : Z → (α → Z) → Z → Prop} (i : α)
    (h : Expressible (fun W (v : Option α → Z) => R W (v ∘ some) (v none))) :
    Expressible (fun W v => ∀ x ∈ v i, R W v x) := by
  have b := bounded (R := fun W v x => ¬ R W v x) i h.neg
  simpa only [not_exists, not_and, not_not] using b.neg

end Expressible

macro "firstOrder" : tactic =>
  `(tactic| repeat' first
    | apply Expressible.link
    | apply Expressible.member
    | apply Expressible.ordered
    | apply Expressible.eq
    | apply Expressible.mapping
    | apply Expressible.conj
    | apply Expressible.iff
    | apply Expressible.disj
    | apply Expressible.neg
    | apply Expressible.bound
    | apply Expressible.bounded
    | apply Expressible.univ
    | apply Expressible.boundedAll
    | apply Expressible.impl)

example : Expressible (fun W (v : Fin 3 → Z) =>
    ∀ i ∈ v 0, ∃ y ∈ W, y ∈ v 1 ∧ (pair i y ∈ v 2 ↔ i = y)) := by
  firstOrder
end
end UniversalDet
