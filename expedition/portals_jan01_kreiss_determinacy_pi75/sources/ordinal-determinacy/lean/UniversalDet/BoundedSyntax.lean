import UniversalDet.SetTruth

/-!
# Uniform syntax for the union of the bounded orders

No predicate for the whole forcing is added to the ground language.
The two inputs are ordinary pure formulas. A name is any ground set.
For atomic statements we find a common prefix covering every condition
in a transitive bound of the two names.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet
variable {α β : Type}

def erase : {α : Type} → Form α → Form α
  | _, .eq i j => .eq i j
  | _, .mem i j => .mem i j
  | _, .pred i => .neg (.eq i i)
  | _, .neg p => .neg (erase p)
  | _, .conj p q => .conj (erase p) (erase q)
  | _, .ex p => .ex (erase p)

theorem erase_eq (φ : Form α) (M : Z) (S : Z → Prop) (v : Env α) :
    (erase φ).sat M S v ↔ Holds M φ v := by
  induction φ with
  | eq | mem => rfl
  | pred => exact iff_false_intro fun h => h rfl
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex _ ih => exact exists_congr fun x => and_congr Iff.rfl (ih (bindVar x v))

theorem pure_expr (φ : Form α) (f : α → β) :
    Expressible (fun M v => Holds M φ (v ∘ f)) :=
  ⟨Comparison.Hull.rename f (erase φ),fun _ _ _ _ _ =>
    (Comparison.Hull.sat_rename _ _ _ _ _).trans (erase_eq _ _ _ _)⟩

/-- Two formulas for a class relation and for the set presentations of
its prefixes. The order formula includes its domain. -/
structure Presentation where
  order : Form (Two Empty)
  stages : Form (Two Empty)

namespace Presentation
variable (s : Presentation)

def binary (φ : Form (Two Empty)) (M p q : Z) :=
  Holds M φ (bindVar p (bindVar q Empty.elim))

def le := binary s.order
def stage := binary s.stages

theorem binary_code (φ : Form (Two Empty)) (i j : α) :
    Expressible (fun W v => binary φ W (v i) (v j)) := by
  have h := pure_expr φ (put i (put j Empty.elim))
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun M m S v hv => (hp M m S v hv).trans ?_⟩
  have eq : v ∘ (Empty.elim : Empty → α) = Empty.elim := funext fun i => i.elim
  change Holds M φ (v ∘ put i (put j Empty.elim)) ↔ _
  rw [compose_put,compose_put,eq]
  rfl

def block (M P R B : Z) :=
  s.stage M P R ∧ ∀ r ∈ B, s.le M r r → r ∈ P

def localTest (T : Z → Z → Z → Z → Z → Z → Prop) (M x y p : Z) :=
  ∃ B ∈ M, x ∈ B ∧ y ∈ B ∧ BaseTrans B ∧
    ∃ P ∈ M, ∃ R ∈ M, s.block M P R B ∧ p ∈ P ∧ T M P R x y p

theorem local_code (T : Z → Z → Z → Z → Z → Z → Prop)
    (expr : ∀ {β : Type} (i j x y p : β),
      Expressible (fun M v => T M (v i) (v j) (v x) (v y) (v p)))
    (x y p : α) :
    Expressible (fun M v => s.localTest T M (v x) (v y) (v p)) := by
  unfold localTest
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.member
  apply Expressible.conj
  · apply Expressible.member
  apply Expressible.conj
  · unfold BaseTrans; firstOrder
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · unfold block stage le
    apply Expressible.conj
    · apply binary_code
    apply Expressible.boundedAll
    apply Expressible.impl
    · apply binary_code
    · apply Expressible.member
  · apply Expressible.conj
    · apply Expressible.member
    · apply expr

def code : Code Empty :=
  ⟨s.order,
    (s.local_code EqAt (@eq_code) (α := Three Empty)
      none (some none) (some (some none))).choose,
    (s.local_code Reply (@reply_code) (α := Three Empty)
      none (some none) (some (some none))).choose⟩

theorem test_spec {M x y p : Z} (m : M.IsTransitive)
    (hx : x ∈ M) (hy : y ∈ M) (hp : p ∈ M) :
    (Code.test s.code.equal M Empty.elim x y p ↔ s.localTest EqAt M x y p) ∧
    (Code.test s.code.member M Empty.elim x y p ↔ s.localTest Reply M x y p) := by
  have hv : InModel M (bindVar x (bindVar y (bindVar p Empty.elim))) :=
    (((show InModel M (Empty.elim : Empty → Z) from fun i => i.elim).cons hp).cons hy).cons hx
  exact ⟨(s.local_code EqAt (@eq_code) (α := Three Empty)
      none (some none) (some (some none))).choose_spec _ m _ _ hv,
    (s.local_code Reply (@reply_code) (α := Three Empty)
      none (some none) (some (some none))).choose_spec _ m _ _ hv⟩

end Presentation
end
end UniversalDet.Forcing
