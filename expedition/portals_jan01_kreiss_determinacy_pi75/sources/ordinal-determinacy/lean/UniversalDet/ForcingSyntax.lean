import UniversalDet.AtomicTruth

/-!
# Uniform translation of arbitrary formulas

σ labels parameters for the poset presentation. In the class forcing
application σ will be empty. Only the order relation and two local atomic
tests must be supplied. Atomic tests are closed downwards by the translation.
The existential translation asks for a particular name. The resulting
relation is the strong forcing relation, prior to taking regular open values.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Comparison.Hull

abbrev Env (σ : Type) := σ → Z
abbrev Two (σ : Type) := Option (Option σ)
abbrev Three (σ : Type) := Option (Two σ)

structure Code (σ : Type) where
  order : Form (Two σ)
  equal : Form (Three σ)
  member : Form (Three σ)

variable {σ α β : Type}

def put (i : β) (f : α → β) : Option α → β
  | none => i
  | some a => f a

theorem compose_put (w : Env β) (i : β) (f : α → β) :
    w ∘ put i f = bindVar (w i) (w ∘ f) := by
  funext k
  cases k <;> rfl

namespace Code
variable (d : Code σ)

def below (M : Z) (u : Env σ) (p q : Z) :=
  Holds M d.order (bindVar p (bindVar q u))

def test (a : Form (Three σ)) (M : Z) (u : Env σ) (x y r : Z) :=
  Holds M a (bindVar x (bindVar y (bindVar r u)))

def atomic (a : Form (Three σ)) (M : Z) (u : Env σ) (x y p : Z) :=
  ∃ q ∈ M, d.below M u p q ∧ test a M u x y q

def forces (M : Z) (u : Env σ) : {α : Type} → Form α → Env α → Z → Prop
  | _, .eq i j, v, p => d.atomic d.equal M u (v i) (v j) p
  | _, .mem i j, v, p => d.atomic d.member M u (v i) (v j) p
  | _, .pred _, _, _ => False
  | _, .neg φ, v, p => ∀ q ∈ M, d.below M u q p → ¬ forces M u φ v q
  | _, .conj φ ψ, v, p => forces M u φ v p ∧ forces M u ψ v p
  | _, .ex φ, v, p => ∃ x ∈ M, forces M u φ (bindVar x v) p

def atomForm (a : Form (Three σ)) (i j p : β) (b : σ → β) : Form β :=
  .ex (.conj
    (rename (put (some p) (put none (some ∘ b))) d.order)
    (rename (put (some i) (put (some j) (put none (some ∘ b)))) a))

def translate : {α β : Type} → Form α → (α → β) → β → (σ → β) → Form β
  | _, _, .eq i j, f, p, b => d.atomForm d.equal (f i) (f j) p b
  | _, _, .mem i j, f, p, b => d.atomForm d.member (f i) (f j) p b
  | _, _, .pred _, _, p, _ => .neg (.eq p p)
  | _, _, .neg φ, f, p, b =>
    .neg (.ex (.conj (rename (put none (put (some p) (some ∘ b))) d.order)
      (translate φ (some ∘ f) none (some ∘ b))))
  | _, _, .conj φ ψ, f, p, b => .conj (translate φ f p b) (translate ψ f p b)
  | _, _, .ex φ, f, p, b => .ex (translate φ (Option.map f) (some p) (some ∘ b))

theorem holds_atom (M : Z) (w : Env β) (a : Form (Three σ)) (i j p : β) (b : σ → β) :
    Holds M (d.atomForm a i j p b) w ↔ d.atomic a M (w ∘ b) (w i) (w j) (w p) := by
  unfold Holds atomForm
  simp only [Form.sat,sat_rename,compose_put,bindVar]
  rfl

theorem holds_translate (M : Z) (φ : Form α)
    (w : Env β) (f : α → β) (p : β) (b : σ → β) :
    Holds M (d.translate φ f p b) w ↔ d.forces M (w ∘ b) φ (w ∘ f) (w p) := by
  induction φ generalizing β with
  | eq | mem => exact d.holds_atom M w _ _ _ _ _
  | pred => exact iff_false_intro fun h => h rfl
  | conj φ ψ ih jh => exact and_congr (ih w f p b) (jh w f p b)
  | ex φ ih =>
    rw [forces]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    have h := ih (bindVar x w) (Option.map f) (some p) (some ∘ b)
    rw [bind_comp] at h
    exact h
  | neg φ ih =>
    rw [forces]
    have h (q : Z) := ih (bindVar q w) (some ∘ f) none (some ∘ b)
    unfold Holds at *
    rw [translate,Form.sat,Form.sat]
    simp only [Form.sat,sat_rename,compose_put,bindVar,h,not_exists,not_and]
    rfl
end Code
end
end UniversalDet.Forcing
