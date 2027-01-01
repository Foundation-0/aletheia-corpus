import UniversalDet.ComparisonHull
import UniversalDet.Tagged

/-!
# Formula relativization for the limit-stage argument

A fixed formula over a set R can be evaluated from R as a parameter.
The translation is constructive on Form. The predicate atom is translated
to false, in agreement with Holds. No ambient satisfaction predicate is
assumed available internally.
-/

namespace UniversalDet.Limit

open ZFSet
noncomputable section

variable {α β : Type} {M W R : Z} {n : ℕ}

def relativize {α β : Type} (i : β) (f : α → β) : Form α → Form β
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .pred a => .neg (.eq (f a) (f a))
  | .neg p => .neg (relativize i f p)
  | .conj p q => .conj (relativize i f p) (relativize i f q)
  | .ex p => .ex (.conj (.mem none (some i))
      (relativize (some i) (Option.map f) p))

theorem sat_relativize_pred (S : Z → Prop) (sub : R ⊆ W) (p : Form α) (i : β) (f : α → β)
    (v : β → Z) (hi : v i = R) :
    (relativize i f p).sat W S v ↔ Holds R p (v ∘ f) := by
  induction p generalizing β with
  | eq | mem => rfl
  | pred => exact iff_false_intro fun h => h rfl
  | neg p ih => exact not_congr (ih i f v hi)
  | conj p q ih ih' => exact and_congr (ih i f v hi) (ih' i f v hi)
  | ex p ih =>
    have h (x : Z) :
        (relativize (some i) (Option.map f) p).sat W S (bindVar x v) ↔
          Holds R p (bindVar x (v ∘ f)) := by
      rw [ih (some i) _ _ hi, Comparison.Hull.bind_comp]
    constructor
    · rintro ⟨x, _, hx, hp⟩
      have hx' : x ∈ v i := hx
      exact ⟨x, hi ▸ hx', (h x).mp hp⟩
    · rintro ⟨x, hx, hp⟩
      have hx' : x ∈ v i := hi.symm ▸ hx
      exact ⟨x, sub hx, hx', (h x).mpr hp⟩

theorem sat_relativize (sub : R ⊆ W) (p : Form α) (i : β) (f : α → β)
    (v : β → Z) (hi : v i = R) :
    Holds W (relativize i f p) v ↔ Holds R p (v ∘ f) :=
  sat_relativize_pred (fun _ => False) sub p i f v hi

/-- Elementarity of a rank cut gives truth equivalence for any finite
type of free variable labels, including nested Option labels. -/
theorem cut_holds (e : Elementary (fun _ => False) R M id)
    [Fintype α] (p : Form α) (v : α → Z) (hv : InModel R v) :
    Holds R p v ↔ Holds M p v := by
  let f := Fintype.equivFin α
  let w := v ∘ f.symm
  have hf : w ∘ f = v := funext fun i => congrArg v (f.symm_apply_apply i)
  have he := e.2 _ (Comparison.Hull.rename f p) w (fun i => hv (f.symm i))
  rw [Comparison.Hull.sat_rename, Comparison.Hull.sat_rename,
      Function.id_comp, hf] at he
  exact he

theorem in_front {v : Fin n → Z} {x : Z} (hx : x ∈ W) (hv : InModel W v) :
    InModel W (Fin.cases x v) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ j => exact hv j

theorem in_bind {v : α → Z} {x : Z} (hx : x ∈ W) (hv : InModel W v) :
    InModel W (bindVar x v) := by
  rintro (_ | i)
  · exact hx
  · exact hv i

theorem sep_rank (m : ModelsZF W) (hR : R ∈ W) {a : Z} (ha : a ∈ W)
    (p : Form (Option (Fin n))) (v : Fin n → Z) (hv : InModel W v) :
    a.sep (fun x => Holds R p (bindVar x v)) ∈ W := by
  let w : Fin (n+1) → Z := Fin.cases R v
  let q := relativize (some 0) (Option.map Fin.succ) p
  have h (x : Z) : Holds W q (bindVar x w) ↔ Holds R p (bindVar x v) := by
    have e := sat_relativize (m.trans _ hR) p (some 0) (Option.map Fin.succ)
      (bindVar x w) rfl
    rw [Comparison.Hull.bind_comp] at e
    exact e
  have eq : a.sep (fun x => Holds R p (bindVar x v)) =
      a.sep (fun x => Holds W q (bindVar x w)) := by
    ext x
    simp only [mem_sep, h]
  rw [eq]
  exact m.sep _ q w (in_front hR hv) a ha

def swap : Option (Option (Fin n)) → Option (Option (Fin (n+2)))
  | none => some none
  | some none => none
  | some (some i) => some (some i.succ.succ)

/-- The image is computed by Separation on the reflecting rank, so no
collection in the intersection is presupposed. -/
theorem image_rank (m : ModelsZF W) (hR : R ∈ W) {a : Z} (ha : a ∈ W)
    (p : Form (Option (Option (Fin n)))) (v : Fin n → Z) (hv : InModel W v) :
    R.sep (fun y => ∃ x ∈ a, Holds R p (bindVar y (bindVar x v))) ∈ W := by
  let w : Fin (n+2) → Z := Fin.cases a (Fin.cases R v)
  let r := relativize (some (some (Fin.succ 0))) swap p
  let q := Form.under (some 0) r
  have h (y : Z) :
      Holds W q (bindVar y w) ↔ ∃ x ∈ a, Holds R p (bindVar y (bindVar x v)) := by
    unfold Holds q
    rw [Form.sat_under m.trans _ _ _ _ ha]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    have hswap : bindVar x (bindVar y w) ∘ swap = bindVar y (bindVar x v) := by
      funext i
      rcases i with _ | (_ | j) <;> rfl
    have he := sat_relativize (m.trans _ hR) p (some (some (Fin.succ 0))) swap
      (bindVar x (bindVar y w)) rfl
    rw [hswap] at he
    exact he
  have eq : R.sep (fun y => ∃ x ∈ a, Holds R p (bindVar y (bindVar x v))) =
      R.sep (fun y => Holds W q (bindVar y w)) := by
    ext y
    simp only [mem_sep, h]
  rw [eq]
  exact m.sep _ q w (in_front ha (in_front hR hv)) R hR

end
end UniversalDet.Limit
