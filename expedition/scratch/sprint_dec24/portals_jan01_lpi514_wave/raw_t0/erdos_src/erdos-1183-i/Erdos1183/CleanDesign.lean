import Erdos1183.CleanPalette

/-!
A fixed tested key has one deterministic list of possible rows.
Its prices, old-site exceptions, and distinct tokens for charging
the old process are fixed before any comparison law is chosen.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Design (τ : Type*) (κ : ℕ → ℕ → Type*) (M F γ : Type*) where
  size : τ → ℕ
  active : τ → Prop
  form : ∀ j, active j → Form (size j) κ
  letters : ∀ j, Symbols (size j) M F
  palette : Palette τ M F
  token : ∀ j, Fin (size j) → γ
  unique : ∀ j, Function.Injective (token j)
  collision : ∀ j, ∀ hj : active j, ∀ k, active k → ∀ x y,
    token j x = token k y → (letters j).main x ∈ palette.signs k (form j hj).i

variable {τ M F γ : Type*} {κ : ℕ → ℕ → Type*}

namespace Design
variable (D : Design τ κ M F γ)
  [DecidableEq M] [DecidableEq F]

def hits (h : List τ) (j : τ) (hj : D.active j) :=
  D.palette.hits (D.form j hj).i h (D.letters j)

def price (h : List τ) (j : τ) :=
  if hj : D.active j then (D.hits h j hj).price (D.form j hj) else Price.zero

theorem restored (h : List τ) (j : τ) :
    (D.price h j).base ≤ (D.price h j).upper := by
  rw [price]
  split
  · exact Hits.restored _ _
  exact le_rfl

variable [DecidableEq γ]

def sites (h : List τ) (j : τ) : Finset γ :=
  if hj : D.active j then (D.hits h j hj).sites (D.form j hj) (D.token j) else ∅

theorem token_of_mem {h : List τ} {j : τ} {e : γ} (he : e ∈ D.sites h j) :
    ∃ (hj : D.active j) (x : Fin (D.size j)),
      D.token j x = e ∧ x ∉ (D.hits h j hj).main := by
  rw [sites] at he
  split at he
  · next hj =>
    rw [Hits.sites] at he
    split at he
    · obtain ⟨x,hx,h⟩ := mem_image.mp he
      exact ⟨hj,x,h,(mem_sdiff.mp hx).2⟩
    exact False.elim (notMem_empty _ he)
  exact False.elim (notMem_empty _ he)

theorem distinct (h : List τ) : Distinct D.sites h := by
  induction h with
  | nil => exact trivial
  | cons j h ih =>
    refine ⟨disjoint_left.mpr ?_,ih⟩
    intro e he hj
    obtain ⟨l,k,hk,he⟩ := prior_occurs he
    obtain ⟨hka,y,hy,_⟩ := D.token_of_mem he
    obtain ⟨hja,x,hx,hnew⟩ := D.token_of_mem hj
    have hcol := D.collision j hja k hka x y (hx.trans hy.symm)
    exact hnew (mem_filter.mpr ⟨mem_univ _, named
      (S := fun m => D.palette.signs m (D.form j hja).i) ⟨k,hk.member,hcol⟩⟩)

end Design
end
end Erdos1183.Near.Schedule
