import Erdos1183.TreeClockAddress

/-! Each visible copy of a genuinely open vertex has a cheap local
defect bill. Thus all polynomially priced local tests may be assumed
simultaneously on the copied intervals of the address. -/

namespace Erdos1183.Tree
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {L B N : ℕ} {r : Address} {F : Profile B}

structure Address.Eligible (F : Profile B) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : ℕ → Bool) (b : Bool) (f : ℕ → ℕ → ℝ) (r : Address) : Prop where
  enough : L ≤ r.n
  start : 0 ∈ r.shifts
  inside : ∀ t ∈ r.shifts, r.x+t+r.n ≤ N+1
  few : r.shifts.card^F.c ≤ r.n
  old : r.old ⊆ r.shifts
  cheap : ∀ t ∈ r.shifts, f (r.x+t) r.n < (r.n:ℝ)^(exponent B+2)
  window : ∀ t ∈ r.shifts, let S := colour w b (r.x+t) r.n
    F.Native e₀ r.n S ∧ F.Tests r.n S

def Catalogue.Passes (C : Catalogue β κ Ω ι) (ω : Ω) (r : Address) : Prop :=
  ∀ x ∈ C.tests r, ω ∉ C.event x

theorem Address.Eligible.smaller {w : ℕ → Bool} {b : Bool} {g : ℕ → ℕ → ℝ}
    (h : Address.Eligible F e₀ N L w b f r) (hg : ∀ x n, g x n ≤ f x n) :
    Address.Eligible F e₀ N L w b g r :=
  {h with cheap := fun _ ht => (hg _ _).trans_lt (h.cheap _ ht)}

namespace Board.Pending
variable (hp : R.Pending e₀ L s)
include hp

theorem cheap (hg : R.Gate e₀ L f) :
    ∀ t ∈ s.P.shifts R.wt, f (s.P.base+t) (s.P.length R.wt) <
      (s.P.length R.wt:ℝ)^(exponent R.B+2) := by
  intro t ht
  obtain ⟨V,hv,rfl⟩ := mem_image.mp ht
  by_contra! h
  have hx := Nat.mul_le_mul hp.healthy (Nat.pow_le_pow_left hp.reached.few 2)
  have hy : (s.P.copies:ℝ)^2*s.P.score ≤ f (s.P.start R.wt V) (s.P.length R.wt) := by
    apply le_trans _ h
    rw [mul_comm,pow_add]
    exact_mod_cast hx
  have hh := Defect.paid hg.nonneg hp.reached.feasible hv hy
  apply hp.unpaid
  unfold Closed
  rw [hg.price]
  exact (Node.low_fee (le_trans (by positivity) hg.large)
    (s.P.cost_nn _ (Defect.nonneg hg.nonneg R.N)) hh).trans
    (le_add_of_nonneg_left (hg.nn s))

theorem eligible (hg : R.Gate e₀ L f) :
    Address.Eligible R.F e₀ R.N L R.word R.color f (s.label R.wt) :=
  ⟨hp.big,s.P.shift_zero _,fun _ h => hp.reached.feasible.shift_length h,
   (Nat.pow_le_pow_left (s.P.shift_card R.wt) _).trans hp.reached.count,hp.reached.old_subset,
   hp.cheap hg,hp.tested⟩

theorem passes : R.C.Passes R.sample (s.label R.wt) := hp.reached.primitive

end Board.Pending
end
end Erdos1183.Tree

