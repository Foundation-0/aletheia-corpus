import Erdos1183.TreeRate

/-! Build a live expansion from a numerical band specification. Label
and coverage rules are separate. A covered child may stop immediately. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}

structure Step (P : Node α) (wt : α → ℕ) where
  band : Band
  A : ℕ
  H : ℕ
  M : ℕ
  c : ℕ
  J : Extension ↥P.active
  fail : ℕ → Tile → Prop
  cover : ℕ → ℕ → Tile → Prop
  cap : Cap ↥P.active A
  rates : Rate.Supports band (P.length wt) A c
  shrink : ((band.period 0 + 2*A)*H + 1)^16 ≤ P.length wt

namespace Step
variable (s : Step P wt) (label : ℕ → ℕ → Tile → V) {o k : ℕ} {T : Tile}

noncomputable def grid :=
  s.band.plan (P.subwt wt) s.M s.H s.fail

noncomputable def covered (o k : ℕ) := (s.grid.chosen o k).filter (s.cover o k)

noncomputable def run : Expansion P V where
  grid := s.grid
  label := label
  covered := s.covered
  sub := fun _ _ _ _ => filter_subset _ _
  J := s.J
  A := s.A
  B := Rate.lag (Rate.scale (P.length wt)) s.c
  ε := 3 / 512^(Rate.lag (Rate.scale (P.length wt)) s.c)
  periodic := s.band.periodic _ _ _ _
  cap := s.cap
  gap := fun i hi => s.band.gap (Nat.lt_succ_self i) hi
  wide := fun _ hi => (s.rates.width hi).1
  large := fun _ hi => (s.rates.width hi).2
  ratio := fun _ hi => s.band.epsilon hi (s.rates.bound hi)

theorem meets : (s.run label).Meets (Rate.error (P.length wt)) :=
  s.rates.fits

theorem clean (ht : T ∈ s.grid.chosen o k) : T.Clean ↥P.active :=
  (s.band.accepted ht).2.1

theorem whole (ht : T ∈ s.grid.chosen o k) : T.Whole ↥P.active :=
  (s.band.accepted ht).1

theorem eligible (ht : T ∈ s.grid.chosen o k) :
    Eligible (P.subwt wt) s.M s.H T :=
  (s.band.accepted ht).2.2.1

theorem passed (ht : T ∈ s.grid.chosen o k) : ¬ s.fail o T :=
  (s.band.accepted ht).2.2.2.1

theorem lengths (ht : T ∈ s.grid.chosen o k) (hwt : ∀ x, 0 < wt x) :
    s.band.period (s.band.n-1) ≤ (P.child wt T).length wt + s.A ∧
    (P.child wt T).length wt ≤ (s.band.period 0 + 2*s.A)*s.H + 1 := by
  rw [P.child_length]
  exact s.band.widths ht s.cap (P.subwt_pos hwt)

theorem contracts (ht : T ∈ s.grid.chosen o k) (hwt : ∀ x, 0 < wt x) :
    (P.child wt T).length wt ^ 16 ≤ P.length wt :=
  (Nat.pow_le_pow_left (s.lengths ht hwt).2 16).trans s.shrink

theorem grows (ht : T ∈ s.grid.chosen o k) (hwt : ∀ x, 0 < wt x) :
    4 * Rate.error (P.length wt) ≤ Rate.error ((P.child wt T).length wt) :=
  Rate.grows s.rates.eight (Nat.zero_lt_succ _) (s.contracts ht hwt)

variable [Fintype α] {w : ℕ → Bool} {b : Bool} {N : ℕ}

theorem child (ht : T ∈ s.grid.chosen o k) (hp : P.Separated)
    (hf : P.Feasible wt w b N) :
    (P.child wt T).Separated ∧ (P.child wt T).Feasible wt w b N ∧
    (P.child wt T).copies ≤ P.copies * s.M ∧
    (P.child wt T).footprint wt ⊆ P.footprint wt := by
  have h := s.clean ht
  refine ⟨hp.child h wt,hf.child hp h,?_,hp.inherited h wt⟩
  rw [hp.child_copies]
  exact Nat.mul_le_mul_left _ (s.eligible ht).1

end Step
end Erdos1183.Tree
