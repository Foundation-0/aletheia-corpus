import Erdos1183.TreeOffspring
import Erdos1183.TreeReference

/-! A node of the finite expansion graph. Every mean is over the
prescribed, finite choices of origin and clean-tile index. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [DecidableEq α]

structure Expansion (P : Node α) (V : Type*) where
  grid : Grid ↥P.active
  label : ℕ → ℕ → Tile → V
  covered : ℕ → ℕ → Finset Tile
  sub : ∀ o ∈ grid.origins, ∀ k ∈ range grid.R, covered o k ⊆ grid.chosen o k
  J : Extension ↥P.active
  A : ℕ
  B : ℕ
  ε : ℝ
  periodic : grid.Periodic
  cap : Cap ↥P.active A
  gap : ∀ i, i+1 < grid.n → 2*grid.D (i+1) ≤ grid.D i
  wide : ∀ i < grid.n, A + grid.R + 1 ≤ grid.D i
  large : ∀ i < grid.n, 2*A+1 ≤ grid.D i
  ratio : ∀ i < grid.n, ((2*grid.D (i+B)+2*A+1 : ℕ) : ℝ) / grid.D i ≤ ε

namespace Expansion

variable {P : Node α} (X : Expansion P V) {wt : α → ℕ} {r K cross : ℝ}

def Meets (r : ℝ) : Prop :=
  Grid.overhead X.grid.R ≤ 1+r ∧ X.grid.rate X.B X.ε ≤ r

variable {X}

theorem Meets.pos (h : X.Meets r) : 0 < r := by
  have hp : 0 < (X.grid.R : ℝ) := Nat.cast_pos.mpr X.grid.positive
  have h1 : 0 < 1 / (X.grid.R : ℝ) := by positivity
  have h2 : 0 < 4 / (X.grid.R : ℝ) := by positivity
  have h3 := h.1
  unfold Grid.overhead at h3
  nlinarith

variable (X)

noncomputable def expense (wt : α → ℕ) : ℝ :=
  𝔼 o ∈ X.grid.origins, 𝔼 k ∈ range X.grid.R,
    (uncovered (P.subwt wt) X.J.entry (X.covered o k) : ℝ)

structure Fits (wt : α → ℕ) (state : V → Node α) (stop : V → Prop) : Prop where
  child : ∀ o ∈ X.grid.origins, ∀ k ∈ range X.grid.R, ∀ T ∈ X.grid.chosen o k,
    state (X.label o k T) = P.child wt T
  continues : ∀ o ∈ X.grid.origins, ∀ k ∈ range X.grid.R, ∀ T ∈ X.grid.chosen o k,
    ¬stop (X.label o k T) → T ∈ X.covered o k

variable [Fintype α]

def Paid (wt : α → ℕ) (r K cross : ℝ) : Prop :=
  ∀ o ∈ X.grid.origins, ∀ k ∈ range X.grid.R,
    (P.copies : ℝ) * (outside ↥P.active (X.grid.chosen o k)).card ≤
    cross + K * ((uncovered (P.subwt wt) X.J.entry (X.covered o k) : ℝ) + r * P.length wt)

theorem paid_of_split {L U : ℕ} {H : Finset ↥P.active → Prop}
    (hl : ∀ t, (lowTime H t).card ≤ L)
    (hu : ∀ o ∈ X.grid.origins, ∀ k ∈ range X.grid.R,
      (omitted ↥P.active (X.grid.chosen o k)).card ≤ U)
    (hh : ∀ o ∈ X.grid.origins, ∀ k ∈ range X.grid.R,
      (P.copies : ℝ) * (highOutside H (X.covered o k)).card + (P.copies : ℝ)*U*L ≤
      cross + K * ((uncovered (P.subwt wt) X.J.entry (X.covered o k) : ℝ) + r * P.length wt)) :
    X.Paid wt r K cross := by
  intro o ho k hk
  have h1 := (outside_bound (X.sub o ho k hk) (fun t _ => hl t)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right L (hu o ho k hk)) _)
  have h2 := Nat.mul_le_mul_left P.copies h1
  rw [Nat.mul_add,← Nat.mul_assoc] at h2
  exact le_trans (by exact_mod_cast h2) (hh o ho k hk)

variable {X} {state : V → Node α} {stop : V → Prop} [Fintype V]

omit [Fintype α] in
theorem Fits.mean (h : X.Fits wt state stop) (f : Node α → ℝ) :
    (∑ w, X.grid.offspring X.label w * f (state w)) = X.grid.mean (fun T => f (P.child wt T)) :=
  X.grid.offspring_mean X.label (f := fun w => f (state w))
    (fun o ho k hk T ht => congrArg f (h.child o ho k hk T ht))

omit [Fintype α] in
theorem Fits.length (h : X.Fits wt state stop) (hwt : ∀ x, 0 < wt x) (hr : X.Meets r) :
    (∑ w, X.grid.offspring X.label w * ((state w).length wt : ℝ)) ≤
      (1+r) * P.length wt := by
  rw [h.mean (fun Q => (Q.length wt : ℝ))]
  exact (Node.mean_length X.periodic hwt X.cap X.gap X.wide).trans
    (mul_le_mul_of_nonneg_right hr.1 (Nat.cast_nonneg _))

theorem Fits.cost (h : X.Fits wt state stop) (hp : P.Separated)
    (hwt : ∀ x, 0 < wt x) (hr : X.Meets r) {f : ℕ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    (∑ w, X.grid.offspring X.label w * (state w).cost wt f) ≤
      (1+r) * P.cost wt f := by
  rw [h.mean (fun Q => Q.cost wt f)]
  exact (hp.mean_cost X.periodic hwt hf X.cap X.large X.ratio).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hr.2 _) (P.cost_nn wt hf))


omit [Fintype α] in
theorem Fits.ongoing (h : X.Fits wt state stop)
    (hwt : ∀ x, 0 < wt x) (hr : X.Meets r) :
    X.expense wt +
      ∑ w, X.grid.offspring X.label w *
        Flow.ongoing stop (fun v => ((state v).length wt : ℝ)) w ≤
      (1+r) * P.length wt := by
  have he := X.grid.offspring_cover X.label
    (f := fun v => ((state v).length wt : ℝ)) (a := fun T => ((P.child wt T).length wt : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun o ho k hk T ht => by rw [h.child o ho k hk T ht])
    h.continues
  exact (add_le_add_right he _).trans
    ((Node.mean_uncovered X.periodic hwt X.cap X.gap X.wide X.J.valid X.covered X.sub).trans
      (mul_le_mul_of_nonneg_right hr.1 (Nat.cast_nonneg _)))

theorem Fits.score (h : X.Fits wt state stop) (hp : P.Separated) (hb : X.Paid wt r K cross) :
    (P.score : ℝ) ≤ cross + K * (X.expense wt + r * P.length wt) +
      ∑ w, X.grid.offspring X.label w * ((state w).score : ℝ) := by
  rw [h.mean (fun Q => (Q.score : ℝ))]
  refine (hp.mean_score wt X.grid).trans (add_le_add_left ?_ _)
  have he := expect_le_expect (s := X.grid.origins) fun o ho =>
    expect_le_expect (s := range X.grid.R) fun k hk => hb o ho k hk
  have hr := nonempty_range_iff.mpr X.grid.positive.ne'
  simpa only [expense,expect_add_distrib,← mul_expect,expect_const hr,
    expect_const X.grid.nonempty] using he

end Expansion
end Erdos1183.Tree

