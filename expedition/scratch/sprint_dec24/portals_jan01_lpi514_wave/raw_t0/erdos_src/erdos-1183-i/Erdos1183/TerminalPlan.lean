import Erdos1183.TerminalGiantChoice
import Erdos1183.TerminalGiantRates

/-! One-band numerical decisions and the remaining row tests.
A primary row is maximal on the exact heavy projection, and its
absolute placement and length are not preselected. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

structure Plan where
  d : ℕ
  Q : ℕ
  b : ℕ
  h : ℕ
  p : ℕ
  t : ℕ
  cap : ℕ
  s : ℕ → ℕ
  r : ℕ → ℕ
  m : ℕ → ℕ
  z : ℕ → ℕ
  deficit : ℕ
  bonus : ℕ
  overlap : ℕ
  ratio : ℕ
  height : ℕ
  rare : ℕ
  event : ℕ
  margin : ℕ
  gain : ℕ
  rank : ℕ
  base : ℕ
  err : ℕ
  wins : ℕ → ℕ → ℕ

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {A e n : ℕ} {D : Finset ℕ}

namespace Plan

def extra (R : Plan) (σ : Scope) :=
  runCost R.Q σ.g R.t R.p + boundaryCost σ.g R.p

def charge (R : Plan) (σ : Scope) := R.base*2^(R.extra σ)*R.event

def Allowed (R : Plan) (e : ℕ) := 0 < e ∧ R.d ≤ R.Q*e ∧ e < 2*R.d

def Length (R : Plan) (A : ℕ) := 2*R.b ≤ A ∧ A ≤ R.cap

def Main (R : Plan) (v : RunRow) := R.Allowed v.step ∧ R.Length v.gaps

def threshold (R : Plan) (A : ℕ) := A+R.bonus

structure Fit (R : Plan) (σ : Scope) (A : ℕ) : Prop where
  scale : RunScale R.Q σ.g R.b R.h R.p A R.t (R.s A)
  upper : A ≤ R.s A + R.z A
  tight : R.r A+(R.z A+1)*R.z A ≤ R.s A
  spare : R.r A+boundaryCost σ.g R.p+σ.g ≤ R.s A
  majority : A ≤ 2*R.m A
  long : R.r A ≤ A
  union : R.threshold A+R.deficit+R.deficit+2*(2*σ.h)+R.m A ≤ 2*R.r A
  meet : R.threshold A + 2 + R.overlap ≤
    (A+1-R.deficit)+(2*R.b+1-R.deficit)
  saved : ∀ n, σ.L ≤ n → n < σ.M →
    2^σ.g*(R.wins n A*R.rank)*2^(A+R.extra σ) ≤ R.err

structure Good (R : Plan) (σ : Scope) (U : Angle.Frame ι M key) : Prop where
  positive : 0 < R.Q
  high : σ.h ≤ R.b
  slack : σ.p ≤ R.p
  below : R.Q*σ.H < R.d
  small : R.base*σ.L*2^(R.extra σ) ≤ R.err
  allowed : ∀ e, R.Allowed e → e ≤ σ.T ∧ R.h*e ≤ σ.T ∧ R.cap*e+σ.H ≤ σ.T
  compare : ∀ e f, R.Allowed e → R.ratio*R.d ≤ f →
    R.cap*e < (R.overlap+1)*f
  tall : ∀ e, R.Allowed e → e ≤ R.height*σ.L
  reach : R.d ≤ R.height*σ.L
  room : (R.cap:ℤ) ≤ M
  budget : Budget U R.cap R.height R.rare R.event R.margin
  density : Rates U σ R.d R.gain
  fit : ∀ A, R.Length A → R.Fit σ A

structure Tests (R : Plan) (σ : Scope) (S : Finset ℕ) (key : ℤ → γ) : Prop where
  cap : ∀ e, R.Allowed e → RowBound S e R.cap
  joint : ∀ v, R.Main v → ∀ n, σ.L ≤ n → n < σ.M →
    Jointed S key v R.Allowed n v.gaps (R.r v.gaps) (R.m v.gaps)
      (R.wins n v.gaps) R.rare R.deficit (R.threshold v.gaps)
  overlap : ∀ v, R.Main v → ∀ n, σ.L ≤ n → n < σ.M →
    ∀ b f, R.ratio*R.d ≤ f →
    OverlapWins S key v ⟨b,f,2*R.b⟩ n (R.wins n v.gaps) R.rare R.deficit (R.threshold v.gaps)

structure Inputs (R : Plan) (σ : Scope) (wt : α → ℕ) (S : Finset ℕ) : Prop where
  pos : ∀ x, 0 < wt x
  anti : ∀ e, R.Allowed e → AntichainBound wt e R.Q R.h σ.h σ.p
  single : ∀ Y v, R.Main v → weight wt Y < σ.M → AllStarts S wt Y v →
    LightCap wt Y R.rank ∧
    (Tree.traces Y).card*2^v.gaps ≤ R.base*max (weight wt Y) σ.L

theorem Good.legal (h : R.Good σ U) (hi : R.Inputs σ wt S) (he : R.Allowed e) :
    Legal wt σ.T σ.h σ.p e :=
  Legal.of_bound h.positive (h.allowed e he).1 (h.allowed e he).2.1 (hi.anti e he)

theorem Good.tiny (h : R.Good σ U) (he : R.Allowed e) : σ.H < e :=
  Nat.lt_of_mul_lt_mul_left (h.below.trans_le he.2.1)

theorem Good.steps (h : R.Good σ U) (hd : ∀ d ∈ D, R.d ≤ d ∧ d < 2*R.d)
    (he : stepSet D R.Q e) : R.Allowed e :=
  ⟨he.pos,stepSet.range hd h.positive he⟩

theorem Good.ordinary (h : R.Good σ U) (he : R.Allowed e)
    (ha : R.Length A) {x : ℕ} (hx : x ≤ σ.H) :
    ((R.r A*e+x:ℕ):ℤ) ≤ 3*M^2*(R.d:ℤ) := by
  have hs := (h.fit A ha).long.trans ha.2
  have ht := (Nat.add_le_add (Nat.mul_le_mul_right e hs) hx).trans (h.allowed e he).2.2
  have hh : R.r A*e+x ≤ σ.E :=
    ht.trans (Nat.le_mul_of_pos_left σ.T h.density.many)
  exact (show ((R.r A*e+x:ℕ):ℤ) ≤ σ.E by exact_mod_cast hh).trans h.density.exception

end Plan
end
end Erdos1183.Terminal.Run
