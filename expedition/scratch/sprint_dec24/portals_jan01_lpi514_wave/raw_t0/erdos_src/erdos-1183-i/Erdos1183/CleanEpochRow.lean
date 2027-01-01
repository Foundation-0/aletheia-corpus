import Erdos1183.CleanCompiledPass
import Erdos1183.CleanReadTrace

/-!
Rows can have different lengths, activating heights, words, targets
and keys. They share a single table bank. The immutable seed includes
all older data and the supermask drawn at the opening of the epoch.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Row (α : Type*) (κ : ℕ → ℕ → Type*) where
  length : ℕ
  height : ℕ
  word : α → Word length
  target : α → Word length
  Z : α → Sites length
  key : α → ∀ t h, Fin length → κ t h

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {J n : ℕ} {R : ℕ → ℝ} {r : Row α κ}

namespace Row

def sample (r : Row α κ) (x : Store α κ U) : Epoch r.length κ :=
  ⟨r.word x.1,r.Z x.1,r.key x.1,unwrap x.2⟩

def Valid (r : Row α κ) (J n : ℕ) (R : ℕ → ℝ) :=
  Scale J r.height r.length (R r.height) ∧ r.height < J+n

def entry (r : Row α κ) (J : ℕ) (R : ℕ → ℝ) (x : α) :=
  quota J r.height r.length (R r.height) 0 ≤ (r.Z x).card ∨
  excess (R r.height) r.height < (errors (r.word x) (r.target x) \ r.Z x).card

def output (r : Row α κ) (J n : ℕ) (x : Store α κ U) :=
  (r.sample x).output J n

def margin (r : Row α κ) (J n : ℕ) (R : ℕ → ℝ) (x : Store α κ U) :=
  R r.height / (4096 * r.height) < ((errors (r.output J n x) (r.target x.1)).card:ℝ)

def task (r : Row α κ) (J : ℕ) (R : ℕ → ℝ) (g : Slot) (x : Store α κ U) :=
  (r.sample x).compiled J r.height (R r.height) (r.target x.1) g.1 g.2

theorem stable (r : Row α κ) {a b : Slot} (ha : a = b ∨ Before a b)
    (x : Store α κ U) (v : Column κ b) :
    r.task J R a (record b x v) = r.task J R a x := by
  have h : ∀ u, Before u a → b ≠ u := by
    intro u hu
    rcases ha with he|hb
    · exact fun he' => hu.ne (he.trans he').symm
    exact (hu.trans hb).ne.symm
  have he : (r.sample (record b x v)).Agrees (r.sample x) a.1 a.2 := by
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · intro t ht
      funext k
      exact preserved (h (t,k) (Or.inl ht)) v
    · intro k hk
      exact preserved (h (a.1,k) (Or.inr ⟨rfl,hk⟩)) v
  exact he.compiled_eq

theorem task_length (r : Row α κ) (g : Slot) (x : Store α κ U) :
    (r.task J R g x).length = r.length := Epoch.length

theorem Valid.length (h : r.Valid J n R) : 0 < r.length := by
  have hn : 0 < 2*(r.length:ℝ) := lt_of_lt_of_le (by positivity) h.1.length_lo
  exact Nat.cast_pos.mp (pos_of_mul_pos_right hn (by norm_num))

theorem Valid.passed {x : Store α κ U} (h : r.Valid J n R) (hz : r.entry J R x.1)
    (ht : ∀ g ∈ program J n, unwrap x.2 g.1 g.2 ∉ (r.task J R g x).bad) :
    r.margin J n R x :=
  Epoch.Checks.terminal (p := r.sample x) ht h.1 h.2 hz

end Row

def drawRate (J : ℕ) (R : ℕ → ℝ) (g : Slot) : Set.Icc (0:ℝ) 1 :=
  if he : gate J g.1 (R g.1) g.2 ∈ Set.Icc (0:ℝ) 1 then
    ⟨gate J g.1 (R g.1) g.2,he⟩ else ⟨0,le_rfl,zero_le_one⟩

theorem drawRate_eq {t h : ℕ} (ht : Large t) (hj : J ≤ t)
    (hr : 0 ≤ R t) (hs : R t ≤ 2^(t/4096)) :
    (drawRate J R (t,h)).1 = gate J t (R t) h := by
  have he : gate J t (R t) h ∈ Set.Icc (0:ℝ) 1 := by
    cases h with
    | zero => exact first_valid ht hj hs hr
    | succ h => exact rate_valid ht.sixteen _ _
  simp [drawRate,he]

def machine (U : Finset Slot) (J : ℕ) (R : ℕ → ℝ) (rs : τ → Row α κ)
    (cost : Slot → ℝ) (fee : ∀ g : Slot, κ g.1 g.2 → ℝ) : Machine α τ κ U where
  test g j := (rs j).task J R g
  rate := drawRate J R
  cost := cost
  fee := fee
  stable _ _ ha j := (rs j).stable ha

end
end Erdos1183.Near.Schedule
