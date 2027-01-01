import Erdos1183.TimeAncient
import Erdos1183.TreeClockProgram
import Erdos1183.TreeClockNative

/-! Fixed constants shared between intervals. Only the local
length enters the column count, cube dimension and padding. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Run Terminal.Neighbourhood Growth Growth.Design
open Erdos1183.Tree.Dyadic Incoming Recipe.Tuning Filter
open scoped Classical BigOperators
noncomputable section

variable {H B n c k C V d i m L N : ℕ} {F : Profile B}

structure Setup (F : Profile B) where
  light : Recipe.Tuning
  heavy : Recipe.Tuning
  denom : ℕ
  k : ℕ
  C : ℕ
  ratio : light.B = B
  cut : light.A = sliceBase B F.R
  peak : heavy.A = sliceBase heavy.B (stopRate F.stop)
  early : 2 ≤ denom

def tune (hB : 0 < B) (hc : 0 < c) (base : ℕ) : Recipe.Tuning where
  A := sliceBase B c
  B := B
  C := 8192*sliceBase B c*B
  Q := Nat.factorial (8192*sliceBase B c*B)
  base := base
  threshold := (slice_base_bounds hB hc rfl rfl).2.1
  capRatio := hB
  room := le_rfl
  pos := Nat.factorial_pos _
  period := fun _ hb hl => Nat.dvd_factorial hb hl

def setup (F : Profile B) (hB : 0 < B) (hV : 0 < V) (hd : 2 ≤ d) (k C base : ℕ) : Setup F :=
  ⟨tune hB F.positive.2.2.2.2.2.1 base,
    tune hV (show 0 < stopRate F.stop from Nat.mul_pos (by decide) F.positive.2.2.2.2.2.2) base,
    d,k,C,rfl,rfl,rfl,hd⟩

def idx (n : ℕ) := lg (lg n)
def uAt (n : ℕ) := parameter (idx n)
def wAt (n : ℕ) := spend (idx n)
def padAt (n : ℕ) := top (idx n)

namespace Setup
variable (A : Setup F)

def lower (n : ℕ) := lg n/A.denom
def rate (A : Setup F) := 8*((A.heavy.C+1)*(2*(3*A.heavy.base))+1) +
  ((A.light.C+1)*(2*(3*A.light.base))+1)+1+quoteCost A.C (fibreCost A.k 1)

structure Scales (A : Setup F) (H n : ℕ) : Prop where
  good : ∀ J, idx n ≤ 2*J → J ≤ idx n →
    Good H B F.c n (uAt n) (wAt n) (Time.exacted J) (padAt n)
  light : A.light.Large n (uAt n) (wAt n) (A.lower n)
  heavy : A.heavy.Large n (uAt n) (wAt n) (A.lower n)
  pay : Pay A.heavy (uAt n) F.stop (padAt n) A.k A.C
  branch : F.c ≤ uAt n
  basis : sliceBase B F.R ≤ uAt n
  depth : sliceStart B F.R ≤ uAt n
  old : H < idx n
  first : 8 ≤ idx n
  query : Time.back (idx n-2) ≤ idx n-2
  rate : A.rate ≤ n

theorem scales (H : ℕ) : ∀ᶠ n in atTop, A.Scales H n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  have hu (k : ℕ) : ∀ᶠ n in atTop, k ≤ uAt n := by
    filter_upwards [hi.eventually (parameter_large k 0)] with n h
    simpa only [uAt,pow_zero,mul_one] using h
  have hd (k : ℕ) : ∀ᶠ n in atTop, k ≤ count (padAt n) := by
    filter_upwards [hi.eventually (large k)] with n h
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h
  have h₀ : Tendsto (fun n => idx n-2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hi.eventually (eventually_ge_atTop (k+2))] with n hn
    omega
  filter_upwards [Clock.good H B F.c,eventually_large A.light _ A.early,
    eventually_large A.heavy _ A.early,hu F.stop,hu (sliceBase A.heavy.B (stopRate F.stop)),
    hd (sliceStart A.heavy.B (stopRate F.stop)),hu A.C,hu (fibreCost A.k 1),hu F.c,
    hu (sliceBase B F.R),hu (sliceStart B F.R),hi.eventually (eventually_gt_atTop H),
    hi.eventually (eventually_ge_atTop 8),h₀.eventually Time.back_before,
    eventually_ge_atTop A.rate] with n hg hl hh ht hb hs hc hf hm h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨hg,hl,hh,⟨F.positive.2.2.2.2.2.2,A.peak,ht,hb,hs,hc,hf⟩,hm,h₁,h₂,h₃,h₄,h₅,h₆⟩

end Setup
end
end Erdos1183.Tree.Compare.Clock

