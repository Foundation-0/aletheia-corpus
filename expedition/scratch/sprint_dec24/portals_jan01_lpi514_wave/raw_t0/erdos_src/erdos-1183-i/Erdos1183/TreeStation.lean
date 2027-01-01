import Erdos1183.TreeShortBudget
import Erdos1183.TreeStaticContract
import Erdos1183.TreeCollarWorld
import Erdos1183.TreeSoftCover
import Erdos1183.TreeFirmPrice

/-! The fixed cutoff and the finite-word obligations. Only a single
law is used in this version of the transfer. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Growth Growth.Design Word Address Defect
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {β γ κ Ω ι : Type} [Fintype Ω] {H B L N C m τ : ℕ}
  {v : Kit H} {F : Profile B} {A : Setup F} {e₀ : ℕ → ℕ}
  {μ : Law Ω} {w : Ω → ℕ → Bool} {cat : Catalogue β κ Ω ι}
  {q : β → γ} {p : γ → ℝ} {cheap : Address → Finset γ} {R : ℝ}

structure Cutoff (A : Setup F) (v : Kit H) (τ C L : ℕ) (e₀ : ℕ → ℕ) : Prop where
  min : 2 ≤ L
  room : A.rate ≤ L
  raised : F.floor (exponent B) ≤ L
  clock : ∀ n ≥ L, A.Open H τ n
  start : ∀ n ≥ L, e₀ n ≤ 2^(A.lower n)
  ample : ∀ n ≥ L, Collar.Wide v C B n

theorem cutoffs (hA : A.legal) (v : Kit H) (τ C : ℕ)
    (he : ∀ᶠ n in atTop, e₀ n ≤ 2^(A.lower n)) :
    ∀ᶠ L in atTop, Cutoff A v τ C L e₀ := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((opens hA H τ).and (he.and (Collar.wide v C B)))
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop A.rate,
    eventually_ge_atTop (F.floor (exponent B)),eventually_ge_atTop k] with L hl hr hb ht
  exact ⟨hl,hr,hb,fun n hn => (hk n (ht.trans hn)).1,
    fun n hn => (hk n (ht.trans hn)).2.1,fun n hn => (hk n (ht.trans hn)).2.2⟩

structure Samples (A : Setup F) (v : Kit H) (m τ N L : ℕ) (e₀ : ℕ → ℕ)
    (μ : Law Ω) (w : Ω → ℕ → Bool) : Prop where
  top : idx (N+1) < m
  roof : N < v.book.D (m-1)
  tiny : DisjointTail μ w A.denomPeak N L
  localSets : Pieces.LocalSets μ w N L
  panels : Panels v m τ B N L μ w
  rectangles : Rect.quoted v N L w μ
  many : F.Supplied e₀ N L μ w

def Assessed (A : Setup F) (v : Kit H) (m τ N L C : ℕ) (μ : Law Ω)
    (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) :=
  ∀ ω, 0 < μ.mass ω → ∀ r, Legal F N L r → Past F r → Collar.Safe v.book C N r →
    cat.Passes ω r → Remote.Truncated v.book m (padAt r.n) r.region →
    ∀ b, (∀ y ∈ r.shifts, A.Brief r.n (colour (w ω) b (r.x+y) r.n)) →
    Thin v m τ r (w ω) b ∧ ∃ J, ∃ t : A.Moment H r.n J, Rows (r := r) t v m (r.sites (w ω) b)

def localFee (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :=
  A.charge N L w ω x n + F.extra e₀ N L (exponent B) w ω x n +
    Rect.Firm.bill v N L B w ω x n

def costs (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) (ω : Ω) (x n : ℕ) :=
  A.localFee v e₀ N L w ω x n +
    rootCharge (cat.system F) (N+1) (exponent B) root ω x n

omit [Fintype Ω] in
theorem local_nn (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) : 0 ≤ A.localFee v e₀ N L w ω x n :=
  add_nonneg (add_nonneg (A.charge_nn ..) (F.extra_nn ..)) (Rect.Firm.bill_nn ..)

omit [Fintype Ω] in
theorem costs_nn (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) (ω : Ω) (x n : ℕ) :
    0 ≤ A.costs v e₀ N L w cat ω x n :=
  add_nonneg (A.local_nn ..) (root_nn ..)

theorem Samples.fixed (h : Samples A v m τ N L e₀ μ w) (hc : Cutoff A v τ C L e₀) :
    Fixed μ (A.localFee v e₀ N L w) N (8+8+4) := by
  have h₁ : Fixed μ (A.charge N L w) N 8 :=
    budget (word := fun _ => w) hc.clock (fun _ => h.tiny)
      (fun _ => h.localSets) (fun _ => h.panels)
  have h₂ : Fixed μ (F.extra e₀ N L (exponent B) w) N 8 :=
    Profile.row_budget (word := fun _ => w) (fun _ => h.many) (A.ratio ▸ A.light.capRatio) hc.raised
  have h₃ : Fixed μ (Rect.Firm.bill v N L B w) N 4 :=
    Rect.Firm.budget (word := fun _ => w) (fun _ => h.rectangles)
      (fun n hn => (hc.clock n hn).toScales)
  exact (Budget.plus h₁ h₂).plus h₃

theorem Samples.priced (h : cat.Priced F N μ q p cheap R)
    (hs : Samples A v m τ N L e₀ μ w) (hc : Cutoff A v τ C L e₀) :
    Fixed μ (A.costs v e₀ N L w cat) N (8+8+4+2*(R+1)) :=
  Budget.plus (hs.fixed hc) h.fixed

end
end Erdos1183.Tree.Compare.Clock.Setup

