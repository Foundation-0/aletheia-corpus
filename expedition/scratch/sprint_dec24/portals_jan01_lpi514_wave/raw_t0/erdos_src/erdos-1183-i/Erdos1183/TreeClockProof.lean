import Erdos1183.TreeRectangleBill

/-! Reduce the two clock packets to one short-step exclusion, a
common sparse condition and row tests. The padded rectangle bill
also covers the ordinary cube event. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote
open Erdos1183.Tree.Dyadic Incoming Filter
open scoped Classical BigOperators
noncomputable section

variable {β κ Ω ι : Type} {H B n m L N J : ℕ}
    {F : Profile B} {A : Setup F} {v : Kit H} {C : Catalogue β κ Ω ι}
    {e₀ : ℕ → ℕ} {ω : Ω} {w : ℕ → Bool} {b : Bool} {f : ℕ → ℕ → ℝ} {rate : ℝ}
    {r : Address} {S : Finset ℕ} {t : A.Moment H r.n J}

def denomPeak (A : Setup F) := max A.light.A A.heavy.A
def peakSize (A : Setup F) (n : ℕ) := lg n/A.denomPeak

theorem peakSize_active (A : Setup F) (n : ℕ) :
    A.peakSize n ≤ lg n/A.light.A :=
  Nat.div_le_div_left (le_max_left _ _) A.light.threshold

theorem peakSize_stop (A : Setup F) (n : ℕ) :
    A.peakSize n ≤ lg n/A.heavy.A :=
  Nat.div_le_div_left (le_max_right _ _) A.heavy.threshold

def Brief (A : Setup F) (n : ℕ) (S : Finset ℕ) :=
  Many.SmallFree S (A.peakSize n) (2^(A.lower n))

theorem Brief.old (h : A.Brief n S) (he : e₀ n ≤ 2^(A.lower n)) :
    F.NoTiny n (e₀ n) S := by
  have hB := A.ratio ▸ A.light.capRatio
  have ha := A.peakSize_active n
  rw [A.cut] at ha
  have hh (d : ℕ) (hd : 0 < d) (hl : d ≤ F.R) :
      Many.SmallFree S (threshold B d (lg n)) (e₀ n) := by
    have hd' := (slice_base_bounds hB hd rfl rfl).2.1
    have hy := ha.trans (Nat.div_le_div_left (slice_mono B hl) hd')
    intro z hz x hx
    exact he.trans (Many.SmallFree.mono h
      (hy.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)))) z hz x hx)
  exact ⟨hh _ F.positive.2.2.2.1 (by have := F.chain;omega),
    hh _ F.positive.1 (by have := F.chain;omega)⟩

structure Rows (t : A.Moment H r.n J) (v : Kit H) (m : ℕ) (S : Finset ℕ) : Prop where
  active : t.active.plan.LocalChecks v m S (uAt r.n) A.light.V
  stop : t.stop.plan.LocalChecks v m S (uAt r.n) A.heavy.V
  extra : t.stop.plan.Extra v m S
  grid : ∀ i ≥ A.lower r.n, t.stop.recipe.GridTests i (uAt r.n) A.heavy.V
    (v.book.W m (Time.exacted J)) S
  far : ∀ j, lg r.n/F.stop ≤ j → j*F.c ≤ lg r.n →
    ShortClaims v S (r.n-1) B m (Time.exacted J) (Time.back (idx r.n-2)) (idx r.n-2) A.k
      t.stop.recipe.F j t.stop.plan.loss A.C

theorem Rows.packet (h : Rows (r := r) t v m (r.sites w b)) (hs : 0 ∈ r.shifts)
    (hc : 2*((padAt r.n)^2+1) ≤ uAt r.n)
    (hp : r.Padded (r.sites w b) (v.book.D (padAt r.n)) (pad (padAt r.n)))
    (hd : r.Sparse v.book m (Time.exacted J) (r.sites w b) (uAt r.n*lg r.n))
    (hb : ∀ y ∈ r.shifts, A.Brief r.n (colour w b (r.x+y) r.n)) :
    Packet (r := r) t v m w b := by
  have hu := padded_cube hp hs hc
  exact ⟨⟨hu,hp,hd,fun y hy => Many.SmallFree.mono (hb y hy) (A.peakSize_active _),h.active⟩,
    ⟨hu,hp,hd,fun y hy => Many.SmallFree.mono (hb y hy) (A.peakSize_stop _),h.stop⟩,
    h.extra,h.grid,h.far⟩

end
end Erdos1183.Tree.Compare.Clock.Setup

