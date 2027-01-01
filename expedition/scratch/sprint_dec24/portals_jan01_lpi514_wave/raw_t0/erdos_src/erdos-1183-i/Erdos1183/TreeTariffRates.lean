import Erdos1183.TreeTariffBand
import Erdos1183.TreeTariffOne
import Erdos1183.TerminalRowRoom

/-! The lower length of a carried row supplies the floor for
the three-run and two-run gains. Its upper bound leaves room
for the stochastic pruning allowance after a phase filter. -/

namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Tree.Incoming
open scoped Classical BigOperators
noncomputable section

variable {H B τ C D L N n j r q i : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U Y : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {v u : RunRow}

namespace Far
variable (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n)

theorem Eligible.short (hv : Eligible F n v) : v.gaps ≤ lg n :=
  hv.2.2.trans (Nat.div_le_self _ _)

theorem loss {J : ℕ} (t : A.Moment H n J) : t.stop.plan.loss ≤ wAt n :=
  t.heavy.loss (t.good J t.fresh t.before).budget

theorem pay {k : ℕ} (hr : r ≤ wAt n) (hk : 0 < k) : 2^r ≤ (2^wAt n)^k :=
  (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr).trans (Nat.le_self_pow hk.ne' _)

theorem lead_stop (A : Setup F) (n : ℕ) : lead A n ≤ lg n/F.stop :=
  lead.small F.positive.2.2.2.2.2.2 (by unfold Run.divisor;omega) _

include z in
theorem Eligible.length (hv : Eligible F n v) :
    2^64 ≤ v.gaps ∧ 10*increment A n ≤ 3*(v.gaps+1) ∧
      5*increment A n ≤ 2*(v.gaps+1) := by
  have ht := (lead_stop A n).trans hv.2.1
  rw [increment.eq]
  have := z.len
  omega


include z in
theorem Eligible.span (hv : Eligible F n v) :
    Conic.Broad v.gaps (2^wAt n) ((((2^wAt n)^256):ℕ):ℤ) := by
  refine ⟨z.size,?_,?_⟩
  · have hh := z.len.trans z.lead_le
    refine le_trans ?_ ((Run.volume.length (show 1 ≤ lg n by omega)).trans z.ready)
    have := hv.2.2
    omega
  have hh : ((2:ℕ)^wAt n)^32 ≤ (2^wAt n)^256 := Nat.pow_le_pow_right (by positivity) (by decide)
  exact_mod_cast hh

include z in
theorem coarser (x y : ℕ) (he : Anchor.fair P (idx n-C) x = Anchor.fair P (idx n-C) y) :
    Coarse P n x = Coarse P n y := by
  have hh : idx n-C ≤ idx n-2 := by have := z.cal.reach; omega
  exact Layout.key_eq.mpr ((Layout.key_eq.mp he).mono (back_mono hh) hh le_rfl)

include z h in
theorem distant : Anchor.Distant P S U N (idx n-C) := by
  have hh := h.high.high
  exact ⟨h.high.zero,z.early,(border_mono (Nat.le_add_right _ _)).trans hh,
    fun x hx => Nat.le_of_lt_succ (mem_range.mp (h.box.within hx)),h.box.tierEdge⟩

include z h in
theorem deficit (hv : Eligible F n v) (ω : Ω) (hω : ω ∈ E) (i : ℕ)
    (hi : P.book.Band i v.step) :
    Within (Coarse P n) v (success (X ω) (n-1) [v]) (Remote.losses i) := by
  have hh : idx n-C ≤ idx n-2 := by have := z.cal.reach; omega
  exact (distant h z).bound (h.guarded ω hω) (h.subset ω hω) hi (le_max_right _ _)
    hh hv.1.le (lt_of_lt_of_le (by decide) (hv.length z).1) hv.short



include h z

theorem row (hv : Eligible F n v) (hr : r ≤ wAt n) :
    let q := bill D (F.c+3) n
    let M := (v.gaps+2)*(2*(n-1+2))
    let Z := fun ω => boxCenters P.book (idx n-2) A.k (idx n+2) (n-1) v (X ω)
    Costs μ E q M (fun ω =>
      Remote.Ordinary (X ω) (n-1) (Coarse P n) v A.C r (Z ω) (2^wAt n)) ∧
    ∀ Φ, Costs μ E q M (fun ω =>
      Remote.Prescribed (X ω) (n-1) (Coarse P n) v A.C (Z ω) (2^wAt n) Φ) := by
  have ht := z.tariff h hv.2.2
  have hc : 16 ≤ A.C := (show 16 ≤ 256 by decide).trans z.cal.price
  have hl : n-1 < v.step := (Nat.sub_le ..).trans_lt hv.1
  have hn : 2 ≤ (2^wAt n)^256 :=
    (show 2 ≤ 256 by decide).trans (z.size.trans (Nat.le_self_pow (by decide) _))
  have hg := h.t.good _ h.t.fresh h.t.before
  have hu := P.kit.ready P.top (by omega : 0 < (2^wAt n)^256) hn hg.reach hg.reach
  have ho := (z.box h).options (z.bits hv.short) (n-1)
  have hb : n.sqrt ≤ n-1+1 := (Nat.sqrt_le_self _).trans (by omega)
  have h₀ := (hv.length z).1
  have h₁ := (hv.length z).2.2
  exact ⟨Remote.ordinary_price ht (coarser z) hc (pay hr (by decide)) (hv.span z)
      hu.frame h₀ hl ho.2 ho.1 h₁ hb,
    Remote.prescribed_price ht (coarser z) hc (hv.span z) hu.frame h₀ hl ho.2 ho.1 h₁
      (by rw [Nat.sub_add_cancel z.npos])⟩

end Far
end
end Erdos1183.World

