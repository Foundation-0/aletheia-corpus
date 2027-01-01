import Erdos1183.TreeStatic

/-! Apply the two terminal orientations to the same early sparse
reading and the same later high-precision tests. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote Incoming
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f g : ℕ → ℕ → ℝ}
    {H B n m N k L Q τ J C : ℕ} {v : Kit H} {r : Address} {S : Finset ℕ}
    {F : Profile B} {A : Setup F} {D : Recipe.Tuning} {w : ℕ → Bool} {b : Bool}

structure Served (A : Setup F) (v : Kit H) (m τ : ℕ) (r : Address)
    (w : ℕ → Bool) (b : Bool) : Prop extends A.Static v m τ r w b where
  lines : ∃ J, ∃ t : A.Moment H r.n J, Rows (r := r) t v m (r.sites w b)

namespace Served
variable {W : Setup R.F}
    (h : Served W v m τ (s.label R.wt) R.word R.color)
include h

theorem cap (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) :
    ∃ (P : Recipe) (u : BandPlan H R.B R.F.c P),
      P.N = s.P.length R.wt ∧ u.Early ∧ Cap ↥s.P.active u.cap := by
  obtain ⟨J,t,ht⟩ := h.lines
  have hc := h.toStatic.ready hg hp hz t t.light (W.peakSize_active _) ht.active
  exact ⟨t.active.recipe,t.active.plan,rfl,t.active.z.early t.light,
    (hc.full hg hp hz).cap_active hp⟩

theorem high (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hm : Sweep.fees v m R.F.c R.wt s ≤ R.cross s)
    (hr : (W.rate:ℝ) ≤ R.rate) (l : R.Live s) :
    l.site.High (R.bad s) (R.F.cover s.P R.wt) R.rate (R.cross s) := by
  obtain ⟨J,t,ht⟩ := h.lines
  have hc := h.toStatic.ready hg hp hz t t.light (W.peakSize_active _) ht.active
  refine hc.active hg hp hz hm (t.active.z.early t.light) (t.charge hr).1 l
    ((hc.full hg hp hz).cutoff l ?_)
  change lg (s.label R.wt).n/W.light.A = lg (s.label R.wt).n/sliceBase R.B R.F.R
  rw [W.cut]


theorem stop (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt W.heavy.Q s ≤ R.cross s)
    (hr : (W.rate:ℝ) ≤ R.rate)
    (hm : idx (R.N+1) < m) (hf : R.N < v.book.D (m-1))
    (hl : ¬ R.F.Light s.P R.wt) : R.Closed s := by
  obtain ⟨J,t,ht⟩ := h.lines
  have ha := hp.eligible hg
  have hn : s.P.length R.wt ≤ R.N+1 := (Nat.le_add_left _ _).trans
    (ha.inside _ ha.start)
  have hk : idx (s.label R.wt).n < m := (lg_mono (lg_mono hn)).trans_lt hm
  have hx : ∀ x ∈ (s.label R.wt).sites R.word R.color, x < v.book.D (m-1) := by
    intro x hx
    obtain ⟨u,hu,i,hi,rfl⟩ := Address.region_mem.mp (mem_filter.mp hx).1
    exact (Nat.le_of_lt_succ ((Nat.add_lt_add_left hi _).trans_le (ha.inside _ hu))).trans_lt hf
  obtain ⟨h₁,h₂⟩ := stop_count hp.reached hl
  have hc := h.toStatic.ready hg hp hz t t.heavy (W.peakSize_stop _) ht.stop
  let p := t.stop.z.stop t.stop.h t.pay (t.horizon v hk)
  have hv : BandPlan.HeavyChecks p ((s.label R.wt).sites R.word R.color)
      t.stop.K t.stop.A.V (logCopies s.P) := ⟨ht.extra,ht.grid,hx,ht.far _ h₁ h₂⟩
  have hh := early_grid t.heavy h.scales.early
    (hc.node.cap_shift hp ht.grid t.heavy.pos) (h.toStatic.few hp)
  exact hc.stop hg hp hl hz hv hh (t.charge hr).2.1 (t.charge hr).2.2

end Served
end
end Erdos1183.Tree.Compare.Clock.Setup


