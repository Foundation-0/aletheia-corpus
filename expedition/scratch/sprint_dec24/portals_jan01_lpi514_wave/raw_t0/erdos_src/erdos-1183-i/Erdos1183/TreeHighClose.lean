import Erdos1183.TreeAngularSum

/-! The active high estimate at an actual site. The additional unit
of rate absorbs the residual left by the angular concentration test. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Run Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H Q : ℕ} {v : Kit H} {S : Finset ℕ}
    {u : BandPlan H R.B R.F.c P}

theorem absorb {a b c x y r z : ℝ} (hx : x ≤ y) (hc : c+1 ≤ r)
    (hb : 0 ≤ b) (hz : 0 ≤ z) (h : a ≤ x+z+c*(b+z)) : a ≤ y+r*(b+z) := by
  have ht := mul_le_mul_of_nonneg_right hc (add_nonneg hb hz)
  linarith only [ht,h,hx,hb]

namespace AtNode
variable (t : AtNode R u v m S s)
include t

theorem active (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hm : Sweep.fees v m R.F.c R.wt s ≤ R.cross s)
    (he : u.Early) (ht : u.Checks v m S) (hr : (P.coefficient:ℝ)+1 ≤ R.rate)
    (l : R.Live s) (hc : 2*P.b = l.site.win.hcut) :
    l.site.High (R.bad s) (R.F.cover s.P R.wt) R.rate (R.cross s) := by
  let tax := he.tax (v := v) (m := m) s.P R.wt
  have hG := u.valid.frame v m u.slots u.reach
  have hcross := he.crossing (m := m) (v := v) t.length
    ((t.size hg hp hz).trans ((Nat.le_add_left _ _).trans (u.room.trans u.valid.q)))
  have hsmall : ∀ d, 0 < d → 2*P.b*d ≤ weight (s.P.subwt R.wt) univ →
      ∀ a, row a d (2*P.b) ⊆ l.site.sites → 2^P.lower ≤ d := by
    intro d hd _ a ha
    have hh := t.tiny _ (s.P.shift_zero R.wt)
    rw [Nat.add_zero] at hh
    exact hh d hd a ((row_sub (by omega : P.b ≤ 2*P.b)).trans ha)
  have hh := u.valid.at_site l.site (R.bad s) (R.F.cover s.P R.wt)
    (fun _ => ∑ i,tax i) t.length hc hsmall
    (fun o _ k _ => hp.reached.blocked l o k)
    (fun i hi => u.valid.active_cost hG hi (t.band hg hp hz ht hi) t.length
      (he.tax_nn _ _) hcross l.site.J) (he.sum (m := m) (v := v) t.length)
  intro o ho k hk
  have hh' := hh o ho k hk
  rw [t.length] at hh'
  exact absorb hm hr (Nat.cast_nonneg _) (mul_nonneg (Rate.low _) (Nat.cast_nonneg _)) hh'

theorem cutoff (l : R.Live s)
    (hc : P.b = Nat.log 2 P.N / sliceBase R.B R.F.R) :
    2*P.b = l.site.win.hcut := by
  change 2*P.b = Dyadic.threshold l.g.B R.F.R (Nat.log 2 (s.P.length R.wt))
  rw [l.suitable.ratio,← t.length,hc]
  rfl

end AtNode
end
end Erdos1183.Tree.Compare.BandPlan
