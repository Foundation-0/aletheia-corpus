import Erdos1183.TreeShortClaims
import Erdos1183.TreeGridAuto

/-! Local band estimates on a real vertex using the short fibre
bounds. Neither orientation needs a separate width witness. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Run Growth Growth.Design Remote Incoming Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H B c Q K V C D k i g j z : ℕ}
    {v : Kit H} {S : Finset ℕ} {u : BandPlan H R.B R.F.c P}

structure LocalChecks (u : BandPlan H B c P) (v : Kit H) (m : ℕ)
    (S : Finset ℕ) (K V : ℕ) : Prop where
  tests : ∀ i, ∀ hi : i ∈ P.bands,
    (P.plan i).FullTests (u.valid.scope hi) S (v.book.W m u.e)
  single : ∀ i, ∀ hi : i ∈ P.bands,
    ShortTests v.book S m u.a u.l u.k u.C (P.plan i) (u.valid.scope hi)
  grid : ∀ i ∈ P.bands, P.GridTests i K V (v.book.W m u.e) S

structure Ready (R : Board α β κ Ω ι) (u : BandPlan H R.B R.F.c P) (v : Kit H)
    (m : ℕ) (S : Finset ℕ) (s : Tree.Stage α) (K V C D k : ℕ) : Prop where
  node : View R u v m S s
  budget : P.GridBudget K V C D u.g k
  cube : CubeFree (Dyadic.colour R.word R.color s.P.base (s.P.length R.wt)) k
  check : u.LocalChecks v m S K V

namespace Ready
variable (t : Ready R u v m S s K V C D k)
include t

theorem full (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) : AtNode R u v m S s :=
  t.node.node hg hp hz t.budget t.cube t.check.grid

omit t in
theorem cap : u.K ≤ 2^P.g := by
  have hh : 0 < u.labels := Nat.pos_of_mul_pos_right u.positive
  exact (Nat.le_mul_of_pos_left _ hh).trans
    (u.names.trans (Dyadic.two_mono ((Nat.le_add_right _ _).trans u.order)))

theorem band (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hi : i ∈ P.bands) :
    BandInputs (P.plan i) (u.valid.scope hi) u.valid.cuts i (2*P.b)
      (s.P.subwt R.wt) (s.P.carrywt R.wt) (u.valid.ready v m u.top u.reach).frame
      (s.P.places R.wt) s.P.base u.cap := by
  have h := t.full hg hp hz
  have hh := h.size hg hp hz
  refine u.valid.short_inputs hi hg hp hz h.length (u.hidden.trans u.exact_le)
    u.enough u.level u.exact_le u.slots u.reach (h.cap_active hp) ?_
    h.actual (t.check.tests i hi) (t.check.single i hi) t.budget (t.check.grid i hi)
    t.cube hh h.padded cap
  exact (Nat.add_le_add_left (items_le R.pos hh) _).trans u.room

theorem evidence (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hx : u.Extra v m S) :
    Evidence u.valid s.P R.wt (u.valid.ready v m u.top u.reach).frame u.cap := by
  have h := t.full hg hp hz
  refine ⟨h.length,u.gap,u.valid.frame v m u.slots u.reach,R.pos,
    (h.size hg hp hz).trans ((Nat.le_add_left _ _).trans (u.room.trans u.valid.q)),
    fun d hd _ => h.lower hp d hd,fun _ hi => t.band hg hp hz hi,?_⟩
  intro i hi
  have hu := truncate hg hp hz (u.hidden.trans u.exact_le) (h.length ▸ u.enough)
  have ha := hp.reached.feasible.homogeneous.trans (filter_subset _ _)
  exact cross_transfer u.valid hi u.level u.exact_le u.gap u.reach
    (Recipe.place_bound v u.valid.node u.level u.enough) (Recipe.alias_bound hu ha) (hx i hi) h.actual

theorem close {N : ℕ} (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hx : u.Extra v m S)
    (hprice : ((8*P.coefficient:ℕ):ℝ) ≤ R.rate+1)
    (hs : ShortShare s.P R.wt P.Q P.h P.b g j z N)
    (hr : bits g j+2 ≤ P.w) : R.Closed s := by
  have hc : Clear (global v (min m u.top) u.e) s.P R.wt Q :=
    universal_clear v hg hp hz (min_le_left _ _) u.hidden
  apply hg.linear hprice
  exact (t.evidence hg hp hz hx).stop hs (u.valid.comp.trans u.valid.cap)
    (Dyadic.two_mono hr) u.reach ((P.power (by decide : 48 ≤ 200)).trans u.reach) hc

theorem active (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hm : Sweep.fees v m R.F.c R.wt s ≤ R.cross s)
    (he : u.Early) (hr : (P.coefficient:ℝ)+1 ≤ R.rate)
    (l : R.Live s) (hc : 2*P.b = l.site.win.hcut) :
    l.site.High (R.bad s) (R.F.cover s.P R.wt) R.rate (R.cross s) := by
  have h := t.full hg hp hz
  let tax := he.tax (v := v) (m := m) s.P R.wt
  have hG := u.valid.frame v m u.slots u.reach
  have hcross := he.crossing (m := m) (v := v) h.length
    ((h.size hg hp hz).trans ((Nat.le_add_left _ _).trans (u.room.trans u.valid.q)))
  have hsmall : ∀ d, 0 < d → 2*P.b*d ≤ weight (s.P.subwt R.wt) univ →
      ∀ a, row a d (2*P.b) ⊆ l.site.sites → 2^P.lower ≤ d := by
    intro d hd _ a ha
    have hh := h.tiny _ (s.P.shift_zero R.wt)
    rw [Nat.add_zero] at hh
    exact hh d hd a ((row_sub (by omega : P.b ≤ 2*P.b)).trans ha)
  have hh := u.valid.at_site l.site (R.bad s) (R.F.cover s.P R.wt)
    (fun _ => ∑ i,tax i) h.length hc hsmall
    (fun o _ k _ => hp.reached.blocked l o k)
    (fun i hi => u.valid.active_cost hG hi (t.band hg hp hz hi) h.length
      (he.tax_nn _ _) hcross l.site.J) (he.sum (m := m) (v := v) h.length)
  intro o ho k hk
  have hh' := hh o ho k hk
  rw [h.length] at hh'
  exact absorb hm hr (Nat.cast_nonneg _) (mul_nonneg (Rate.low _) (Nat.cast_nonneg _)) hh'

end Ready
end
end Erdos1183.Tree.Compare.BandPlan

