import Erdos1183.TreeShortPlan

/-! Short-fibre inputs at a heavy stop. The same three-offset
word grid test supplies both the incoming antichain and the rare
horizontal rank cap, including steps above the entire node scale. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Neighbourhood Terminal.Run Growth Growth.Design Remote Incoming Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H Q K V C D k i g j z : ℕ}
    {v : Kit H} {S : Finset ℕ} {u : BandPlan H R.B R.F.c P}
    {r : u.StopPlan v m R.F.stop}

structure HeavyChecks (r : u.StopPlan v m R.F.stop) (S : Finset ℕ) (K V j : ℕ) : Prop where
  extra : u.Extra v m S
  grid : ∀ i ≥ P.lower, P.GridTests i K V (v.book.W m u.e) S
  fit : ∀ x ∈ S, x < v.book.D (m-1)
  claims : ShortClaims v S (P.N-1) R.B m u.e r.a r.l r.k P.F j u.loss r.C

namespace Ready
variable (t : Ready R u v m S s K V C D k)
include t

theorem attained (hp : R.Pending e₀ L s) (hl : ¬ R.F.Light s.P R.wt) :
    Nat.log 2 P.N/R.F.stop ≤ logCopies s.P := by
  rw [t.node.length]
  exact (stop_count hp.reached hl).1

theorem batch (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hl : ¬ R.F.Light s.P R.wt)
    (hz : fees (global v m R.F.c) R.wt P.Q s ≤ R.cross s)
    (h : HeavyChecks r S K V (logCopies s.P))
    (htest : GridTests (s.P.shifts R.wt) r.M r.T r.L) :
    Incoming.Batch (s.P.carrywt R.wt) P.Q P.h P.b (u.g+2) P.p
      (retained (logCopies s.P) u.g P.p) (logCopies s.P) := by
  have ht := R.F.positive.2.2.2.2.2.2
  have hc : u.loss ≤ Nat.log 2 P.N/R.F.stop := by have := r.many;omega
  have hh := t.node.shifts hg hp hz
  have hb := (r.shape hh htest).batch ht (r.scale ht) (t.attained hp hl)
    (s.P.carrywt_pos R.pos) Node.carry_mem u.valid.pos u.valid.height (p := P.p)
  rw [← r.peaks] at hb
  refine hb (t.node.incoming hg hp hz t.budget h.grid) ?_ ?_ (u.expense_small ht hc)
  · rw [← Node.copy_count]
    exact Nat.pow_log_le_self 2 s.P.copies_pos.ne'
  · rw [← Node.copy_count]
    exact Nat.lt_pow_succ_log_self (by decide) _

theorem rank_fee (hp : R.Pending e₀ L s) (hl : ¬ R.F.Light s.P R.wt)
    (h : HeavyChecks r S K V (logCopies s.P))
    (a : RunRow) (ha : Named s.P R.wt P.Q P.h P.b (logCopies s.P-u.loss) (logCopies s.P) a) :
    LightCap R.wt s.P.active P.F := by
  have hh : 2^P.lower ≤ P.N := (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) u.valid.positive)).trans u.tiny
  have hd := ha.step
  rw [← t.node.length] at hd
  have hx : P.lower ≤ Nat.log 2 a.step :=
    Nat.le_log_of_pow_le (by decide) (hh.trans hd.le)
  have hy : 0 < a.step := u.valid.node.trans hd
  have hk : (P.plan (Nat.log 2 a.step)).Allowed a.step :=
    ⟨hy,(band_log hy).1.trans (Nat.le_mul_of_pos_left _ u.valid.pos),(band_log hy).2⟩
  refine u.valid.remote_cap t.budget u.reach ((h.grid _ hx).thin _ hk) t.node.actual
    R.pos hp.reached.feasible t.cube (ha.allStarts (Subset.refl _)) t.node.padded cap ?_ ha.step ?_
  · have := (r.enough R.F.positive.2.2.2.2.2.2).trans (t.attained hp hl)
    have := ha.1
    have := u.valid.flat
    omega
  rw [← t.node.length]
  exact (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
    (Recipe.place_bound v u.valid.node u.level u.enough)


theorem stop (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hl : ¬ R.F.Light s.P R.wt)
    (hz : fees (global v m R.F.c) R.wt P.Q s ≤ R.cross s)
    (h : HeavyChecks r S K V (logCopies s.P))
    (htest : GridTests (s.P.shifts R.wt) r.M r.T r.L)
    (hprice : (quoteCost r.C (fibreCost r.k 1):ℝ) ≤ R.rate+1)
    (h₂ : ((8*P.coefficient:ℕ):ℝ) ≤ R.rate+1) : R.Closed s := by
  have hh := t.node.shifts hg hp hz
  have hb := t.batch hg hp hl hz h htest
  have hc := u.cost hh
  have hr := (r.enough R.F.positive.2.2.2.2.2.2).trans (t.attained hp hl)
  rcases hb.split (s.P.length R.wt) with hs|hs
  · exact t.close hg hp hz h.extra h₂ ⟨hb,hs⟩ u.price_bits
  have hw : Horizon v m u.e r.a r.l (s.P.length R.wt) := t.node.length ▸ r.window
  have hf : Floor (s.P.length R.wt) r.C (fibreCost r.k 1) u.g u.loss u.e :=
    t.node.length ▸ r.floor
  have hm : 10*(u.loss+limit R.B (s.P.length R.wt)+2) ≤ logCopies s.P := by
    rw [← t.node.length]
    exact r.many.trans (t.attained hp hl)
  have hk := time_margin hp.reached hl hm
  have hk' : logCopies s.P ≤ lg (s.P.length R.wt) := by omega
  have ha : P.h ≤ lg (s.P.length R.wt) := by have := hc.range;omega
  have hq : P.Q ≤ lg (s.P.length R.wt) :=
    (Nat.le_mul_of_pos_right _ hb.qpos).trans (hb.compat.trans ha)
  have hx : Clear (screened v m u.e R.B (s.P.length R.wt) losses) s.P R.wt P.Q :=
    universal_clear v hg hp hz le_rfl u.hidden
  have hy : s.P.copies ≤ 2^(logCopies s.P+1) := by rw [Node.copy_count];exact hb.upper.le
  have hz' : LocalBill (screened v m u.e R.B (s.P.length R.wt) losses) s.P R.wt P.Q P.h
      (logCopies s.P) u.loss r.C (fibreCost r.k 1) :=
    hf.local_bill v R.pos hh hk' hb.qpos hq ha (by intro;unfold losses;omega)
  rw [← Node.copy_count] at hs
  have ht := h.claims
  rw [t.node.length,Node.length,Nat.add_sub_cancel] at ht
  exact hg.linear hprice (hb.remote_bound hc hr (retained_room ..) hs
    (ht.measure h.fit hw hf hk hm R.pos t.node.actual (t.rank_fee hp hl h))
    (hx.cleared hz' R.pos hb.peaks hy (resolved v hg hp hz le_rfl u.hidden)))

end Ready
end
end Erdos1183.Tree.Compare.BandPlan
