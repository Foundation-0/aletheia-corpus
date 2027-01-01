import Erdos1183.TerminalRowRoom

/-! The active and stopping query have the same numerical
requirements for row pricing. -/

namespace Erdos1183.World
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Neighbourhood
open scoped Classical
noncomputable section

variable {B H D C n i M j N : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {R : Recipe} {T : Recipe.Tuning} {v : RunRow}

structure LocalQuery (A : Tree.Compare.Clock.Setup F) (n : ℕ) (R : Recipe) : Prop where
  valid : R.Valid
  length : R.N = n
  clock : R.w = wAt n
  lower : R.lower = A.lower n
  gap : R.gap ≤ R.w
  rate : lead A n ≤ R.b
  small : R.cap+1+increment A n ≤ Run.volume n
  charge : A.C*(fibreCost A.k 1+1) ≤ R.base

theorem local_query (hw : T.B ≤ lg n) (hv : T.A ≤ Run.divisor A)
    (hc : A.C*(fibreCost A.k 1+1) ≤ T.base)
    (h : (T.atSize n (uAt n) (wAt n) (A.lower n)).Valid)
    (hg : T.C ≤ wAt n) :
    LocalQuery A n (T.atSize n (uAt n) (wAt n) (A.lower n)) := by
  refine ⟨h,rfl,rfl,rfl,hg,lead.small T.threshold hv _,?_,hc⟩
  exact (Nat.add_le_add_left (show increment A n ≤ lg n from Nat.div_le_self _ _) _).trans
    (Run.volume.length hw)

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {P : World} {S U : Finset ℕ}
variable (z : RowRoom A D C P.H P.B n) (h : Trial A P S U N C n μ E X)
include z h

theorem RowRoom.light_query : LocalQuery A n h.t.active.recipe :=
  local_query (T := A.light) z.light (by unfold Run.divisor;omega) z.cal.lightBase
    h.t.active.plan.valid h.t.active.plan.gap

theorem RowRoom.heavy_query : LocalQuery A n h.t.stop.recipe :=
  local_query (T := A.heavy) z.heavy (by unfold Run.divisor;omega) z.cal.heavyBase
    h.t.stop.plan.valid h.t.stop.plan.gap

omit z h

namespace LocalQuery
variable (a : LocalQuery A n R)
include a

theorem power : R.F = 2^wAt n := by unfold Recipe.F; rw [a.clock]

theorem vmax (hv : (R.plan i).Main v) :
    v.gaps+1+increment A n ≤ Run.volume n :=
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right hv.2.2 _) _) a.small

theorem room (hv : (R.plan i).Main v) : 2*lead A n ≤ v.gaps :=
  (Nat.mul_le_mul_left 2 a.rate).trans hv.2.1

theorem span (hi : i ∈ R.bands) (hv : (R.plan i).Allowed j) : j ≤ n^2 := by
  have hp : 0 < R.cap := (Nat.mul_pos a.valid.pos a.valid.pos).trans_le
    (a.valid.height.trans a.valid.comp)
  exact (Nat.le_mul_of_pos_left _ hp).trans
    ((Nat.mul_le_mul_left R.cap hv.2.2.le).trans
      ((a.valid.extent hi).trans_eq (by rw [a.length])))

theorem lower_step (hi : i ∈ R.bands) : A.lower n ≤ i :=
  a.lower ▸ (a.valid.mem_bands.mp hi).1

theorem band_bound (hi : i ∈ R.bands) : 2^i ≤ n^2 :=
  ((a.valid.high hi).trans (Nat.mul_le_mul_right _ a.valid.unit)).trans
    ((Nat.mul_le_mul_right R.N ((Nat.le_self_pow (by decide : 19 ≠ 0) R.F).trans
      (a.valid.strong hi))).trans_eq (show R.N*R.N=n^2 by rw [a.length,sq]))

theorem max_start (hi : i ∈ R.bands) (hm : M < R.limit i) : M ≤ n^2 :=
  hm.le.trans ((Nat.div_le_self _ _).trans (a.band_bound hi))

theorem start_step (hv : (R.plan i).Allowed j) (hm : M < R.limit i) : M < j := by
  have hh : M*(2*R.Q) < 2^i := (Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos (by decide : 0 < 2) a.valid.pos)).trans_le (Nat.div_mul_le_self _ _)
  have hg : 2^i ≤ R.Q*j := hv.2.1
  have hh' : R.Q*M < R.Q*j := by
    rw [show M*(2*R.Q)=2*(R.Q*M) by ring] at hh
    omega
  exact Nat.lt_of_mul_lt_mul_left hh'

end LocalQuery
end
end Erdos1183.World
