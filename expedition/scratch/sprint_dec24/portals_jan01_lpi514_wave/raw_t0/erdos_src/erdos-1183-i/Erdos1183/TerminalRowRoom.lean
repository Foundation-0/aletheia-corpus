import Erdos1183.TerminalRegime

/-! Shared wrappers at the actual location of the local clock. -/

namespace Erdos1183.World.RowRoom
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {B H τ D C n i M N : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {P : World} {S U : Finset ℕ} {v : RunRow}

section plain
variable (z : RowRoom A D C H τ n)
include z

theorem bits {s : ℕ} (hs : s ≤ lg n) : Bits s (rowBits n) :=
  z.codes.sub (Run.volume.holds (by omega))

theorem npos : 0 < n := by have := z.large;omega

theorem query : 0 < bill D (F.c+3) n := by
  rw [bill.expand]
  positivity

theorem kpos : 0 < A.k :=
  lt_of_lt_of_le (by unfold demand;positivity) z.cal.width

theorem lead_le : lead A n ≤ lg n := Nat.div_le_self _ _

theorem increment_le : increment A n ≤ lg n := Nat.div_le_self _ _

end plain

variable (z : RowRoom A D C P.H P.B n) (h : Trial A P S U N C n μ E X)
include z h

theorem field : Anchor.Field P S U n (idx n-C) (idx n+3) :=
  h.box.field h.high z.early

theorem top : idx n+3 < P.top :=
  (border_gt (by omega : 0 < idx n+3)).trans_le (z.field h).top

theorem digit : P.book.D (idx n-C) ≤ n := by
  have hp : 0 < 2^wAt n := by positivity
  have hs := z.start P.kit
  exact (Nat.le_mul_of_pos_left _ hp).trans ((Nat.le_mul_of_pos_left _ hp).trans
    (hs.trans ((Nat.pow_le_pow_right (by decide)
      (show A.lower n ≤ lg n from Nat.div_le_self _ _)).trans (lg_lo z.npos))))

theorem box : BoxBounds P.book P.top (idx n-C) (idx n-2) A.k (idx n+2) (rowBits n) (n^2) := by
  have he : idx n-C ≤ idx n-2 := by have := z.cal.reach; omega
  have hr : idx n-2 ≤ idx n+2 := by omega
  have hx := z.top h
  have ha := Nat.add_le_add_right (back_mono hr) 1
  have hf := Nat.add_le_add_right (back_mono he) 1
  exact ⟨he,h.t.query.trans hr,by omega,(z.width P.kit).le,
    Layout.book_size P.kit (hf.trans (ha.trans z.enough)) le_rfl,
    Layout.book_size P.kit (ha.trans z.enough) le_rfl,z.kpos,z.key,z.period⟩

theorem fair : FairRange P.kit U P.top (idx n-C) (Run.volume n) :=
  ⟨z.active,by have := z.top h;omega,h.box.inside h.high,z.room⟩


theorem offer (hv : v.gaps+1+increment A n ≤ Run.volume n) (hm : M ≤ n^2) :
    Offer (Anchor.fair P (idx n-C)) v M (epoch P.B (idx n-C)) (rowLimit n)
      (bill D (F.c+3) n) (wAt n) (rowTrial n) (rowPool n) (increment A n) := by
  have hs : Bits (offsets v).card (rowBits n) :=
    z.codes.sub ((offsets_card v).trans (by omega))
  refine ⟨z.query,z.size,hs.mono ?_,(Nat.mul_le_mul z.reserved hv).trans
    (Run.volume.square (by have := h.t.first;omega)),z.gain,fun _ hd => (z.box h).contacts hm hd⟩
  unfold rowBits rowPool Layout.poolCost
  omega

theorem tariff (hv : v.gaps ≤ lg n/4) :
    Tariff μ E X U (Anchor.fair P (idx n-C)) (fullRead P (idx n-C)) v (n-1)
      (epoch P.B (idx n-C)) (rowLimit n) (bill D (F.c+3) n) (2^wAt n)
      (rowTrial n) n.sqrt (rowPool n) (increment A n) := by
  have hl := z.lead_le
  have h₁ := z.slow
  have h₂ := z.trial
  have he : v.gaps+1+increment A n ≤ Run.volume n := by
    have hr := z.increment_le
    exact (show _ ≤ 1*lg n+1+lg n by omega).trans (Run.volume.length (by omega))
  have hm : n-1 ≤ n^2 := (Nat.sub_le ..).trans (Nat.le_self_pow (by decide) _)
  exact (z.offer h he hm).remote h.samples h.subset z.npos (z.reserved.trans z.ready) (by omega)

end
end Erdos1183.World.RowRoom
