import Erdos1183.CleanLidCarry

/-! Retain each full cap's original guard after its first epoch.
Only tests inside its own birth interval enter this invariant. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law Lid
variable {D : ℕ} {r : Ray} {c : Cut} {Q R : Record}

def Issued (P : World) (S : Finset ℕ) (n : ℕ) (R : Record) :=
  ∀ r : Ray, r.Full P S → r.i < P.day n →
    ∀ c ∈ cuts r.n, R.Holds P (r,c) (nextEpoch (epoch P.B r.i))

theorem Ray.Full.nominal (h : r.Full P S) :
    Scale (epoch P.B r.i) r.i r.n (budget r.i) :=
  h.toFits.prepared.scale _ (epoch_le h.active) _ h.sizes.1 h.sizes.2

namespace Issued

theorem initial (P : World) (S : Finset ℕ) (R : Record) : P.Issued S 0 R := by
  intro r hr hi
  exact False.elim (hr.active.not_ge (Nat.le_of_lt_succ hi))

theorem sign_step (h : P.Issued S n Q)
    (hi : P.beginSign n ≤ D) (z : P.Signs S D → Bool) :
    P.Issued S n (P.addSign S D Q z) := by
  intro r hr ht c hc
  have ha := old_band_sign (oldSigns_day P n) (epoch_first ..) hr.active ht
  exact (h r hr ht c hc).later_sign hr.nominal D (ha.trans hi) _

theorem join {K : Type} (a : P.Partition S (slab (P.day n)) K) {α : K → Type}
    (F : ∀ k, α k → Record) (z : ∀ k, α k)
    (h : ∀ k, P.Issued (a.part k) (n+1) (F k (z k))) :
    P.Issued S (n+1) (a.join F z) := by
  intro r hr ht c hc
  have hb := P.inside _ (P.day_pos n) _ (before_sign hr.active ht)
  have hx := a.ray hr.toFits hb
  exact (h (a.atSite r.x) r ⟨hx,hr.exactLen⟩ ht c hc).same hr.nominal
    (fun j => a.site (hx.covers j))

theorem issued_by (hi : P.B < i) (ht : i < P.day n) :
    nextEpoch (epoch P.B i) ≤ P.day n := by
  cases n with
  | zero => exact False.elim (hi.not_ge (Nat.le_of_lt_succ ht))
  | succ n => exact P.day_mono.monotone (Nat.succ_le_succ (index_iff.mpr ht))

theorem advance (h : P.Issued S n R)
    (he : Q.before (assign (P.day n)) (P.day n) = R.before (assign (P.day n)) (P.day n))
    (hq : ∀ z : P.Item S (bands P (P.day n)), Q.Holds P z.val (P.day (n+1))) :
    P.Issued S (n+1) Q := by
  intro r hr ht c hc
  rcases le_or_gt (P.day n) r.i with hi|hi
  · have hh : epoch P.B r.i = P.day n := epoch_of hi ht
    rw [hh]
    exact hq ⟨(r,c),mem_closed.mpr ⟨enter_band hr.active hi ht,hr,hc⟩⟩
  have hv := active_day hr.active ht
  apply (h r hr hi c hc).keep hr.nominal
  · intro j
    unfold Record.incoming
    rw [← Q.earlier_shift P (assign_mono hv) hv,he,R.earlier_shift P (assign_mono hv) hv]
  intro u hl hu l _ j
  have ht' := hu.trans_le (issued_by hr.active hi)
  have hp := (epoch_le ((epoch_gt ..).trans_le hl)).trans_lt ht'
  have he' := congrArg (fun q : Record => q.gates P u l (r.point j)) he
  simpa only [Record.gates,Record.before,ite_eq_left hp,ite_eq_left ht'] using he'
end Issued
end World
end
end Erdos1183
