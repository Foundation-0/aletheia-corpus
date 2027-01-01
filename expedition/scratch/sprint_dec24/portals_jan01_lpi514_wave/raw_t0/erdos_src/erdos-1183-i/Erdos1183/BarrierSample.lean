import Erdos1183.BarrierScore
import Erdos1183.BarrierTail
import Erdos1183.BarrierFreeze

/-! Conditional success estimate after resampling exactly the
private prefix coins, valid with no restriction on later epochs. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
namespace Zone
variable [DecidableEq ι] [Fintype ι]
  (h : Zone P S H A B D U i g)
  (hd : p.Decoded P S A B D U U r a b read)
  (hv : p.Valid P S A B D U U)
  (hx : x ∈ H)

def loss (P : World) (p : Pins ι Y) (i g U : ℕ) (w : Bool) (r : Record) (x : ℕ) :=
  cutOff (firstCoin p i x) (later p i U x) w (r.shift P g i x) (Scan.pending P i x r)

include h hd hv hx

theorem price (w : Bool) (f : ι → Bool) :
    score P i g w (read f) x / 2 ≤ b.law.P (loss P p i g U w (read f) x) := by
  have he := h.start_value hx hd
  exact cut_value (h.first_only hv hx) (he.ge.trans (fee_bounds h.large).2)
    he (h.later_value hx hd) w _ _

theorem forced (hh : f' ∈ loss P p i g U w (read f) x) :
    (read (renew (κ := fun _ : ι => Bool) (pool p H i U) f f')).shift P g U x ≠ w := by
  let e := renew (κ := fun _ : ι => Bool) (pool p H i U) f f'
  have he : still p i e f := stable f f' h hv
  have hz (u : ℕ) (hu : i ≤ u) (ht : u < U) :
      (read e).trial u (group i) x = f' (p.trial u (group i) x) := by
    rw [hd.trial _ _ (h.early.trans hu) ht _ (group_mono h.large.1 hu) _ (h.site hx)]
    apply renew_inside
    apply mem_biUnion.mpr
    refine ⟨x,hx,?_⟩
    rcases hu.eq_or_lt with rfl|hu
    · exact mem_union_left _ (mem_singleton_self _)
    exact mem_union_right _ (later_iff.mpr ⟨u,hu,ht,rfl⟩)
  have ha (u) (hu : i < u) (ht : u < U) : (read e).trial u (group i) x ≠ true := by
    rw [hz _ hu.le ht]
    exact fun hw => hh.2 ⟨_,later_iff.mpr ⟨u,hu,ht,rfl⟩,hw⟩
  change (read e).shift P g U x ≠ w
  rw [erase_suffix h.high h.young ha,h.fixed_old hd hv hx he,h.fixed_pending hd hv hx he,
    hz _ le_rfl h.young]
  exact mismatch hh

omit hx in
theorem sample (w : Bool) (c : ℝ) :
    b.law.P {f | fails P H i g U w c (read f)} ≤ Real.exp (-(c/2)) := by
  rw [Law.P,Bank.law,resample _ (pool p H i U)]
  apply le_trans _ ((product b.trial).E_const (Real.exp (-(c/2)))).le
  apply Law.E_mono
  intro f
  apply escape (b := b) (E := sectionAt {f | fails P H i g U w c (read f)} (pool p H i U) f)
    (F := loss P p i g U w (read f)) (D := score P i g w (read f)) (h.separate hv)
    (fun x _ => cut_reads _ _ _ _ _) (fun x hx => h.price hd hv hx w f)
  · intro y hy
    refine hy.1.trans_eq (sum_congr rfl ?_)
    intro x hx
    have hs := stable f y h hv
    rw [score,score,h.fixed_old hd hv hx hs,h.fixed_pending hd hv hx hs]
  intro y hy x hx hh
  exact h.forced hd hv hx hh (hy.2 _ hx)
end Zone
end Barrier
end World
end
end Erdos1183
