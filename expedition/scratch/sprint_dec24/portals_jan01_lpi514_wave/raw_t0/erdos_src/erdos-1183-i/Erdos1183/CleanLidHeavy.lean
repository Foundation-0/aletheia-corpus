import Erdos1183.CleanLidIssues

/-!
All deficient rays in one band. The incidence charge includes
the witness itself and the length tag. A target cut is unnecessary.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Growth Growth.Time Growth.Design
open Erdos1183.Row
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {i n J : ℕ}
    {w : P.phase.Alphabet S J 0} {r q : Ray}

def heavy (P : World) (S : Finset ℕ) (i : ℕ) : Pool P S where
  height := i
  amount := Remote.witnessBudget i
  rows := (P.rays S i).filter (fun r => r.Deficient P)
  times r := r.witness P
  band _ h := (mem_rays.mp (mem_filter.mp h).1).1
  fits _ h := (mem_rays.mp (mem_filter.mp h).1).2
  within _ h := (mem_filter.mp h).2.picked_sites.sub

theorem heavy_mem (hi : r.i = i) (hr : r.Fits P S) (hd : r.Deficient P) :
    r ∈ (heavy P S i).rows :=
  mem_filter.mpr ⟨mem_rays.mpr ⟨hi,hr⟩,hd⟩

theorem deficit (h : r ∈ (heavy P S i).rows) : r.Deficient P :=
  (mem_filter.mp h).2

theorem witness_length (h : r ∈ (heavy P S i).rows) :
    (r.witness P).card ≤ 256*stretch i := by
  have he : r.i = i := (heavy P S i).band _ h
  have hh := (deficit h).picked_sites.size
  rw [Kit.defect,he] at hh
  omega

theorem lengths (hi : P.B < i) : Bits (pad i+1) (stretch i) := by
  have hh := (P.ready i hi).earlier
  have hp := Nat.zero_lt_of_lt hi
  have he := Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ (8:ℕ))
  have hv := (length_bits (i := i) (n := pad i) le_rfl).succ
  exact hh.sub ((hv.mono (show i+2+1 ≤ (i+1)^8 by nlinarith only [he,hp])).le.trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (ancient_pos _) (ancient_pos _))))

theorem short (w : P.phase.Alphabet S J 0) (hj : J ≤ horizon i) (hi : P.B < i) (hp : priced P i) :
    Few ((heavy P S i).hitBy w) (fun r => (r.n,raw P (P.phase.exacted J) i r))
      (2^(12*stretch i)) := by
  let d := heavy P S i
  have h := d.anchored w
  have hn : Few (d.hitBy w) Ray.n (2^stretch i) := by
    refine ⟨range (pad i+1),by rw [card_range]; exact lengths hi,?_⟩
    intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((show r.i = i from h.band _ hr) ▸ (h.fits _ hr).bound))
  have hu : max i J ≤ horizon i := max_le (horizon_ge i) hj
  have hk : i ≤ 2*max i J := by omega
  have hv := h.small (K := max i J) hp hk hu (fun _ hr => deficit (mem_filter.mp hr).1)
  have he : P.phase.exacted J ≤ exacted (max i J) := by
    have hj : P.B < max i J := lt_of_lt_of_le hi (le_max_left ..)
    exact exact_mono ((epoch_mono P.B (le_max_right i J)).trans (epoch_le hj))
  refine Few.mono ((hn.pair hv).of_fibers ?_) ?_
  · intro r _ q _ heq
    obtain ⟨hr,hq⟩ := Prod.mk.inj heq
    exact Prod.ext hr (funext fun j => Word.Layout.w_eq.mpr
      ((Word.Layout.w_eq.mp (congrFun hq j)).mono le_rfl le_rfl he))
  rw [← pow_add]
  change 2^(stretch i + 10*stretch i) ≤ 2^(12*stretch i)
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {X : Set (P.phase.Alphabet S J 0)}
    {Q : Finset (Slip (P.phase.Alphabet S J 0))} {T : Finset Q}

theorem early_through (hj : J ≤ horizon i) (hi : P.B < i) (hp : priced P i)
    (ht : ∀ u ∈ T, u.val ∈ (heavy P S i).issues J X ∧ w ∈ (u.val.test n).test.scope) :
    T.card ≤ 2^(12*stretch i) := by
  let d := heavy P S i
  refine d.through (short w hj hi hp) ?_ ht
  intro r hr q hq he
  obtain ⟨hn,hw⟩ := Prod.mk.inj he
  exact ⟨chosen (d.band _ hr) (d.band _ hq) hn hw,fun j _ => congrFun hw j⟩

end
end Erdos1183.World.Lid
