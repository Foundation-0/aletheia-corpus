import Erdos1183.CleanLidExact
import Erdos1183.CleanOldCost
import Erdos1183.CleanThrough

/-!
For an independently chosen epoch at each marked site, the fresh
bits are on disjoint supports. Multiplication by the reserved costs
gives an exact cancellation against their nominal factors.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S H : Finset ℕ} {A B D U V : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {y : Y} {b : Bank ι}
    {read : (ι → Bool) → Record}

theorem many_pass [Fintype ι] [DecidableEq ι] (b : Bank ι) (q : ℕ → Finset ι)
    (hs : Separate H q) :
    b.law.P {f | ∀ x ∈ H, f ∈ passes (q x)} = ∏ x ∈ H, ∏ v ∈ q x, (b v).1 := by
  rw [Law.P,← show (fun f => ∏ x ∈ H, ind (passes (q x)) f) = _ from
    funext (ind_all H (fun x => passes (q x)))]
  have he := factors b.trial (f := fun x => ind (passes (q x)))
    (fun x _ => readInd (reads_passes (q x))) hs
  exact he.trans (prod_congr rfl (fun _ _ => b.passes_price _))

variable (hv : p.Valid P S A B D U V) (hs : H ⊆ S)
    (sel : ℕ → ℕ) (ht : ∀ x ∈ H, B ≤ sel x ∧ sel x < V)
    (he : ∀ x ∈ H, epoch P.B (sel x) = sel x)
    (hu : Set.InjOn (fun x => (epoch P.B (sel x),P.phase.name (sel x) 0 x)) ↑H)
include hv hs ht he hu

theorem private_bits : Separate H (fun x => p.bits (sel x) x) := by
  intro x hx z hz hn
  apply disjoint_left.mpr
  intro v hxv hzv
  have hw := hv.masks.tag _ (ht _ hx).1 (ht _ hx).2 _ (hs hx) v hxv
  have hw' := hv.masks.tag _ (ht _ hz).1 (ht _ hz).2 _ (hs hz) v hzv
  rw [he _ hx] at hw
  rw [he _ hz] at hw'
  have hm := Field.mask.inj (hw.1.symm.trans hw'.1)
  apply hn
  apply hu hx hz
  refine Prod.ext (by dsimp only; rw [he _ hx,he _ hz,hm]) ?_
  exact (show P.phase.name (sel x) 0 (p.home v) = P.phase.name (sel x) 0 x from hw.2).symm.trans
    ((congrArg (fun u => P.phase.name u 0 (p.home v)) hm).trans hw'.2)

theorem many_bill [Fintype ι] [DecidableEq ι] (hd : p.Decoded P S A B D U V r y b read) :
    b.law.P {f | ∀ x ∈ H, (read f).super (sel x) x = true} *
        (∏ x ∈ H, p.cost x (sel x)) =
      (∏ x ∈ H, Zrate (sel x)) * ind {z | ∀ x ∈ H, z ∈ p.hit x (sel x)} y := by
  let E := {f | ∀ x ∈ H, (read f).super (sel x) x = true}
  have hh (f : ι → Bool) (x : ℕ) (hx : x ∈ H) :
      (read f).super (sel x) x = true ↔
        y ∈ p.hit x (sel x) ∧ f ∈ passes (p.bits (sel x) x) := by
    have hc := hd.cover f _ (ht x hx).1 (ht x hx).2 _ (hs hx)
    rw [he x hx] at hc
    rw [hc,Pins.admits,decide_eq_true_eq]
  by_cases hy : ∀ x ∈ H, y ∈ p.hit x (sel x)
  · rw [ind_of_mem (show y ∈ {z | ∀ x ∈ H, z ∈ p.hit x (sel x)} from hy),mul_one]
    have ha : E = {f | ∀ x ∈ H, f ∈ passes (p.bits (sel x) x)} := by
      ext f
      exact ⟨fun h x hx => ((hh f x hx).mp (h x hx)).2,
        fun h x hx => (hh f x hx).mpr ⟨hy x hx,h x hx⟩⟩
    change b.law.P E * _ = _
    rw [ha,many_pass b _ (private_bits hv hs sel ht he hu),← prod_mul_distrib]
    apply prod_congr rfl
    intro x hx
    exact (hd.price _ (ht x hx).1 (ht x hx).2 _ (hs hx)).trans (congrArg Zrate (he _ hx))
  have hz : E = ∅ := Set.eq_empty_of_forall_notMem fun f hf =>
    hy (fun x hx => ((hh f x hx).mp (hf x hx)).1)
  change b.law.P E * _ = _
  rw [hz,empty_mass,zero_mul,ind_of_notMem (show y ∉ {z | ∀ x ∈ H, z ∈ p.hit x (sel x)} from hy),
    mul_zero]

end
end Erdos1183.World.Lid
