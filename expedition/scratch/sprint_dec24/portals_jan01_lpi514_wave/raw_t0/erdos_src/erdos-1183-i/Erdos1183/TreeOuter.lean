import Erdos1183.TreeStamp
import Erdos1183.TreeCorePanel

/-! An alias above the local horizon pays through one copy. This use
precedes the shape test, so the crude incoming copy count suffices. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P R : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {H A Q Y G x y z n : ℕ} {U : Tile} {a c q : ℝ}
    {X W : Finset α} {f : Focus V Y H (A+1)}

def Outer (R : Node α) (wt : α → ℕ) (V : Channel M) :=
  ∃ x ∈ R.footprint wt, ∃ y ∈ R.footprint wt, Alias V (reading x y)

theorem Alias.small_window (h : Alias V (reading x y)) (hm : Margin V Y) (hn : n ≤ V.D) :
    Slow V Y n (reading x y) := by
  have hs : (n:ℤ)+V.D ≤ (V.D:ℤ)*Y :=
    (show (n:ℤ)+V.D ≤ (V.D:ℤ)*2 by omega).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm.scale) (Int.natCast_nonneg _))
  refine ⟨h,?_⟩
  rw [← mul_assoc]
  exact mul_le_mul hs h.upper (abs_nonneg _) (by positivity)

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem Alias.copy (h : Alias V (reading x y)) (f : Focus V Y H (A+1))
    (hn : R.length wt ≤ V.D) (hx : R.Copy wt X x) (hz : R.Copy wt X z) :
    ((motion V (reading x y)).test V.D 0 1 0).Fits (period V) (8*width V Y H) z := by
  have hs := h.small_window f.margin hn
  apply hs.slide (u := x) (c := 0) (by have := f.margin.scale;omega) h
  · have : 0 ≤ (((A+1:ℕ):ℤ)+1)*Threshold.cutoff V := by positivity
    rw [sub_self,abs_zero]
    exact lt_of_le_of_lt (by omega) f.unique
  · simp;have := f.positive;omega
  · simp;have := f.positive;omega
  · simp [reading]
  · obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hz⟩ := hz
    rw [abs_le];omega

theorem mark_one (B : Bridge P R wt U (Threshold.cutoff V) A)
    (hw : ∀ x, 0 < wt x) (hg : (R.shifts wt).card ≤ G) (hn : R.length wt ≤ V.D)
    (hi : X ∈ traces R.carry) (hj : W ∈ traces R.carry)
    (hx : R.Copy wt X x) (hy : R.Copy wt W y) (ha : Alias V (reading x y)) :
    R.Throughout wt (marked P wt Q G f) X := by
  let j := groupAt (P.subwt wt) (Threshold.cutoff V) U.b
  let C := course P wt Q G f
  have hl (J : Finset α) (hj : J ∈ traces R.carry) :
      P.label wt (Threshold.cutoff V) U.b J ∈ C.names j := by
    change _ ∈ P.binsAt wt (Threshold.cutoff V) A G j
    rw [(B.enabled hw hg).names.1]
    exact B.listed hj
  have hm : ((1:ℤ),(0:ℤ)) ∈ C.aux j :=
    extra_scaled one_ne_zero (by simp;have := f.positive;omega)
  intro z hz
  have ht := C.tight (hl _ hi) (hl _ hj) (fixed_for B hi hj hx hy ha) hm (ha.copy f hn hx hz)
  exact Tests.mem_core (U.ordered.trans B.whole) (hl _ hi) (B.inside hi hz) (ht _)


theorem Outer.backed (h : Outer R wt V)
    (B : Bridge P R wt U (Threshold.cutoff V) A)
    (hw : ∀ x, 0 < wt x) (hg : R.copies ≤ G) (hn : R.length wt ≤ V.D)
    (hc : c*R.copies ≤ a*q) :
    R.Backed c a q (R.Throughout wt (marked P wt Q G f)) := by
  obtain ⟨x,hx,y,hy,ha⟩ := h
  obtain ⟨I,hi,hx⟩ := Node.mem_footprint.mp hx
  obtain ⟨J,hj,hy⟩ := Node.mem_footprint.mp hy
  refine ⟨{I},singleton_subset_iff.mpr hi,?_,by simpa using hc⟩
  intro Z hz
  rw [mem_singleton.mp hz]
  exact mark_one B hw ((R.shift_card wt).trans hg) hn hi hj hx hy ha

theorem Outer.short (h : Outer R wt V) (hm : Margin V Y) (hn : R.length wt ≤ V.D) :
    R.length wt < Threshold.cutoff V := by
  obtain ⟨_,_,_,_,ha⟩ := h
  exact (ha.small_window hm hn).short hm

theorem Outer.root (h : Outer R wt V) (hp : Parent P R wt) (hc : P.carry = ∅) :
    Threshold.cutoff V ≤ P.length wt := by
  obtain ⟨x,hx,y,hy,ha⟩ := h
  obtain ⟨I,hi,hx⟩ := Node.mem_footprint.mp hx
  obtain ⟨J,hj,hy⟩ := Node.mem_footprint.mp hy
  obtain ⟨i,h1,h2⟩ := hp.copy hi hx
  obtain ⟨j,h3,h4⟩ := hp.copy hj hy
  rw [hc,inter_empty] at h2 h4
  apply ha.cutoff
  refine le_trans ?_ (le_mul_of_one_le_left (Int.natCast_nonneg _) V.control.mpos)
  change |(y:ℤ)-x| ≤ _
  rw [abs_le]
  omega

end Erdos1183.Tree.Remote


