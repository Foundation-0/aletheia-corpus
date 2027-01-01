import Erdos1183.TreeDeal

/-! A slow match between two actual sites marks all copies in a
nearby source, including the ones carrying no matching rank. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot Erdos1183.Tree.Angle
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P R : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M} {U : Tile}
    {H A Q Y G n p b x y z : ℕ} {a : ℝ} {f : Focus V Y H (A+1)}
    {Z : Finset (Finset ↥R.carry)}

theorem Slow.spread (h : Slow V Y n (reading x y)) (f : Focus V Y H A)
    (hz : |(z:ℤ)-x| ≤ H*(n:ℤ)) :
    ((motion V (reading x y)).test V.D 0 1 0).Fits (period V) (8*width V Y H) z := by
  rw [show (motion V (reading x y)).test V.D 0 1 0 =
      (motion V (reading x y)).key V.D 0 by simp [Motion.test,Key.shifted,Key.scale]]
  apply h.toAlias.strip.move hz
  change 3*V.D*V.B + |2*V.speed (reading x y)| * (H*(n:ℤ)) ≤ _
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
  have hB := V.control.bpos
  have hu : (n:ℤ)*|V.speed (reading x y)| ≤ V.D*((Y:ℤ)*V.B) :=
    (mul_le_mul_of_nonneg_right (by omega : (n:ℤ) ≤ n + (V.D:ℤ)) (abs_nonneg _)).trans h.step
  have hp : 1 ≤ (H:ℤ)*Y :=
    (by have := f.positive;have := f.margin.scale;exact_mod_cast
      (show 1 ≤ H*Y from Nat.mul_pos (by omega) (by omega)))
  unfold width
  linarith only [mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg H),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ (V.D:ℤ)*V.B by positivity),
    show 0 ≤ (V.D:ℤ)*V.B by positivity]

theorem spread_mark (B : Bridge P R wt U (Threshold.cutoff V) A)
    (hw : ∀ t, 0 < wt t) (hg : (R.shifts wt).card ≤ G)
    (hx : x ∈ R.footprint wt) (hy : y ∈ R.footprint wt)
    (hs : Slow V Y (R.length wt) (reading x y))
    (hz : z ∈ R.footprint wt) (hd : |(z:ℤ)-x| ≤ H*(R.length wt:ℤ)) :
    z ∈ marked P wt Q G f := by
  obtain ⟨X,hX,hx⟩ := Node.mem_footprint.mp hx
  obtain ⟨W,hW,hy⟩ := Node.mem_footprint.mp hy
  obtain ⟨I,hI,hz⟩ := Node.mem_footprint.mp hz
  let j := groupAt (P.subwt wt) (Threshold.cutoff V) U.b
  let C := course P wt Q G f
  have hl (J : Finset α) (hj : J ∈ traces R.carry) :
      P.label wt (Threshold.cutoff V) U.b J ∈ C.names j := by
    change _ ∈ P.binsAt wt (Threshold.cutoff V) A G j
    rw [(B.enabled hw hg).names.1]
    exact B.listed hj
  have hm : ((1:ℤ),(0:ℤ)) ∈ C.aux j :=
    extra_scaled one_ne_zero (by simp;have := f.positive;omega)
  have ht := C.tight (hl _ hX) (hl _ hW)
      (fixed_for B hX hW hx hy hs.toAlias) hm (hs.spread f hd)
  exact Tests.mem_core (U.ordered.trans B.whole) (hl _ hI) (B.inside hI hz) (ht _)


theorem spread_tender (hw : ∀ t, 0 < wt t) (hg : (R.shifts wt).card ≤ G)
    (hx : x ∈ R.footprint wt) (hy : y ∈ R.footprint wt)
    (hs : Slow V Y (R.length wt) (reading x y))
    (hz : Z ⊆ ideals ↥R.carry)
    (hd : ∀ I ∈ Z, ∀ z, R.Copy wt (extend I) z → |(z:ℤ)-x| ≤ H*(R.length wt:ℤ))
    (hm : R.copies ≤ p*Z.card) (hr : R.score ≤ b*R.length wt) (ha : (b*p:ℕ) ≤ a) :
    Tender R wt Q G a f := by
  refine ⟨⟨x,hx,y,hy,hs.toAlias⟩,hs.short f.margin,?_⟩
  intro P U B
  have hz' : Z.image extend ⊆ traces R.carry := by
    intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact extend_ideal (mem_ideals.mp (hz hi))
  refine ⟨_,hz',?_,?_⟩
  · intro J hj z ht
    have h₁ := Node.mem_footprint.mpr ⟨J,hz' hj,ht⟩
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact spread_mark B hw hg hx hy hs h₁ (hd _ hi z ht)
  · have hin : Function.Injective (@extend α _ R.carry) := by
      intro I J he
      simpa using congrArg (restrict R.carry) he
    rw [card_image_of_injective _ hin]
    have hh : R.score * R.copies ≤ b*p*Z.card*R.length wt :=
      (Nat.mul_le_mul hr hm).trans_eq (by ring)
    exact (show (R.score:ℝ)*R.copies ≤ ((b*p:ℕ):ℝ)*Z.card*R.length wt by exact_mod_cast hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))

end Erdos1183.Tree.Remote

