import Erdos1183.TreeOffsetCount

/-! Either the measured charge is directly cheap, or the crossing
fee pays it. One additional factor is reserved for the sum over
all dyadic bands at the same node. -/

namespace Erdos1183.Tree.Sweep.Fits
open Finset Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {M M' : ℤ} {V : Erdos1183.Angle.Channel M} {U : Erdos1183.Angle.Channel M'}
    {J F c b : ℕ} {D : Meter U}
    {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {Q : Node α} {wt : α → ℕ}
    (h : Fits V J D)
include h

theorem count (hl : Threshold.cutoff U ≤ Q.length wt) (hu : Q.length wt ≤ Threshold.cutoff V)
    (hc : Q.Measured wt c b (Echo Q wt (Match V J (Threshold.cutoff V)))) :
    c*D.Z ≤ b*((Q.shifts wt).card*Q.length wt) := by
  let f := fun I => (Q.lit wt (Echo Q wt (Match V J (Threshold.cutoff V))) I).card
  have hx : c*Q.copies ≤ b*∑ I ∈ traces Q.carry,f I := by
    unfold Node.Measured at hc
    exact_mod_cast hc
  have hs : (∑ I ∈ traces Q.carry,f I)*D.Z ≤
      Q.copies*((Q.shifts wt).card*Q.length wt) := by
    rw [sum_mul,Node.copies,show (traces Q.carry).card*((Q.shifts wt).card*Q.length wt) =
        ∑ _ ∈ traces Q.carry,(Q.shifts wt).card*Q.length wt by simp only [sum_const,smul_eq_mul]]
    exact sum_le_sum fun I _ => h.lit_count hl hu I
  apply Nat.le_of_mul_le_mul_right _ Q.copies_pos
  rw [mul_right_comm c D.Z,mul_right_comm b _ Q.copies,mul_assoc b Q.copies]
  exact (Nat.mul_le_mul_right D.Z hx).trans (by
    rw [mul_assoc b]
    exact Nat.mul_le_mul_left b hs)

theorem local_bound (hl : Threshold.cutoff U ≤ Q.length wt) (hu : Q.length wt ≤ Threshold.cutoff V)
    (hc : Q.Measured wt c ((F^50:ℕ):ℝ) (Echo Q wt (Match V J (Threshold.cutoff V))))
    (hf : 0 < F) (hg : (Q.shifts wt).card ≤ F) (hz : F^55 ≤ D.Z) :
    c ≤ Q.length wt/F^4 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hf)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hf (n := 51))
  rw [show F^51*(c*F^4) = c*F^55 by ring]
  refine (Nat.mul_le_mul_left _ hz).trans ((h.count hl hu hc).trans ?_)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)).trans_eq (by ring)

theorem transfer {x y : ℕ} (hh : Match V J (Threshold.cutoff V) x y) :
    Match U D.J (Threshold.cutoff U) x y := by
  obtain ⟨d,_,z,w,hs,hx,hy⟩ := hh
  have ht := h.seen _ _ _ hs
  have hu := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h.cost) (Int.natCast_nonneg d)
  exact ⟨d,below_cut ht,z,w,ht,hx.trans hu,hy.trans hu⟩


theorem price_bound (hl : Q.length wt < Threshold.cutoff U)
    (hc : Q.Measured wt c ((F^50:ℕ):ℝ) (Echo Q wt (Match V J (Threshold.cutoff V))))
    (hs : Rate.scale (Q.length wt) ≤ F)
    (hg : (Q.shifts wt).card ≤ D.J) (ha : F^52 ≤ D.a) :
    (c:ℝ)*F ≤ D.price Q wt := by
  have hh : Q.Measured wt c ((F^50:ℕ):ℝ) (D.event Q wt) := by
    refine hc.enlarge (Nat.cast_nonneg _) ?_
    rintro I _ x _ ⟨Y,hY,y,hy,hm⟩
    exact ⟨Y,hY,y,hy,h.transfer hm⟩
  have hlim : ((F^50:ℕ):ℝ)*F ≤ (D.a:ℝ)*Rate.error (Q.length wt) := by
    rw [Rate.error,← mul_div_assoc,mul_one,le_div_iff₀ (Rate.scale_pos _)]
    exact_mod_cast (Nat.mul_le_mul_left (F^50*F) hs).trans
      ((show F^50*F*F = F^52 by ring).le.trans ha)
  rw [Meter.price,ite_eq_left ⟨hl,hg⟩,le_div_iff₀ (Nat.cast_pos.mpr Q.copies_pos)]
  rw [mul_right_comm (c:ℝ)]
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg F)).trans ?_
  rw [mul_right_comm ((F^50:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right hlim (sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem pay (hu : Q.length wt ≤ Threshold.cutoff V)
    (hc : Q.Measured wt c ((F^50:ℕ):ℝ) (Echo Q wt (Match V J (Threshold.cutoff V))))
    (hf : 0 < F) (hs : Rate.scale (Q.length wt) ≤ F)
    (hg : (Q.shifts wt).card ≤ F) (hj : F ≤ D.J) (ha : F^52 ≤ D.a) (hz : F^55 ≤ D.Z) :
    (c:ℝ) ≤ D.price Q wt/F + ((Q.length wt/F^4:ℕ):ℝ) := by
  rcases lt_or_ge (Q.length wt) (Threshold.cutoff U) with hl|hl
  · exact ((le_div_iff₀ (Nat.cast_pos.mpr hf)).mpr
      (h.price_bound hl hc hs (hg.trans hj) ha)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact (Nat.cast_le.mpr (h.local_bound hl hu hc hf hg hz)).trans
    (le_add_of_nonneg_left (div_nonneg (D.positive _ _) (Nat.cast_nonneg _)))

end
end Erdos1183.Tree.Sweep.Fits

