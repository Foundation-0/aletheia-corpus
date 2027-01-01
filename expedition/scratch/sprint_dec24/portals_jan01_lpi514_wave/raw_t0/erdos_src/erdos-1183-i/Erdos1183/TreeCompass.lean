import Erdos1183.TreeSlow
import Erdos1183.TreeMove

/-! A signed alias determines a unique lifted strip on the common
crossing segment. Its drift is the actual signed speed, so moving
within a slow copy uses the drift test rather than a global speed cap. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant Row Slot Erdos1183.Tree.Angle
open scoped Classical BigOperators

variable {M : ℤ} {V : Channel M} {Y H n e A : ℕ} {p q : Erdos1183.Angle.Pair}

def motion (V : Channel M) (p : Erdos1183.Angle.Pair) : Motion := ⟨V.changeOf p,V.speed p⟩

def period (V : Channel M) : ℤ := V.D*(radix V.p:ℤ)
def width (V : Channel M) (Y H : ℕ) : ℤ := (H:ℤ)*Y*V.D*V.B

structure Focus (V : Channel M) (Y H A : ℕ) : Prop where
  margin : Margin V Y
  positive : 0 < H
  reach : 4*((A:ℤ)+1) ≤ M
  square : 2*M*(radix V.p:ℤ) ≤ (V.G:ℤ)^2
  thin : 12*(H:ℤ)*Y*V.B ≤ radix V.p

namespace Focus
variable (f : Focus V Y H A)
include f

theorem unique :
    2*(((A:ℤ)+1)*Threshold.cutoff V)+2*(V.D:ℤ) < V.size := by
  apply Threshold.inside (by have := f.reach;omega)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right f.reach (Int.natCast_nonneg _)

theorem movement : period V ≤ (V.G:ℤ)*Threshold.cutoff V := by
  have h := (Threshold.fits V).2
  have hp : 0 < 2*M := by have := V.control.mpos;omega
  apply le_of_mul_le_mul_left _ hp
  unfold Channel.size at h
  unfold period
  linarith only [mul_le_mul_of_nonneg_left f.square (Int.natCast_nonneg V.D),
    mul_le_mul_of_nonneg_right h (Int.natCast_nonneg V.G)]

theorem valid (hp : Alias V p) :
    (motion V p).Valid V.D (Threshold.cutoff V) (radix V.p) V.B :=
  ⟨V.pos,radix_pos V.control.prime,hp.upper,
    f.movement.trans (mul_le_mul_of_nonneg_right hp.lower.le (Int.natCast_nonneg _))⟩

omit f in
theorem nonneg : 0 ≤ width V Y H := by
  unfold width
  have := V.control.bpos
  positivity

theorem pad : 8*width V Y H + H*(2*V.B)*V.D ≤ 12*width V Y H := by
  have hh : 1 ≤ (Y:ℤ) := by have := f.margin.scale;omega
  have hb := V.control.bpos
  unfold width
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (H:ℤ)*V.B*V.D by positivity),show 0 ≤ (H:ℤ)*V.B*V.D by positivity]

theorem narrow : 12*width V Y H ≤ period V := by
  unfold width period
  linarith only [mul_le_mul_of_nonneg_left f.thin (Int.natCast_nonneg V.D)]

end Focus

namespace Alias
variable (h : Alias V p)
include h

theorem same (h' : Alias V q)
    (he : |p.offset-q.offset| + 2*(V.D:ℤ) < V.size) :
    motion V p = motion V q := by
  have hg := h.unique h' he
  have hv : V.speed p = V.speed q := by
    have ht := (p.drift_mod V.D (radix V.p) (phaseNum V.b)).trans
      ((congrArg (fun v : ℤ => (phaseNum V.b:ZMod (radix V.p))*v) hg).trans
      (q.drift_mod V.D (radix V.p) (phaseNum V.b)).symm)
    apply sub_eq_zero.mp
    apply cast_zero_small (P := radix V.p)
    · rw [Int.cast_sub,sub_eq_zero]; exact ht
    · exact (abs_sub _ _).trans_lt ((add_le_add h.upper h'.upper).trans_lt (by
        nlinarith only [V.control.fine,V.control.mpos,V.control.bpos]))
  rw [motion,motion,hg,hv]

theorem strip : ((motion V p).key V.D 0).Fits (period V) (3*V.D*V.B) p.u := by
  have hd : (0:ℤ) < V.D := by exact_mod_cast V.pos
  have ht : p.u/V.D + V.changeOf p = p.v/V.D := by rw [Channel.changeOf,Erdos1183.Angle.Pair.g];ring
  have hr : |delta (radix V.p) (phaseNum V.b*((p.u+0)/V.D+V.changeOf p)^2)
      (phaseNum V.b*((p.u+0)/V.D)^2)| ≤ V.B := by
    rw [add_zero,ht]
    exact delta_bound V.control.bpos (same_rough h.agree)
  exact drift_lift (p.drift_mod V.D (radix V.p) (phaseNum V.b)) h.upper hd hr

end Alias
end Erdos1183.Tree.Remote


