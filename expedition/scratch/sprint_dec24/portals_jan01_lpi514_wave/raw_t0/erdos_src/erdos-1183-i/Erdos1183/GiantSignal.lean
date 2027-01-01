import Erdos1183.AngleWitness
import Erdos1183.TerminalGiantAngle

/-! A signal supplies precisely the angular hypotheses at the nominated
channel. No independence across channels or across positions is used. -/
namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {M : ℤ}
variable {U : Frame ι M key} {d E W X N Z w z J L R Q : ℕ} {i : ι}

def reading (z w : ℕ) : Angle.Pair := ⟨z,w⟩

theorem Signal.seen (h : Signal U d i z w) : (U.data i).Seen d (reading z w) := by
  obtain ⟨he,ho,hh,hp⟩ := h
  exact ⟨U.agree _ he i, ho i, hh.1, (by positivity : 0 ≤ 3*M^2*(d:ℤ)).trans_lt hp,
    Int.natCast_nonneg _⟩

theorem Close.bounds (h : Close W E z w) :
    |(reading z w).offset - W| ≤ (E:ℤ) := by
  obtain ⟨h1,h2⟩ := h
  change |(w:ℤ)-z-W| ≤ (E:ℤ)
  rw [abs_le]; constructor <;> omega

theorem outside (hs : 2*(R:ℤ) < (U.data i).size) : Beyond U d R i := by
  intro z w h
  have hm := (U.data i).control.mpos
  have hd : 2*((U.data i).D:ℤ) ≤ 3*M^2*((d:ℤ)+(U.data i).D) :=
    mul_le_mul (by nlinarith only [hm]) (by omega) (by positivity) (by positivity)
  have h1 := hd.trans_lt h.seen.extent
  have h2 : (U.data i).size < (w:ℤ)-z+(U.data i).D := h.seen.distant
  omega

theorem beyond (hs : 2*M*N < (U.data i).size) (hr : (R:ℤ) ≤ M*N) :
    Beyond U d R i := outside (by linarith only [hs,hr])

end
end Erdos1183.Terminal.Giant
