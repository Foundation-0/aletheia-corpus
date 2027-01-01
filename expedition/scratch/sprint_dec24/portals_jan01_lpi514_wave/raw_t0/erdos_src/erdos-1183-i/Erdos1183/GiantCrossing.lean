import Erdos1183.GiantLocal
import Erdos1183.GiantThreshold

/-! Use the very same integer threshold in local and crossing tests. -/
namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {M : ℤ}
variable {U : Frame ι M key} {d E W X N Z w z J L R Q : ℕ} {i : ι}

open Threshold

theorem local_of_cutoff (hz : 0 < Z) (hm : 128*(Z:ℤ) ≤ M)
    (hq : (Q:ℤ) ≤ M) (he : 2*(E:ℤ) ≤ 3*M^2*d)
    (hs : cutoff (U.data i) ≤ N) : Local U d Q E N Z i :=
  local_of_size hz hm hq he (above hs)

theorem beyond_of_cutoff (hs : N < cutoff (U.data i)) (hr : (R:ℤ) ≤ M*N) :
    Beyond U d R i := beyond (below hs) hr

theorem crossing {S : Finset ℕ} {W E : ℤ}
    (hJ : 1 ≤ J) (hz : 0 < Z) (hm : 128*(Z:ℤ)*J ≤ M)
    (hs : cutoff (U.data i) ≤ L) (he : 4*E ≤ M*cutoff (U.data i))
    (hl : ∀ x ∈ S, ∀ y ∈ S, x < y+L)
    (ht : ∀ x ∈ S, ∃ d z w, Signal U d i z w ∧
       |(w:ℤ)-z-W| ≤ E ∧ |(x:ℤ)-z| ≤ (J:ℤ)*(d+(U.data i).D)) :
    S.card*Z ≤ L := by
  have hm' : 2 ≤ M := by
    have hm1 : (1:ℤ) ≤ Z := by exact_mod_cast hz
    have hm2 : (1:ℤ) ≤ J := by exact_mod_cast hJ
    linarith only [hm,one_le_mul_of_one_le_of_one_le hm1 hm2]
  refine zone_size (W := W) hJ hz hm (above hs) (inside hm' he) hl ?_
  intro x hx
  obtain ⟨d,z,w,hh,ho,hd⟩ := ht x hx
  exact ⟨_,_,hh.seen,ho,hd⟩

end
end Erdos1183.Terminal.Giant
