import Erdos1183.GiantSignal
import Erdos1183.GiantCount

/-! Local or crossing dichotomy with explicit comparisons. -/
namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {M : ℤ}
variable {U : Frame ι M key} {d E W X N Z w z J L R Q : ℕ} {i : ι}

theorem local_of_size (hz : 0 < Z) (hm : 128*(Z:ℤ) ≤ M)
    (hq : (Q:ℤ) ≤ M) (he : 2*(E:ℤ) ≤ 3*M^2*d)
    (hs : (U.data i).size ≤ 2*M*N) : Local U d Q E N Z i := by
  intro X W L _ _ hw hl S hspan ht
  rcases S.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · simp [h]
  obtain ⟨w,hw',hc⟩ := ht z hz'
  have h1 := hw'.seen.fits he
  have h2 := hw'.seen.radius he hc.bounds
  have h3 : (U.data i).size ≤ 2*M*L := by
    rcases le_total X N with h|h
    · rw [min_eq_left h] at hl
      have h4 : (W:ℤ) ≤ M*L := (show (W:ℤ) ≤ (Q:ℤ)*X by exact_mod_cast hw).trans
        (mul_le_mul hq (by exact_mod_cast hl) (by positivity) (by omega))
      linarith only [h2,h4]
    rw [min_eq_right h] at hl
    exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by omega))
  refine zone_size (W := (W:ℤ)) (J := 1) le_rfl hz (by simpa using hm) h3 h1 hspan ?_
  intro x hx
  obtain ⟨y,hy,hc⟩ := ht x hx
  refine ⟨_,_,hy.seen,hc.bounds,?_⟩
  change |(x:ℤ)-x| ≤ _
  rw [sub_self,abs_zero]
  positivity

theorem dichotomy (U : Frame ι M key) (i : ι) (hz : 0 < Z)
    (hm : 128*(Z:ℤ) ≤ M) (hq : (Q:ℤ) ≤ M)
    (he : 2*(E:ℤ) ≤ 3*M^2*d) (hr : (R:ℤ) ≤ M*N) :
    Local U d Q E N Z i ∨ Beyond U d R i :=
  (le_or_gt (U.data i).size (2*M*N)).imp
    (local_of_size hz hm hq he) (fun h => beyond h hr)

end
end Erdos1183.Terminal.Giant
