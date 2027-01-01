import Erdos1183.CleanJointFinal
import Erdos1183.WorldPrepare

/-!
For a final state, take the comparison at the revelation of the
chosen sign. The fee is uniform through the complete pricing
horizon for its band.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

variable {C n m : ℕ} (z : P.State S C (n+1)) (hf : Solvent P.B)
    (hi : P.B < i) (ht : i < P.day (n+1))
include hf hi ht

theorem joint_state (hs : H ⊆ S) (hk : K ⊆ H)
    (hu : Set.InjOn (P.refined i) ↑K) (hw : Set.InjOn (P.phase.slow J) ↑H)
    (hj : J = epoch P.B i) (hm : m ≤ horizon i + 1) :
    z.law.P {a | ∀ x ∈ H, (z.read a).output P (P.day n) x = w x} ≤
      Real.exp (1/(4*2^m)*H.card) * (1/2:ℝ)^K.card *
        Real.exp (-(finalRate (budget J) J / 2) * (H.card-K.card:ℕ)) := by
  have ho : i < assign (P.day n) := before_sign hi ht
  obtain ⟨q⟩ := z.ledger (reveal P.B i) (Nat.lt_succ_of_le (reveal_iff.mpr ho))
  have hh : Span P i (assign (P.day n)) (P.beginSign (reveal P.B i))
      (P.day (reveal P.B i)) (P.beginSign (n+1)) :=
    ⟨hi,(starts hi).mpr le_rfl,(P.ahead _ hi).trans (epoch_le hi),ho,le_rfl⟩
  have hb : P.day (reveal P.B i) ≤ J := (P.ahead _ hi).trans_eq hj.symm
  have hl := (hf _ (sign_gt P.B i)).2.band (D := P.beginSign (n+1))
    (U := P.day (n+1)) (V := P.day (n+1)) (assigned_here P.B i) hm
  exact joint hh hs hk hu hw hj hb ht (q.raise ((le_div_iff₀ (by positivity)).mpr hl))

end
end Erdos1183.World.Scan
