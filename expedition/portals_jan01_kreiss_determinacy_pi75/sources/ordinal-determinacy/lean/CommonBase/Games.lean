import CommonBase.Reflected
import Literature.CutResult

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Cuts Literature.Pullback

/-- This concerns the alternating real-versus-bit game only. -/
theorem first_game (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    ∃ T, Theta D T ∧ ∃ K ∈ T, Initial D K ∧ First D K ∧
      (∃ P, CodesCuts D K P) ∧ ∀ P, CodesCuts D K P → ¬ Determined D K P := by
  obtain ⟨T,_,t,K,k,c,h,_⟩ := first_cut w lr ad
  exact ⟨T,t,K,k,c,h,undetermined lr.1.1 ad t k h.2⟩

/-- A sufficient condition at an arbitrary proposed reflecting index.
The game only needs determinacy for some coding at each smaller
uncountable support. The conclusion identifies that index uniquely. -/
theorem via_games (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K)
    (g : ∀ i ∈ K, i ∉ CountableIn D K → ∃ p, CodesCuts D i p ∧ Determined D i p)
    (s : Presentation D K) (f : Sample.Fits D T K) (a : CutRanks.Reflect D K) :
    First D K ∧ (∀ I ∈ T, First D I → I = K) ∧
      (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  have h : First D K :=
    ⟨games m ad (m.trans _ t.1 k) (t.2.1.mem k) g,failure w lr ad t k c f⟩
  exact ⟨h,fun _ i u => unique (t.2.1.mem i) (t.2.1.mem k) u h,reflected w lr ad t k h s f a⟩

end
end VerificationMaster.CommonBase
