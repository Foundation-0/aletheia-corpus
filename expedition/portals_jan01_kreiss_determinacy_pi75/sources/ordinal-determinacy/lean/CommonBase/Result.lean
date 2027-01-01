import CommonBase.Comparison
import SelectionBase.Cuts

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback

theorem first_cut (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    ∃ T ∈ D, Theta D T ∧ ∃ K ∈ T, Initial D K ∧ First D K ∧
      (∀ I ∈ T, First D I → I = K) ∧
      (Presentation D K → (∀ U V, IsMeasure D K U → IsMeasure D K V →
        ProductTest D K K U V) ∧ TA.Square.UAAt D K) ∧
      (Presentation D K → Sample.Fits D T K → Ranked D K T) ∧
      (Presentation D K → Sample.Fits D T K → CutRanks.Thin D K →
        (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
        TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D) := by
  have m := lr.1.1
  obtain ⟨_,t,_⟩ := theta_exists m
  have g : CutTree.Available D omegaZ :=
    SelectionBase.countable m (omega_small m (X := omegaZ) fun _ e => e)
  exact ⟨_,t.1,t,canonical w lr ad t g⟩

/-- A sufficient criterion stated at the unique first failure. All three
substantive conditions are exposed. No implication between them is assumed. -/
theorem relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (norm : ∀ T, Theta D T → ∀ K ∈ T, First D K → Presentation D K)
    (fit : ∀ T, Theta D T → ∀ K ∈ T, First D K → Sample.Fits D T K)
    (small : ∀ T, Theta D T → ∀ K ∈ T, First D K → ∀ i ∈ K, ¬ Emb D K (measures D i)) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  obtain ⟨T,_,t,K,k,_,h,_,_,_,a⟩ := first_cut w lr ad
  exact a (norm T t K k h) (fit T t K k h) (small T t K k h)

end
end VerificationMaster.CommonBase
