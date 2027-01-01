import Foundations.Model
import UniversalDet.ClubCriterion

/-! Detection for the defined hierarchy follows at the very tower
already provided by the comparison input. No hereditary representation
or cross-height comparison is necessary in this direction. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor
variable {M : Z} {δ : Ord}

theorem detects (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (s : OrdinaryTower M δ) (r : RepresentsAll s) : ClubGame.Detects s N := by
  intro S hs f
  have k := GHCode.height_of_fixed s m cnt (sc.2.1.limit m.1 sc.1.le) sc.2.1.1 r hs.1 f
  exact canonical_mem m.1 hs.1 ⟨fun z h => ordinal_iff.mpr (hs.2 z h),_,sc.2.1.1,
    CardinalCode.complete m.1 unb sc,k⟩

theorem detection_of_comparison
    (h : ∀ M, ModelsZFC M → (M : Set Z).Countable → UnboundedExtendibles M →
      ComparisonInput M N) : ClubGame.Detection N := by
  intro W m cnt large κ k
  obtain ⟨s,t⟩ := h W m cnt large _ k
  exact ⟨s,t,detects m cnt (unbounded_supercompacts m.1 large)
    (supercompact_of_extendible m.1 k) s t.reps⟩

theorem detection {L : Language} (lit : Successor.Literature N L) : ClubGame.Detection N :=
  detection_of_comparison (fun M m cnt large => (lit M m cnt large).2.1)

end
end UniversalDet.Foundations.Berkeley
