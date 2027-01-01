import Comparison.TwoTests
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Measure UniversalDet.TA UniversalDet.TA.Square
open UniversalDet.Search.Code

/-- F2 opening. The representative need not belong to the hull. -/
theorem row_answer {D I Y M F R a T U : Z}
    (c : Context D I Y M) (s : Realizes I M U a)
    (hf : F ∈ M) (f : Family D I F) (r : R ∈ M) (v : pair a T ∈ F) :
    major D I F R ∈ M ∧ major D I F R ∈ powers D I ∧
      (major D I F R ∈ U ↔ row I R a ∈ T) := by
  have h := major_in c hf f r
  have k := major_mem c.zf (c.old c.domain) f (c.old r)
  exact ⟨h,k,(s.2 _ h (mem_powers.mp k).2).symm.trans (row_iff f v)⟩

end
end V3Main
