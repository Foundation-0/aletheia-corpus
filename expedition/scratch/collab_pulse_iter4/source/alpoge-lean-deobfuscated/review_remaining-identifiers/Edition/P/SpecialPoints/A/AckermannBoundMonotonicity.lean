/- Reading edition
Provides monotonicity lemmas for bounds under iterated Ackermann functions, and bounds the
Killing form determinant of a small Lie lattice by a sixfold Ackermann iterate.
-/

import P.SpecialPoints.G.GaloisTraceDescentConstants
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.K.KillingDeterminantAndPrimitives

set_option autoImplicit false
namespace PureShimuraBounds2.Setup6
open PureShimura2
variable {D : Datum2} {R j k : ℕ} {z : ℂ}
theorem flipFirstBlock {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq A_comp_eq_add) e, h.2⟩
theorem ignoreExtra {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem relativeMass {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨standardProductBasis h.1, h.2⟩
theorem height_bound_mono6 {R' : ℕ} (h : flagWeightsSatisfy R z) (e : R ≤ R') : flagWeightsSatisfy R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem killing_det_le_ack (B : ScaleAtLeast65536 R) (h : SizeAtMost2 D R) : (killingMatrix2 D.L ℤ).det.natAbs ≤ A 6 R := (killing_det_natAbs_le h.2).trans
  (segmentProfile B (toPoint2 B (standardProductBasis h.1)) (scale2 B (segmentProfile B (standardProductBasis h.1) (segmentProfile B (standardProductBasis h.1) (segmentProfile B (standardProductBasis le_rfl) (standardProductBasis le_rfl)))) (standardProductBasis h.1)))
end PureShimuraBounds2.Setup6
