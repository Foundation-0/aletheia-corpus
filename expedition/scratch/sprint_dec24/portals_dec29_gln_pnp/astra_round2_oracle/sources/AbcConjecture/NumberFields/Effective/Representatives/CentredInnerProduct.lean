import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Places.Heights

namespace AbcNumberFields.E.Rep.RepresentativeProofs.RepresentativeInnerCentred
open AbcFoundations AbcNumberFields.E AbcNumberFields.E.Rep HCone

theorem repIpCtr_of : RepresentativeInnerCentredOf := by
  intro _ _ hDI hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hLy hLy' hF hcard
  have h2 := (hDI S Z a b y y' e e' p m m' m'' hy hy' hLy hLy' hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hm'0 : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hlost : 0 ≤ S.lost := by
    have hD : 0 ≤ S.Dm := (d.D_nonneg hLy.1).trans hLy.2.2
    unfold Lev.lost
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.η_pos.le
  have hym := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hy'm := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hprod : |y.mean * y'.mean| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hym hy'm (abs_nonneg _) ((abs_nonneg _).trans hym)
  rw [Fil.inner_centered_centered (show AbcFoundations.mass (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hprod
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end AbcNumberFields.E.Rep.RepresentativeProofs.RepresentativeInnerCentred
