import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites
import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Heights.LiftSum.Rounding
import AbcConjecture.Foundations.Heights.MostPrimes.Counting

open scoped NNReal BigOperators
namespace AbcNumberFields.E.Rep.RepresentativeProofs.Transfer
open AbcNumberFields.E AbcNumberFields.E.Rep AbcFoundations AbcFoundations.Heights HCone

theorem transfer : Transfer := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨fy, ly, Dy⟩ := hy
  obtain ⟨fy', ly', Dy'⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.col P y y' with hB
  have hsum := AbcFoundations.Heights.LiftSum.D_box_add_col d S.hA S.one_le fy fy' ly ly' B
  have hD0 := d.D_nonneg (fy.box fy')
  have hη := S.η_pos
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.col P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := AbcFoundations.Heights.MostPrimes.half_le_log P.2
    nlinarith
  refine ⟨B, ?_, fun P hP hPB => ?_⟩
  · unfold Lev.lost
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.col P y y' ≤ S.η := not_lt.1 fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := mesh_iff_intLab.2 ly
    have my' := mesh_iff_intLab.2 ly'
    obtain ⟨h1, h2⟩ := d.red_box one_pos fy fy' my my' P
    have c0 := Arith.col_nonneg P y y'
    have hR0 : (0 : ℝ) ≤ S.Rm := Nat.cast_nonneg _
    have hRη : 0 ≤ 8 * (S.Rm : ℝ) * S.η := by positivity
    have htr : S.tr ^ 2 = 8 * (S.Rm : ℝ) * S.η := Real.sq_sqrt hRη
    have htr0 : 0 ≤ S.tr := Real.sqrt_nonneg _
    have key : 8 * (S.Rm : ℝ) * A.col P y y' ≤ 8 * (S.Rm : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [HCone.ip, Arith.norm_reduceFil] at h2'
    have d0 := dist_nonneg (x := A.reduceFiltration P y) (y := A.reduceFiltration P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y')
          = √(dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.Rm : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.tr := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') ^ 2 + S.tr ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 htr0]
    · nlinarith

theorem transfer_of : Transfer_of := fun _ _ => transfer

end AbcNumberFields.E.Rep.RepresentativeProofs.Transfer
