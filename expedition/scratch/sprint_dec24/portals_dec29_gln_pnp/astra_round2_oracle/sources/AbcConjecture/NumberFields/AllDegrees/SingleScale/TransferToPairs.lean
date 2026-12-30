import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped NNReal BigOperators
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone

private theorem logSum_const_mul {g : Nat.Primes → ℝ} {X : ℝ} (h : LogSum g X) {k : ℝ}
    (hk : 0 ≤ k) : LogSum (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem logSum_mono {g : Nat.Primes → ℝ} {X X' : ℝ} (h : LogSum g X) (hX : X ≤ X') :
    LogSum g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem transferOf : TransferOf := by
  intro mk A n S y y' hy hy'
  obtain ⟨fy, ly, Dy⟩ := hy
  obtain ⟨fy', ly', Dy'⟩ := hy'
  have hc := S.laws.nonneg
  have hR : (1 : ℝ) ≤ S.Rm := by exact_mod_cast S.one_le
  have hη := S.η_pos
  obtain ⟨hcol, hdist, hip⟩ := S.laws.box.box y y' S.Rm S.one_le fy fy' ly ly'
  have D0 := A.D_nonneg fy
  have D0' := A.D_nonneg fy'
  have Dbox := A.D_nonneg (fy.box fy')
  have hlog : Real.log (2 * S.Rm) ≤ 2 * S.Rm :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmg : S.c₀ * S.Rm * Real.log (2 * S.Rm) ≤ S.mg := by
    calc S.c₀ * S.Rm * Real.log (2 * S.Rm) ≤ S.c₀ * S.Rm * (2 * S.Rm) := by gcongr
      _ = S.mg := by rw [Window.mg]; ring
  have hmg0 : 0 ≤ S.mg := by rw [Window.mg]; positivity
  have hX : LogSum (fun ℓ => A.B.col ℓ y y') (2 * S.Dm + S.mg) := logSum_mono hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h8 : 0 < 8 * (S.Rm : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.Rm : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).of_below hdist (logSum_const_mul hX (k := 8 * S.Rm) (by positivity)) h8
  have m₃ := (mk S).of_below hip (logSum_const_mul hX (k := 4 * S.Rm) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.Rm * (2 * S.Dm + S.mg)) / (8 * S.Rm * S.η) =
        2 * (2 * S.Dm + S.mg) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.Rm * (2 * S.Dm + S.mg)) / (4 * S.Rm * S.η) =
        2 * (2 * S.Dm + S.mg) / S.η := by
      field_simp
    rw [e₈, e₄, Window.lost, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have htr : S.tr ^ 2 = 8 * (S.Rm : ℝ) * S.η := Real.sq_sqrt h8.le
    have htr0 : 0 ≤ S.tr := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.reduceFiltration₂ P y) (y := A.reduceFiltration₂ P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [HCone.ip, Host.norm_reduceFiltration] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') ^ 2 + S.tr ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ htr0]

end AbcNumberFields.DegreeFree.Layer
