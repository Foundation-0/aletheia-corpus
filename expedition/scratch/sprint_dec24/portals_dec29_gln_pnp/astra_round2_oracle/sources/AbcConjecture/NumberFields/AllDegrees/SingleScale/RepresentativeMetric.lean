import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations HCone

theorem repMetricOf : RepMetricOf := by
  intro hMostTorsionFarFromZeros hTr hPt A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := hMostTorsionFarFromZeros S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.exist (L.and (L.and hR hR') (hTr S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.reduceFiltration₂ P y) (S.pt w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.reduceFiltration₂ P y') (S.pt w b P E) ≤ e' := h2.2 E hE
  have he' : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hPt S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, hma, descentField2⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.res P).M.F, |nrm x - nrm z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hmass : AbcFoundations.mass ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
  have hnrm : |nrm y - gd S a 0| ≤ e := by
    rw [← A.norm_reduceFiltration P y, ← hna]
    exact (key _ _).trans d1
  have hmean : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.pt w u P E).mean = 0 →
      dist (A.reduceFiltration₂ P x) (S.pt w u P E) ≤ c → |x.mean| ≤ c := fun x c u hu hx => by
    have t := Fil.abs_mean_sub_le hmass (A.reduceFiltration₂ P x) (S.pt w u P E)
    rw [A.reduceFiltration_mean, hu, sub_zero] at t
    exact t.trans hx
  have hym := hmean y e a hma d1
  have hy'm := hmean y' e' b hmb d2
  have lip : dist (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') ≤ dist y y' := by
    simpa using (A.lipschitzWith_reduceFiltration P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, hnrm, hym⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') (S.pt w a P E) (S.pt w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have ipl := A.inner_le_inner_reduceFiltration P y y'
    rw [Fil.inner_centered_centered (show AbcFoundations.mass (A.M.Sub Unit) = 1 from A.mass), ← descentField2]
    have i1 := abs_coneInner_sub_le (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') (S.pt w b P E)
    have i2 := abs_coneInner_sub_le (S.pt w b P E) (A.reduceFiltration₂ P y) (S.pt w a P E)
    rw [coneInner_comm (S.pt w b P E) (A.reduceFiltration₂ P y), coneInner_comm (S.pt w b P E) (S.pt w a P E), hnb] at i2
    rw [A.norm_reduceFiltration] at i1
    have hg : 0 ≤ gd S b 0 := Real.sqrt_nonneg _
    have m1 : nrm y * dist (A.reduceFiltration₂ P y') (S.pt w b P E) ≤ e' * nrm y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (nrm_nonneg _)
    have m2 : gd S b 0 * dist (A.reduceFiltration₂ P y) (S.pt w a P E) ≤ e * gd S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have m3 : e' * nrm y ≤ e' * (gd S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hnrm).2]) he'
    have hprod : |y.mean * y'.mean| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hym hy'm (abs_nonneg _) ((abs_nonneg _).trans hym)
    have j1 := abs_le.1 i1
    have j2 := abs_le.1 i2
    have j3 := abs_le.1 hprod
    rw [abs_le]
    constructor <;> nlinarith [j1.1, j1.2, j2.1, j2.2, j3.1, j3.2]
  · have hc : A.reduceFiltration₂ P y.ctr = (A.reduceFiltration₂ P y).ctr := by
      rw [show y.ctr = y.addConst (-y.mean) from rfl, A.reduceFiltration_addConst, ← A.reduceFiltration_mean P y]
      rfl
    have hz : (S.pt w a P E).ctr = S.pt w a P E := by
      rw [show (S.pt w a P E).ctr = (S.pt w a P E).addConst (-(S.pt w a P E).mean) from rfl, hma,
        neg_zero]
      simp
    rw [← A.norm_reduceFiltration P y.ctr, hc, ← hna, ← hz]
    exact (key _ _).trans ((Fil.dist_centered_le₂ hmass _ _).trans d1)

end AbcNumberFields.DegreeFree.Layer
