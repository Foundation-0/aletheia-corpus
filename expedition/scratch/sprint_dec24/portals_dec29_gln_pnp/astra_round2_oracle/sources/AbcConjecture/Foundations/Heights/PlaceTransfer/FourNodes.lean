module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Places
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {M : FiniteLengthSystem.{0} ℚ} {a c : ℕ}

private theorem nrm_le_of_intLab (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : HarderNarasimhan.IsIntegerLabel z ρ) : HCone.nrm z ≤ ρ := by
  obtain ⟨-, low, high⟩ := mesh_iff_intLab.2 h
  have sq := Fil.nrm_sq_le_of_range low high
  rw [show AbcFoundations.mass (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (nrm_nonneg z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def four (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) (ρ v)) :
    HarderNarasimhan.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  apart v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem four_rows (z : Fin 4 → M.F) (ρ h) : (fun v => (four ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem four_off (z : Fin 4 → M.F) (ρ h) : (four ha hac z ρ h).Off (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [HarderNarasimhan.Data.lin, four, this.ne']

theorem nrm_four_le (hM : M.mass = 1) {z₀ z₁ zi y : M.F} (ρ) (h : ∀ v, HarderNarasimhan.IsIntegerLabel (![z₀, z₁, zi, y] v) (ρ v)) :
    HCone.nrm ((four ha hac _ ρ h).fib (1, -1)) ≤
      HCone.nrm (hI hM (N3 ℚ) ![z₀, z₁, zi] (0, 1)) + HCone.nrm y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have int₃ : ∀ v : Fin 3, HarderNarasimhan.IsIntegerLabel (![z₀, z₁, zi] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have int₀ : ∀ v, HarderNarasimhan.IsIntegerLabel (![z₀, z₁, zi, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, HarderNarasimhan.IsIntegerLabel.zero.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := exists_data (N3_injective (K := ℚ)) int₃
  have drop : (four ha hac _ ρ int₀).hn.fib (1, -1) = D.hn.fib (1, -1) := by
    have e := HarderNarasimhan.hnCurve_fiber_congr D (four ha hac _ ρ int₀) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [four, N3, HarderNarasimhan.nodeMat]
    · rw [hz]
      fin_cases v <;> simp [four]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : HCone.nrm (D.hn.fib (1, -1)) = HCone.nrm (hI hM (N3 ℚ) ![z₀, z₁, zi] (0, 1)) := by
    have e : hI hM (N3 ℚ) D.z (1, -1) = D.hn.fib (1, -1) := hI_eq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact hI_nrm hM N3_injective (fun v => ⟨_, int₃ v⟩) p0 (by simp)
  have lip := HarderNarasimhan.dist_harderNarasimhan_fiber_le (four ha hac _ ρ h) (four ha hac _ ρ int₀) rfl (1, -1) p0
  rw [drop, HarderNarasimhan.Data.hnCurve_fiber_of_off _ (four_off ha hac _ ρ h)] at lip
  have sum : ∑ v, dist (![z₀, z₁, zi, y] v) (![z₀, z₁, zi, 0] v) = HCone.nrm y := by
    simp [Fin.sum_univ_four, HCone.nrm]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left lip _)

theorem intLab_four (z : Fin 4 → M.F) (ρ h) :
    HarderNarasimhan.IsIntegerLabel ((four ha hac z ρ h).fib (1, -1)) (∑ v, ρ v) :=
  HarderNarasimhan.Data.hnCurve_fiber_of_off _ (four_off ha hac z ρ h) ▸ (four ha hac z ρ h).intLab_fib (by simp)

theorem upper_bound_at_index {A : Arith} {d : Degree A} {C : ℝ} (hub : d.AbcPointLaw C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ zi y : A.M.F} {ρ₀ ρ₁ : ℕ} (hρ₀ : 1 ≤ ρ₀) (hρ₁ : 1 ≤ ρ₁)
    (fin : ∀ v, A.Fin' (![z₀, z₁, zi, y] v)) (int : ∀ v, HarderNarasimhan.IsIntegerLabel (![z₀, z₁, zi, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : Arith.Twist A) : ∃ h' : A.M.F, A.Fin' h' ∧ HarderNarasimhan.IsIntegerLabel h' (3 * ρ₀ + ρ₁) ∧
      HCone.nrm h'.ctr ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.Dnu ν y + A.gain a y z₀ + A.gain b y z₁ + A.gain c y zi + d.bInf y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (HCone.nrm y.ctr * (HCone.nrm (hI A.mass (N3 ℚ) ![z₀, z₁, zi] (0, 1)) + HCone.nrm y) +
          9 * ρ₁ ^ 2) + (d.Dnu ν z₀ + d.Dnu ν z₁ + d.Dnu ν zi) - d.Dnu ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, cop⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ intLab_four ha hac _ _ int
  have ctr := Fil.norm_centered_le (L := A.M.Sub Unit) A.mass ((four ha hac _ _ int).fib (1, -1))
  refine ⟨_, Arith.fin_fib _ fin _, lab, ctr.trans (nrm_le_of_intLab A.mass lab), fun hν => ?_⟩
  have ub := hub a b c (four ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc cop hρ₀ hρ₁ fin rfl (four_rows ha hac _ _ int) hν
  rw [show (four ha hac _ _ int).RR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (ctr.trans (nrm_four_le ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (nrm_nonneg y.ctr))
  refine ub.trans ?_
  change _ * HCone.nrm y.ctr * _ + _ + (d.Dnu ν z₀ + d.Dnu ν z₁ + d.Dnu ν zi) - _ + _ ≤ _
  linarith

end AbcFoundations.Heights
