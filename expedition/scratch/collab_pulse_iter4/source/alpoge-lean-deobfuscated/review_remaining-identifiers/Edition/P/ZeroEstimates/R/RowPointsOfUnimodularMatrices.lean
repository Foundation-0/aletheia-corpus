/- Reading edition
Associates to a two by two matrix the projective point annihilated by its first row,
showing the assignment is injective on pairwise independent data and compatible with local
pairings.
-/

module

public import P.Auxiliary.G.GenericFiberFrobeniusScaling
public import P.Auxiliary.S.SupportingFiltrationsForProjective
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.LocalModels

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

open Classical in
def rowPoint (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem linearForm_rowPoint_eq_zero (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (point2 (rowPoint g)).1 + g 0 1 * (point2 (rowPoint g)).2 = 0 := by
  unfold rowPoint
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [point2, h]
  · rw [if_neg h]
    simp only [point2, OnePoint.elim_some]
    field_simp
    ring

private theorem point_to_model_ne_zero3 (s : OnePoint K) : point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [point2]
  | coe a => simp [point2]

theorem chart_row_eq_smul_row {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, chartMatrix (rowPoint g) 0 = a • g 0 := by
  unfold rowPoint
  by_cases h : g 0 0 = 0
  · have hGZeroOneNe : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [chartMatrix, h, hGZeroOneNe]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [chartMatrix, h] <;> field_simp

theorem rowPoint_injective {k : ℕ} (D : Data2 M k) : Function.Injective fun v => rowPoint (D.g v) := by
  intro v w hvw
  by_contra hNonzero
  apply D.pairwise_first_rows_independent hNonzero
  have h1 := linearForm_rowPoint_eq_zero (D.g v)
  have h2 := linearForm_rowPoint_eq_zero (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have hGVSpec := point_to_model_ne_zero3 (rowPoint (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (point2 (rowPoint (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (point2 (rowPoint (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (point2 (rowPoint (D.g v))).1 = 0
  · have hp2 : (point2 (rowPoint (D.g v))).2 ≠ 0 := fun h => hGVSpec (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem localPairing_chart_eq (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.localPairing (chartMatrix (rowPoint g)) z = c.localPairing g z := by
  obtain ⟨a, ha⟩ := chart_row_eq_smul_row hg
  have hg' : (chartMatrix (rowPoint g)).det ≠ 0 := by
    rw [det_chartMatrix]
    exact one_ne_zero
  have hLocalPairingEq : ∀ t, (c.step t).localPairing (chartMatrix (rowPoint g)) z = (c.step t).localPairing g z := fun t =>
    SaturatedFamily.localPairing_eq_of_first_row_smul hg (c.step t) hg' ha z
  simp only [SaturatedFiltration.localPairing, hLocalPairingEq]

theorem frobenius_zero_apply (Λ : FrobeniusData K) (s : OnePoint K) : Λ.onePointInverseIterate 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem eq_of_step_eq {c c' : SaturatedFiltration M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end ZeroEstimates
