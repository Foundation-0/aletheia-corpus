module
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Effective.SharpAdjoin
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities

theorem etaleDetNeZero : EtaleDetNeZero := by
  intro ι R F _ _ _ _ _ T ρ x hx hdet
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i))).symm.trans hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have hv : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have hrow := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at hrow
    rw [← hrow]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun hv j
  simpa [v, j.2] using hj

end AbcNumberFields.Extra.Effective.SharpAdjoin
