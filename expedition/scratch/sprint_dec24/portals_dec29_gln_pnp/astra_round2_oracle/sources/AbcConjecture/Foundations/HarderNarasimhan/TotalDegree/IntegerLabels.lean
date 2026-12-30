module

public import AbcConjecture.Foundations.HarderNarasimhan.TotalDegree.Curves

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace TotalDegree
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (D : Data M k) (Λ : Lev K)
variable {nd : Fin k → OnePoint K}

theorem exists_row_eq {v : Fin k} {s : OnePoint K} (h : D.lin v (pt s) = 0) : ∃ c : K, D.g v 0 = c • nodeMat s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data.lin, pt, nodeMat] using h
    · simp [nodeMat]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [nodeMat]
    · simpa [Data.lin, pt, nodeMat, eq_neg_iff_add_eq_zero, add_comm] using h

theorem injective_of_lin (hg : ∀ v, D.lin v (pt (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := exists_row_eq D (hg v)
  obtain ⟨c', hc'⟩ := exists_row_eq D (hg w)
  refine D.apart ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem nodeMat_up (s : OnePoint K) (a : Fin 2) : nodeMat (Λ.up 1 s) 0 a = Λ.φ (nodeMat s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [nodeMat, Lev.up]

def levData (inj : Function.Injective nd) (f : ℕ) : Data M k :=
  nodeData ((root_injective Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.lin v (pt (nd v)) = 0)

include hg in
theorem levData_fib (f : ℕ) (s : OnePoint K) :
    (levData D Λ inj f).hn.fib (pt (Λ.root f s)) = Λ.Q f • D.hn.fib (pt s) := by
  induction f with
  | zero =>
    have := hnCurve_fiber_congr (levData D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [levData, nodeData] using exists_row_eq D (hg v))
      (fun v => by simp [levData, nodeData, Q_zero]) (fun w hw => absurd ⟨w, rfl⟩ hw) (pt s) 1 one_ne_zero
    simpa [Q_zero] using this.symm
  | succ f ih =>
    rw [frob_lev Λ (levData D Λ inj f) (levData D Λ inj (f + 1))
      (fun v a => (congrArg (nodeMat · 0 a) (Λ.root_succ f (nd v)).symm).trans (nodeMat_up Λ _ a))
      (fun v => (congrArg (· • D.z v) (Q_succ Λ f)).trans (mul_smul _ _ _)) _ (pt_ne_zero _),
      ← Λ.pt_up, Λ.root_succ, ih, Q_succ, mul_smul]

include hg in
theorem levData_toStrongCurve (f : ℕ) : (levData D Λ inj f).hn.toStrongCurve Λ f = Λ.Q f • D.hn.toStrongCurve Λ 0 :=
  CurveFiltration.ext_fib _ _ fun s => by
    rw [Curve.toStrongCurve_fib, levData_fib D Λ inj hg, CurveFiltration.fib_smul, Curve.toStrongCurve_fib, Λ.root_zero]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : Enum N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem finiteCurveDegree_eq_div (f : ℕ) (c : Curve M) : finiteCurveDegree Λ N z f c = (levData D Λ hN.inj f).Deg c / Λ.Q f := by
  rw [finiteCurveDegree, hN.sum_eq, Data.Deg, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [Curve.con_toStrongCurve, ← hz, ← c.con_eq_conInt ((levData D Λ hN.inj f).det v) ((levData D Λ hN.inj f).int v)]
  rfl

include hg

theorem finiteCurveDegree_le_inner (f : ℕ) (c : Curve M) : finiteCurveDegree Λ N z f c ≤ ip (c.toStrongCurve Λ f) (D.hn.toStrongCurve Λ 0) := by
  rw [finiteCurveDegree_eq_div D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.Q_pos f)), ← coneInner_smul_right,
    ← levData_toStrongCurve D Λ hN.inj hg, Curve.inner_toStrongCurve]
  exact Data.deg_le _ c

theorem totalDegree_le_inner {ξ : CurveFiltration Λ M} (h : ξ.HasFiniteCurveDegree) : CurveFiltration.Deg N z ξ ≤ ip ξ (D.hn.toStrongCurve Λ 0) := by
  obtain ⟨f, c, low, lim, hlow, le⟩ := exists_curves N z h
  exact le_of_tendsto_of_tendsto' hlow ((continuous_coneInner.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (finiteCurveDegree_le_inner D Λ hg hN hz _ _)

theorem nrm_sq_le_Deg : nrm (D.hn.toStrongCurve Λ 0) ^ 2 ≤ CurveFiltration.Deg N z (D.hn.toStrongCurve Λ 0) := by
  have e : D.hn.toStrongCurve Λ 0 = (levData D Λ hN.inj 0).hn.toStrongCurve Λ 0 := by
    rw [levData_toStrongCurve D Λ hN.inj hg, Q_zero, one_smul]
  rw [e, ← coneInner_self, Curve.inner_toStrongCurve, ← Data.degree_harderNarasimhan]
  simpa [finiteCurveDegree_eq_div D Λ hN hz, Q_zero] using finiteCurveDegree_le_totalDegree (Λ := Λ) N z 0 (levData D Λ hN.inj 0).hn

end TotalDegree
end HarderNarasimhan
end AbcFoundations
