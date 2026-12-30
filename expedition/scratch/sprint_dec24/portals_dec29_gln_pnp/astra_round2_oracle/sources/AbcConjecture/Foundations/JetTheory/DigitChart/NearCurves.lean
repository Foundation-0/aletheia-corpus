module

public import AbcConjecture.Foundations.JetTheory.GradedAlongPoint
public import AbcConjecture.Foundations.Preliminaries.RationalNodes.Basic
import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {p : ℕ} [Fact p.Prime]

theorem curve_near_of_labels {M : FiniteLengthSystem.{0} (Kb p)} {Ξ Ξ' : M.F} (hΞ : Fil.Opp Ξ Ξ') (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, Fil.Keeps Ξ Ξ' (y v)) (h : ∀ v ∈ C, Near Ξ (x v) (y v)) (s) :
    nrm (hR p C x s) ≤ nrm (hR p C y s) ∧
      (nrm (hR p C y s) ≤ nrm (hR p C x s) → 3 ≤ C.card → s ∉ C → Near Ξ (hR p C x s) (hR p C y s)) := by
  obtain ⟨N, d, V', gr, bot⟩ := exists_grAlong_bot' Ξ
  have same : hR p C (fun v => d.fil (x v)) s = d.fil (hR p C y s) := by
    rw [bot C y s (inner_strongFiber_eq_sum hΞ hy s).le]
    exact strongFiber_congr (fun v hv => dist_eq_zero.1 ((dRay_eq gr _ _).symm.trans (h v hv))) s
  have nrm_gr : nrm (hR p C (fun v => d.fil (x v)) s) = nrm (hR p C y s) := by
    rw [same]
    exact (Fil.inner_le_mapVal (d.gr Unit) (d.lengthGr Unit) (d.gr_top Unit) (hR p C y s) 0).2
  let x' : OnePoint (Kb p) → M.F := fun v => x (Function.invFun (rat p) v)
  refine ⟨(hInf_degen p (C.map (rat p)) x' (rat p s) d (rat p s)).trans nrm_gr.le, fun le h3 hs => ?_⟩
  rw [Near, dRay_eq gr, ← same, dist_eq_zero]
  exact degen_hInf p (C.map (rat p)) x' d (s := rat p s) (by simpa using h3) (by simpa using hs) (nrm_gr.trans_le le)

end AbcFoundations.JetTheory
