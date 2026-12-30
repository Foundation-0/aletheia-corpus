module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactOfCurves
public import AbcConjecture.Foundations.HarderNarasimhan.Defs
import AbcConjecture.Foundations.HarderNarasimhan.TotalDegree.IntegerLabels

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace CurveFiltration
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CurveFiltration Λ M}
theorem curveDegree_boxAdd_le (ξ η : CurveFiltration Λ M) : IntegratedDegree (ξ ⊞₂ η) ≤ ξ.IntegratedDegree + η.IntegratedDegree := by
  by_cases h : ξ.IntegratedDegree + η.IntegratedDegree = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := TotalDegree.Deg_box ∅ (fun _ => 0) hξ hη
  simp only [Deg, dg, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem HasFiniteCurveDegree.box (h : ξ.HasFiniteCurveDegree) (h' : η.HasFiniteCurveDegree) : HasFiniteCurveDegree (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (curveDegree_boxAdd_le ξ η)
theorem HasFiniteCurveDegree.smul (h : ξ.HasFiniteCurveDegree) (a : ℝ≥0) : HasFiniteCurveDegree (a • ξ) :=
  (integratedDegree_smul ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem Deg_box (h : ξ.HasFiniteCurveDegree) (h' : η.HasFiniteCurveDegree) : Deg N z ξ + Deg N z η ≤ Deg N z (ξ ⊞₂ η) :=
  (TotalDegree.Deg_box N z h h').2
theorem Deg_smul (a : ℝ≥0) (ξ : CurveFiltration Λ M) : Deg N z (a • ξ) = a * Deg N z ξ := by
  simp only [Deg, dg, con_smul, integratedDegree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem Deg_cst (y : M.F) : Deg N z (cst Λ y) = ∑ v ∈ N, ip (z v) y := by
  simp only [Deg, dg, con_cst, curveDegree_const, ENNReal.toReal_zero, sub_zero]
theorem Deg_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (h : ξ.HasFiniteCurveDegree) :
    (ξ.degen d).HasFiniteCurveDegree ∧ Deg N z ξ ≤ Deg N (fun v => d.fil (z v)) (ξ.degen d) := TotalDegree.Deg_degen N z d h
structure IsHarderNarasimhan₂ (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : CurveFiltration Λ M) : Prop where
  fin : h.HasFiniteCurveDegree
  le : ∀ ξ : CurveFiltration Λ M, ξ.HasFiniteCurveDegree → Deg N z ξ ≤ ip ξ h
  eq : Deg N z h = nrm h ^ 2
variable {N z} {h h' : CurveFiltration Λ M}
theorem IsHarderNarasimhan₂.strong (H : IsHarderNarasimhan₂ N z h) (hξ : ξ.HasFiniteCurveDegree) : 2 * Deg N z ξ - nrm ξ ^ 2 ≤ nrm h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_eq ξ h]
theorem IsHarderNarasimhan₂.eq_of_le (H : IsHarderNarasimhan₂ N z h) (hξ : ξ.HasFiniteCurveDegree) (h₁ : nrm h ^ 2 ≤ 2 * Deg N z ξ - nrm ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.strong hξ]) (sq_nonneg _)))
theorem IsHarderNarasimhan₂.le_ind (H : IsHarderNarasimhan₂ N z h) {x : Cv Λ M} (hx : x.dg ≠ ∞) :
    ∑ v ∈ N, Cv.con v (z v) x - x.dg.toReal ≤ ip (Fil.ind x) h :=
  (TotalDegree.Deg_ind N z hx).ge.trans (H.le _ (TotalDegree.simple_ind hx).finDg)
private theorem Deg_quad (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : CurveFiltration Λ M) :
    (Deg N z ξ - Deg N z' ξ) - (Deg N z η - Deg N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => con_quad ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [Deg]
  linarith
theorem IsHarderNarasimhan₂.dist_le {z' : OnePoint K → M.F} (H : IsHarderNarasimhan₂ N z h) (H' : IsHarderNarasimhan₂ N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [Deg_quad N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, dist_sq_eq h h', coneInner_comm h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem IsHarderNarasimhan₂.env {z' : OnePoint K → M.F} (H : IsHarderNarasimhan₂ N z h) (H' : IsHarderNarasimhan₂ N z' h') :
    0 ≤ nrm h' ^ 2 - nrm h ^ 2 - 2 * (Deg N z' h - Deg N z h) ∧
      nrm h' ^ 2 - nrm h ^ 2 - 2 * (Deg N z' h - Deg N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.strong H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [Deg_quad N z z' h h', H.eq, H'.eq, H.le h' H'.fin, dist_sq_eq h h', coneInner_comm h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end CurveFiltration
theorem Data.isHarderNarasimhan_toStrongCurve {k : ℕ} (D : Data M k) (Λ : Lev K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.lin v (pt (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : CurveFiltration.IsHarderNarasimhan₂ N z (D.hn.toStrongCurve Λ 0) := by
  have enum : TotalDegree.Enum N nd := ⟨TotalDegree.injective_of_lin D hg, hN⟩
  have fin : (D.hn.toStrongCurve Λ 0).HasFiniteCurveDegree := (D.hn.degree_toStrongCurve_le 0).1
  exact ⟨fin, fun _ => TotalDegree.totalDegree_le_inner D Λ hg enum hz,
    ((TotalDegree.totalDegree_le_inner D Λ hg enum hz fin).trans_eq (coneInner_self _)).antisymm (TotalDegree.nrm_sq_le_Deg D Λ hg enum hz)⟩
end HarderNarasimhan
end AbcFoundations
