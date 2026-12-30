import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.Effective.Exact.BusemannRayLemma
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone Hadamard

theorem untwistOf : UntwistOf := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu near close sees
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have r0 : 0 ≤ r := hr ▸ nrm_nonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.pl q).b (t • x) n = t * (A.pl q).b x n := fun t x n => by
    rw [← (A.pl q).b_smul t 0, Fil.addConst_zero]
  have lip : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.pl q).b x ((A.pl q).nu ((m : ℝ≥0) • y)) - (A.pl q).b x' ((A.pl q).nu ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.pl q).nu_ray_laws x x').2.2.2.2 _ Chain.o ((A.pl q).nu_ray_laws ((m : ℝ≥0) • y) x).2.1 (A.pl q).vol_o
    rw [(A.pl q).b_o, (A.pl q).b_o, sub_zero, sub_zero, (A.pl q).dist_nu_o, Fil.centering_smul, nrm_smul, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((Fil.dist_centered_le₂ hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.pl q).b (u i) ((A.pl q).nu ((m : ℝ≥0) • y)) := fun i => by
    have norm : nrm (g i • y).ctr = r := by
      rw [← hr, ← (A.pl q).dist_nu_o, ← (A.pl q).dist_nu_o, show (A.pl q).nu (g i • y) = g i • (A.pl q).nu y from
        (A.nu_smul q (g i) y y Chain.o).1, ← _root_.dist_smul (g i) ((A.pl q).nu y), (A.vol_smul q (g i) Chain.o).2]
    have own := ((A.pl q).busemann_nu_bounds (g i • y) ((m : ℝ≥0) • g i • y)).1
    have moved := (abs_le.1 (E.Exact.abs_b_sub_b_le (A.pl q) (g i • y) ((A.pl q).nu ((m : ℝ≥0) • y))
      ((A.pl q).nu ((m : ℝ≥0) • g i • y)))).1
    rw [Fil.centering_smul, coneInner_smul_right, coneInner_self, norm, NNReal.coe_natCast] at own
    rw [norm] at moved
    have low : m * (r ^ 2 - δ * r) ≤ (A.pl q).b (g i • y) ((A.pl q).nu ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (near i) r0]
    have := (abs_le.1 (lip _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have labels := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at labels
  have fibre := (abs_le.1 (lip _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.pl q).b h ((A.pl q).nu ((m : ℝ≥0) • y)) - ∑ i, (A.pl q).b (u i) ((A.pl q).nu ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left sees (∑ i, c i).coe_nonneg]
  simp only [Host.TwistedHeight, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end AbcNumberFields.DegreeFree.Layer.Bounded
