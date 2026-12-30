module

public import AbcConjecture.Foundations.HarderNarasimhan.Contact
import AbcConjecture.Foundations.HarderNarasimhan.ContactBounds.ConstantCurves
import AbcConjecture.Foundations.HarderNarasimhan.ContactBounds.LeadingCoefficients
import AbcConjecture.Foundations.HarderNarasimhan.ContactBounds.FiniteOrder

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Contact
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 𝔟' : Subbundle₂ M) (c c' : Curve M)
include hg
variable [Infinite K]
omit hg in
theorem Curve.tendsto_genericProduct :
    Tendsto (fun s : OnePoint K => ip (c.fib (pt s)) (c'.fib (pt s))) cofinite (𝓝 (c.genericProduct c')) :=
  c.eq_rkProd c' ▸ c.tendsto_rkProd c'
omit hg in
theorem Curve.genericProduct_le_inner_fiber {p : K × K} (hp : p ≠ 0) : c.genericProduct c' ≤ ip (c.fib p) (c'.fib p) := by
  rw [c.eq_rkProd, ← one_mul (c.rkProd c')]
  exact (reading_fiber hp).rkProd_le (fun _ => rfl) fun _ => rfl
omit hg in
theorem Curve.genericProduct_self {p : K × K} (hp : p ≠ 0) : c.genericProduct c = nrm (c.fib p) ^ 2 := by
  rw [c.eq_rkProd, ← one_mul (c.rkProd c)]
  exact (reading_fiber hp).rkProd_self fun _ => rfl
theorem Curve.mul_genericProduct_le_inner_jet (q : ℕ) : q * c.genericProduct c' ≤ ip (c.jet g hg q) (c'.jet g hg q) :=
  c.eq_rkProd c' ▸ (reading_subbundle_jet hg q).rkProd_le (fun _ => rfl) fun _ => rfl
theorem Curve.nrm_jet (q : ℕ) : nrm (c.jet g hg q) ^ 2 = q * c.genericProduct c :=
  c.eq_rkProd c ▸ ((reading_subbundle_jet hg q).rkProd_self fun _ => rfl).symm
private theorem Curve.nrm_jet_eq (q : ℕ) : nrm (c.jet g hg q) = √q * √(c.genericProduct c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.nrm_jet hg, Real.sqrt_sq (nrm_nonneg _)]
private theorem Curve.dist_jet_le (q : ℕ) : dist (c.jet g hg q) (c'.jet g hg q) ≤ √q * c.genericDist c' := by
  rw [Curve.genericDist, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq, c.nrm_jet hg, c'.nrm_jet hg]
  linarith [Curve.mul_genericProduct_le_inner_jet hg c c' q]
omit hg in
theorem Curve.exists_tendsto_const (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => ip z (c.fib (pt s))) cofinite (𝓝 r) := c.exists_tendsto_inner_fiber z
theorem Curve.con_box (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => ip z' (c.fib (pt s))) cofinite (𝓝 r)) :
    c.con g z + r ≤ c.con g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (ContactBounds.le_of_slopes (ContactBounds.tendsto_slope r) (c.tendsto_incr hg z _) fun q => ?_)
  have := coneInner_box_superadditive (c.jet g hg q) (jetLabel z q) (directSumFiltration fun _ => z')
  rw [Curve.incr, jetLabel_box, coneInner_comm, coneInner_comm (jetLabel z q)]
  linarith [c.generic_le_jet hg hr q]
set_option linter.unusedSectionVars false in
theorem Curve.con_le_fib (z : M.F) : c.con g z ≤ ip z (c.fib (zeroPt g)) := by
  have hp : zeroPt g ≠ 0 := fun h => hg (by
    rw [zeroPt, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (Subbundle₂.const S).con g z = ip (Fil.ind ((Subbundle₂.const S).fib (zeroPt g))) z := fun S => by
    rw [Subbundle₂.con_const hg, Subbundle₂.const_fib]
  have bot : ip (Fil.ind ((Subbundle₂.const ⊥).fib (zeroPt g))) z = 0 := by rw [Subbundle₂.const_fib, Fil.ind_bot, coneInner_zero_left]
  rw [c.con_eq_lin (by rw [Subbundle₂.con_const hg, Fil.inner_ind_top₂]), coneInner_comm,
    (reading_fiber hp).inner_eq_layerCake (c := c) (fun _ => rfl)]
  exact c.lin_mono ((const _).trans bot) bot (const _) fun a => (c.step a).con_le_fib hg z
theorem Curve.con_quad (z z' : M.F) :
    (c.con g z - c.con g z') - (c'.con g z - c'.con g z') ≤ dist z z' * c.genericDist c' := by
  refine ContactBounds.le_of_slopes (u := fun q => c.incr hg z' z q - c'.incr hg z' z q) ?_ (ContactBounds.tendsto_slope _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_incr hg z' z).sub (c'.tendsto_incr hg z' z)
  have := (ip_quadrilateral_le₂ (jetLabel z q) (jetLabel z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (Curve.dist_jet_le hg c c' q) dist_nonneg)
  rw [dist_jetLabel_eq, ContactBounds.sqrt_mul_sqrt] at this
  rw [Curve.incr, Curve.incr]
  linarith
theorem Curve.con_lip (z z' : M.F) : c.con g z - c.con g z' ≤ dist z z' * √(c.genericProduct c) := by
  refine ContactBounds.le_of_slopes (c.tendsto_incr hg z' z) (ContactBounds.tendsto_slope _) fun q => ?_
  rw [Curve.incr, coneInner_comm, coneInner_comm (jetLabel z' q), ← ContactBounds.sqrt_mul_sqrt, ← dist_jetLabel_eq, ← c.nrm_jet_eq hg, mul_comm]
  exact product_sub_product_le _ _ _
set_option linter.unusedSectionVars false in
theorem Curve.con_concave : GConcave (c.con g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_con hg z).const_mul _).add ((c.tendsto_con hg z').const_mul _))
    (c.tendsto_con hg _) fun q => ?_
  have := gconcave_inner (c.jet g hg q) (jetLabel z q) (jetLabel z' q) t ht
  simp only [← mul_div_assoc, ← add_div, jetLabel_geo z z' q ht, coneInner_comm _ (c.jet g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem Curve.con_ray (z z' : M.F) :
    c.genericProduct c' - √(dist z z' ^ 2 + c.genericProduct c - 2 * (c.con g z' - c.con g z)) * √(c'.genericProduct c') ≤
      c'.con g z' - c'.con g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_incr hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_incr hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have ray := ContactBounds.le_inner_sub_inner (jetLabel z q) (jetLabel z' q) (c.jet g hg q) (c'.jet g hg q)
  have root : dist (jetLabel z q) (jetLabel z' q) ^ 2 + nrm (c.jet g hg q) ^ 2 - 2 * c.incr hg z z' q =
      q * (dist z z' ^ 2 + c.genericProduct c - 2 * (c.incr hg z z' q / q)) := by
    rw [dist_jetLabel, c.nrm_jet hg]
    field_simp
  rw [← Curve.incr, ← Curve.incr, root, Real.sqrt_mul pos.le, c'.nrm_jet_eq hg, ContactBounds.sqrt_mul_sqrt] at ray
  rw [le_div_iff₀' pos]
  linarith [Curve.mul_genericProduct_le_inner_jet hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem Subbundle₂.con_sub_le (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) (z : M.F) :
    𝔟.con g z - 𝔟'.con g z ≤ nrm z * √(𝔟.rk + 𝔟'.rk - 2 * (𝔟.inf 𝔟').rk) := by
  refine ContactBounds.le_of_slopes (u := fun q => 𝔟.conSeq g z q - 𝔟'.conSeq g z q) ?_ (ContactBounds.tendsto_slope _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_conSeq hg z).sub (𝔟'.tendsto_conSeq hg z)
  have near : dist (Fil.ind (𝔟.jet g q)) (Fil.ind (𝔟'.jet g q)) ≤ √q * √(𝔟.rk + 𝔟'.rk - 2 * (𝔟.inf 𝔟').rk) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq, Fil.nrm_ind_sq, Fil.nrm_ind_sq, Fil.inner_indicator_indicator₂, (reading_subbundle_jet hg q).val_eq,
      (reading_subbundle_jet hg q).val_eq]
    linarith [(reading_subbundle_jet hg q).rk_inf_le 𝔟 𝔟']
  have := (ip_quadrilateral_le₂ (jetLabel z q) (jetLabel 0 q) _ _).trans (mul_le_mul_of_nonneg_left near dist_nonneg)
  rw [dist_jetLabel_eq, ContactBounds.sqrt_mul_sqrt] at this
  rw [Subbundle₂.conSeq, Subbundle₂.conSeq, nrm]
  linarith
theorem conInt_bounds (c : Curve M) (z : M.F) (R : ℕ) (hz : IsIntegerLabel z R) :
    limUnder cofinite (fun s : K => ip z (c.fib (s, 1))) ≤ c.conInt g z R ∧
      c.conInt g z R ≤ ip z (c.fib (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.exists_tendsto_const z
  have zero : c.con g 0 = 0 := by simp [Curve.con, Subbundle₂.con_zero hg, Fil.mean_zero]
  rw [← c.con_eq_conInt hg hz, (tendsto_affine (F := fun p => ip z (c.fib p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, zero_box] using c.con_box hg 0 z hr, c.con_le_fib hg z⟩
end Contact
end HarderNarasimhan
end AbcFoundations
