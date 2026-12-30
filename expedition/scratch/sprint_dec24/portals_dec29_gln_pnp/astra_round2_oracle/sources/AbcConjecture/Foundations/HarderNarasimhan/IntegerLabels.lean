module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionLaws
public import AbcConjecture.Foundations.HarderNarasimhan.ContactInequalities
import AbcConjecture.Foundations.HarderNarasimhan.LevelIncrements.StepSums
import AbcConjecture.Foundations.HarderNarasimhan.LevelIncrements.Increments
import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.LagrangeBound
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem gr_Gam_le {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.fil (D.z v)) (e : ℕ) : d.gr _ (D.Gam e) ≤ D'.Gam e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.gr _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (formMat (D.g v) e).det := (formMat_det (D.det v) e).isUnit
  rw [d.gr_map_of_inv (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact PP.Sub.map_mono _ (le_iInf (α := N.Sub _) fun j =>
    ((d.gr _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data
variable (D : Data M k)
theorem hnCurve_fiber_step (p : K × K) (a : ℝ) : (D.hn.fib p).step a = (D.labelWordSubbundle (D.idx a)).fib p := rfl
private theorem hnCurve_fiber_step_sub (p : K × K) (j : ℕ) : (D.hn.fib p).step (D.RR - j) = (D.labelWordSubbundle (j + 1)).fib p := by
  rw [hnCurve_fiber_step, LevelIncrements.idx_sub]
theorem hnCurve_fiber_of_off {p : K × K} (hp : D.Off p) : D.hn.fib p = D.fib p :=
  Fil.ext (funext fun a => by rw [hnCurve_fiber_step, D.labelWordSubbundle_fib_off _ hp, D.fib_step hp])
set_option linter.unusedVariables false in
theorem intLab_fib {p : K × K} (hp : p ≠ 0) : IsIntegerLabel (D.hn.fib p) D.RR := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [hnCurve_fiber_step, idx, Int.ceil_intCast]
  · have := D.hnCurve_fiber_step_sub p (2 * D.RR)
    rwa [LevelIncrements.labelWordSubbundle_top D (Nat.lt_succ_self _), Subbundle₂.const_fib,
      show (D.RR - (2 * D.RR : ℕ) : ℝ) = -D.RR by push_cast; ring] at this
  · have : D.idx (D.RR + 1) = 0 := by
      rw [idx, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [hnCurve_fiber_step, this, LevelIncrements.labelWordSubbundle_zero, Subbundle₂.const_fib]
theorem length_Gamma_eq_sum_hnCurve_steps {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteLengthSystem.lg (D.Gam e) = ∑ j ∈ Finset.range e, FiniteLengthSystem.lg ((D.hn.fib p).step (D.RR - j)) := by
  have incr : ∀ j, D.rho (j + 1) = FiniteLengthSystem.lg (D.Gam (j + 1)) - FiniteLengthSystem.lg (D.Gam j) := fun _ => rfl
  simp only [hnCurve_fiber_step_sub, Subbundle₂.length_fiber_eq_rank _ hp, labelWordSubbundle_rk, incr]
  rw [Finset.sum_range_sub fun e => FiniteLengthSystem.lg (D.Gam e), SaturatedFamilies.length_fin_zero, sub_zero]
theorem mean_fib {p : K × K} (hp : p ≠ 0) : (D.hn.fib p).mean = ∑ v, (D.z v).mean := by
  have hermite := D.length_Gamma_large 0
  rw [zero_add, D.length_Gamma_eq_sum_hnCurve_steps hp, ← (D.intLab_fib hp).mean_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem sum_length_sections {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.RR), FiniteLengthSystem.lg (D.Gam (e + 1)) =
    (nrm (D.hn.fib p) ^ 2 + (2 * D.RR + 1) * ∑ v, (D.z v).mean + D.RR * (D.RR + 1) * M.mass) / 2 := by
  have first := (D.intLab_fib hp).mean_eq
  have split : 2 * ∑ j ∈ Finset.range (2 * D.RR), ((2 * D.RR : ℕ) - j : ℝ) * FiniteLengthSystem.lg ((D.hn.fib p).step (D.RR - j)) =
      ∑ j ∈ Finset.range (2 * D.RR), (2 * (D.RR - j : ℝ) - 1) * FiniteLengthSystem.lg ((D.hn.fib p).step (D.RR - j)) +
        (2 * D.RR + 1) * ∑ j ∈ Finset.range (2 * D.RR), FiniteLengthSystem.lg ((D.hn.fib p).step (D.RR - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.length_Gamma_eq_sum_hnCurve_steps hp, LevelIncrements.sum_sum_range_succ]
  rw [(D.intLab_fib hp).nrm_sq, ← D.mean_fib hp]
  linear_combination split / 2 - (2 * D.RR + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendsto_subbundleDegree {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) : Tendsto
    (fun e : ℕ => FiniteLengthSystem.lg (M := M) (𝔟.b e ⊓ D.Gam e) - (e - D.RR) * 𝔟.rk) atTop (𝓝 (D.degB 𝔟)) := by
  have jets := 𝔟.tendsto_jets D.g D.det D.apart (fun v => 2 * D.R v) fun v => filtrationLattice (D.z v) (D.R v)
  have lim := (jets.sub h.tendsto).sub_const (D.RR * 𝔟.rk)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [Gam_eq_jets, ← Finset.mul_sum, RR]
    push_cast
    ring
  · simp only [degB, Subbundle₂.conInt, RR, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem subbundleDegree_le_inner {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) {p : K × K} (hp : p ≠ 0) :
    D.degB 𝔟 ≤ ip (Fil.ind (𝔟.fib p)) (D.hn.fib p) := by
  refine le_of_tendsto (D.tendsto_subbundleDegree h) ((eventually_ge_atTop (2 * D.RR)).mono fun e he => ?_)
  have layer := LevelIncrements.inner_ind_of_le (D.intLab_fib hp) (𝔟.fib p) he
  simp only [hnCurve_fiber_step_sub, 𝔟.length_fiber_eq_rank hp] at layer
  linarith [LevelIncrements.length_inf_Gamma_le D 𝔟 hp e]
private theorem inner_ind_labelWordSubbundle_hnCurve (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    ip (Fil.ind ((D.labelWordSubbundle e).fib p)) (D.hn.fib p) = FiniteLengthSystem.lg (D.Gam e) - (e - D.RR) * D.rho e := by
  have layer := LevelIncrements.inner_ind_of_le (D.intLab_fib hp) ((D.labelWordSubbundle e).fib p) (Nat.le_add_left (2 * D.RR) e)
  have low : ∑ j ∈ Finset.range e, FiniteLengthSystem.lg (M := M) ((D.labelWordSubbundle e).fib p ⊓ (D.hn.fib p).step (D.RR - j)) =
      FiniteLengthSystem.lg (D.Gam e) := by
    rw [D.length_Gamma_eq_sum_hnCurve_steps hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.hnCurve_fiber_step_sub p j).trans_le (Subbundle₂.fib_mono (LevelIncrements.labelWordSubbundle_mono D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.labelWordSubbundle e).fib p ⊓ (D.hn.fib p).step (D.RR - (e + j : ℕ)) = (D.labelWordSubbundle e).fib p := fun j =>
    inf_eq_left.2 ((Subbundle₂.fib_mono (LevelIncrements.labelWordSubbundle_mono D (by omega)) p).trans_eq (D.hnCurve_fiber_step_sub p _).symm)
  simp only [Finset.sum_range_add, low, high, Subbundle₂.length_fiber_eq_rank _ hp, labelWordSubbundle_rk, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at layer
  push_cast at layer
  linarith
theorem degB_labelWordSubbundle (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.degB (D.labelWordSubbundle e) = ip (Fil.ind ((D.labelWordSubbundle e).fib p)) (D.hn.fib p) := by
  refine (D.subbundleDegree_le_inner (D.labelWordSubbundle_finDeg e) hp).antisymm
    (ge_of_tendsto (D.tendsto_subbundleDegree (D.labelWordSubbundle_finDeg e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : FiniteLengthSystem.lg (D.GeneratedSections e (e + j)) ≤ FiniteLengthSystem.lg (M := M) ((D.labelWordSubbundle e).b (e + j) ⊓ D.Gam (e + j)) :=
    FiniteLengthSystem.length_strictMono.monotone (le_inf (D.generatedSections_le_hFam he) (D.generatedSections_le_sections he))
  rw [length_GammaJ] at le
  rw [D.inner_ind_labelWordSubbundle_hnCurve e hp, labelWordSubbundle_rk]
  push_cast
  linarith
theorem subbundleDegree_supermodular {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    D.degB 𝔟 + D.degB 𝔟' ≤ D.degB (𝔟.join 𝔟') + D.degB (𝔟.inf 𝔟') := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_subbundleDegree h).add (D.tendsto_subbundleDegree h'))
    ((D.tendsto_subbundleDegree (h.join h')).add (D.tendsto_subbundleDegree (h.inf h'))) fun e => ?_
  have modular := FiniteLengthSystem.length_modular₂ (M := M) (𝔟.b e ⊓ D.Gam e) (𝔟'.b e ⊓ D.Gam e)
  have join : FiniteLengthSystem.lg (M := M) (𝔟.b e ⊓ D.Gam e ⊔ 𝔟'.b e ⊓ D.Gam e) ≤
      FiniteLengthSystem.lg (M := M) ((𝔟.join 𝔟').b e ⊓ D.Gam e) := FiniteLengthSystem.length_strictMono.monotone
    (sup_le (inf_le_inf_right _ (Subbundle₂.le_join_left e)) (inf_le_inf_right _ (Subbundle₂.le_join_right e)))
  have meet : 𝔟.b e ⊓ D.Gam e ⊓ (𝔟'.b e ⊓ D.Gam e) = (𝔟.inf 𝔟').b e ⊓ D.Gam e := (inf_inf_distrib_right ..).symm
  rw [meet] at modular
  linear_combination join - modular + (e - D.RR) * Subbundle₂.rk_join h h'
theorem subbundleDegree_le_degeneration {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) (D' : Data N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.fil (D.z v)) {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) : D.degB 𝔟 ≤ D'.degB (𝔟.degen d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.degen_spec d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_subbundleDegree h) (D'.tendsto_subbundleDegree fin) fun e => ?_
  rw [rk, RR, RR, hR, ← d.lengthGr]
  refine sub_le_sub_right (FiniteLengthSystem.length_strictMono.monotone (((d.gr _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (SaturatedFamilies.le_satur (fun e => d.gr (Fin e) (𝔟.b e)) e) (gr_Gam_le d D D' hg hR hz e)
omit [Infinite K] in
private theorem deg_eq_integral (c : Curve M) :
    Integrable (fun a => D.degB (c.step a) - if a < 0 then ∑ v, (D.z v).mean else 0) ∧
      D.Deg c = ∫ a, (D.degB (c.step a) - if a < 0 then ∑ v, (D.z v).mean else 0) := by
  have con := fun v => LevelIncrements.integrable_step c (·.conInt (D.g v) (D.z v) (D.R v))
    (by rw [LevelIncrements.conInt_const (D.det v) (D.int v), Fil.ind_bot, coneInner_zero_left])
    ((LevelIncrements.conInt_const (D.det v) (D.int v) ⊤).trans (Fil.inner_ind_top₂ _))
  have dg := LevelIncrements.integrable_step c Subbundle₂.dg (Subbundle₂.const_finDeg _).2 (Subbundle₂.const_finDeg _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.degB (c.step a) - if a < 0 then ∑ v, (D.z v).mean else 0) = fun a =>
      ∑ v, ((c.step a).conInt (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).mean else 0) - (c.step a).dg := by
    funext a
    rw [degB, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem deg_le_fib (c : Curve M) {p : K × K} (hp : p ≠ 0) : D.Deg c ≤ ip (c.fib p) (D.hn.fib p) := by
  obtain ⟨int, eq⟩ := D.deg_eq_integral c
  obtain ⟨int', eq'⟩ := LevelIncrements.inner_eq_integral_layerCake (c.fib p) (D.hn.fib p)
  rw [D.mean_fib hp] at int' eq'
  rw [eq, eq']
  exact integral_mono int int' fun a => sub_le_sub_right (D.subbundleDegree_le_inner (c.deg a) hp) _
theorem deg_le (c : Curve M) : D.Deg c ≤ c.genericProduct D.hn :=
  ge_of_tendsto' (c.tendsto_genericProduct D.hn) fun s => D.deg_le_fib c (pt_ne_zero s)
theorem degree_harderNarasimhan : D.Deg D.hn = D.hn.genericProduct D.hn := by
  have hp := pt_ne_zero (K := K) OnePoint.infty
  rw [D.hn.genericProduct_self hp, ← coneInner_self, (LevelIncrements.inner_eq_integral_layerCake _ _).2, D.mean_fib hp, (D.deg_eq_integral _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.degB_labelWordSubbundle _ hp))
end Data
theorem genericDist_hnCurve_le (D D' : Data M k) (hg : D.g = D'.g) : D.hn.genericDist D'.hn ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data M k) (c : Curve M), E.Deg c = ∑ v, c.con (E.g v) (E.z v) - c.dg := fun E c => by
    simp only [Data.Deg, fun v => Curve.con_eq_conInt (E.det v) c (E.int v)]
  have h₁ := D.deg_le D'.hn
  have h₂ := D'.deg_le D.hn
  have h₃ := D.degree_harderNarasimhan
  have h₄ := D'.degree_harderNarasimhan
  have quad := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    Curve.con_quad (D.det v) D.hn D'.hn (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at quad
  rw [LevelIncrements.genericProduct_comm] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact LevelIncrements.sqrt_le_of_le_mul (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) quad)
theorem dist_harderNarasimhan_fiber_le (D D' : Data M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.hn.fib p) (D'.hn.fib p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (genericDist_hnCurve_le D D' hg)
  rw [dist_sq_eq, D.hn.genericProduct_self hp, D'.hn.genericProduct_self hp]
  linarith [D.hn.genericProduct_le_inner_fiber D'.hn hp]
theorem pos (D : Data M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, ip (D.z v) y ≤ ip (D.hn.fib p) y := by
  have step : ∀ S, ∑ v, ip (Fil.ind S) (D.z v) ≤ ip (Fil.ind S) (D.hn.fib p) := fun S => by
    simpa only [Data.degB, fun v => LevelIncrements.conInt_const (D.det v) (D.int v), (Subbundle₂.const_finDeg S).2, sub_zero,
      Subbundle₂.const_fib] using D.subbundleDegree_le_inner (Subbundle₂.const_finDeg S).1 hp
  simp only [coneInner_comm _ y, Fil.inner_eq_integral_steps₂ y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_layer _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_layer _) (y.integrable_layer _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.mean_fib hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem hnCurve_fiber_two_nodes (D : Data M 2) (p : K × K) (hp : p ≠ 0) : D.hn.fib p = D.z 0 ⊞₂ D.z 1 := by
  refine (Fil.box_eq_of_levels (fun a b => ?_) (by rw [D.mean_fib hp, Fin.sum_univ_two])).symm
  have := LevelIncrements.iInf_step_le D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem hnCurve_fiber_one_node (D : Data M 1) (p : K × K) (hp : p ≠ 0) : D.hn.fib p = D.z 0 := by
  refine (Fil.eq_of_step_le_of_mean (fun a => ?_) (by rw [D.mean_fib hp, Fin.sum_univ_one])).symm
  have := LevelIncrements.iInf_step_le D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem hnCurve_fiber_zero_nodes (D : Data M 0) (p : K × K) (hp : p ≠ 0) : D.hn.fib p = 0 := by
  have int : IsIntegerLabel (D.hn.fib p) 0 := D.intLab_fib hp
  refine (Fil.eq_of_step_le_of_mean (fun a => ?_) (by simp [D.mean_fib hp, Fil.mean_zero])).symm
  rw [Fil.zero_step]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.hn.fib p).anti (by simpa using ha))
  · exact bot_le

end HarderNarasimhan
end AbcFoundations
