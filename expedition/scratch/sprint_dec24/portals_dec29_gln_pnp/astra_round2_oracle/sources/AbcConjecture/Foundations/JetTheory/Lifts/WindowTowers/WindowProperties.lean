module

public import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.IntegerNodes
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables
import AbcConjecture.Foundations.JetTheory.BandLawByMoments

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowTowerLifts
open HCone ShiftOrder
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n : ℕ} {η l : ℝ}

theorem realMix_eq_mix_toNNReal (x y : UniformVariablePoint W n) {α : ℝ} (hα : 0 ≤ α) (E : NameSampleSpace → ZMod (p ^ n)) :
    boxConvexCombination α (x E) (y E) = mix x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [boxConvexCombination, mix, Real.toNNReal_coe]
  rfl
theorem mix_one (x y : UniformVariablePoint W n) : mix x y 1 = y := funext fun E => by simp [mix]

theorem exists_pair {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : ∃ E' : NameSampleSpace → ZMod (p ^ n), Unif (pair E E') :=
  let ⟨E', u, ind⟩ := exists_indep (ZMod (p ^ n)) hE.1
  ⟨E', unif_pair_iff.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : Digits W}
theorem subGaussian_zero (D : Digits W) (hp : 3 ≤ p) : HasSubGaussianMoments (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := exists_fresh (Empty → ZMod p) ∅
  simpa [finsetBoxSum] using D.subGaussian hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem nrm_label {x y : UniformVariablePoint W n} (hx : IsNormalPoint x) (hy : Eqv y) {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂))
    (s : ℤ) : nrm (x (ln E₁ E₂ s) ⊞₂ y E₂) ^ 2 = nrm (x E₁) ^ 2 + nrm (y E₂) ^ 2 := by
  obtain ⟨u₁, u₂, ind⟩ := unif_pair_iff.1 (uniform_pair_linearForm hE s)
  rw [nrm_box_sq, N_var ind (hx.inN _ u₁) (hx.eqv.fix u₁) (hy.fix u₂),
    nrm_eqv hx.eqv u₁ (unif_pair_iff.1 hE).1, mul_zero, add_zero]

variable (T : Window D n η l) {j : ℕ}

theorem subGaussian_jet (hp : 3 ≤ p) (hj : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : HasSubGaussianMoments (T.G j E) := by
  obtain _ | j := j
  · exact T.G_zero E ▸ subGaussian_zero D hp
  · obtain ⟨E', hE'⟩ := exists_pair hE
    exact mix_one (T.G j) (T.G (j + 1)) ▸ (T.subG j hj 1 le_rfl E E' hE').1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem mix_nrm (h : Par p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) :
    HasSubGaussianMoments (boxConvexCombination α (T.G j E) (T.G (j + 1) E)) ∧ nrm (boxConvexCombination α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * wd η ∧
      dist (boxConvexCombination α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * wd η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ wd η := by linarith [h.wd_le.1, h.η0]
  obtain ⟨E', hE'⟩ := exists_pair hE
  have self := T.innerMixture j hj _ le _ le E hE
  have top := T.innerMixture j hj _ le 1 le_rfl E hE
  rw [coneInner_self, Real.coe_toNNReal _ hα.1] at self
  rw [mix_one, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [realMix_eq_mix_toNNReal _ _ hα.1, dist_sq_eq, self, top, (T.G_mass (j + 1) hj E hE).2]
  refine ⟨(T.subG j hj _ le E E' hE').1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂))
include hE

omit [W.IsDense] in
theorem cut_nodes (hp : 7 ≤ p) {r : UniformVariablePoint W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (ln E₁ E₂ (n3 v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := hZ p (fun v => (n3 v : ℤ)) x 6
    InInvariantPolarCone u ∧ cut W (thetaNNReal η l) u = T.q j (ln E₁ E₂ 6) ⊞₂ hiN η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : NameSampleSpace → Δ) (y : Fin 3 → W.M.F), Indep (pair E₁ E₂) Z → (∀ v, Fix Z (y v)) →
      hZ p (fun v => (n3 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hZ p (fun v => (n3 v : ℤ)) y 6 := by
  intro x u
  have shift : PShift r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.f_shift j hj, T.G_shift j hj]
  have label : ∀ v, lab (UniformVariablePoint.mul l.toNNReal r) (UniformVariablePoint.mul l.toNNReal (T.G j)) E₁ E₂ (node p (n3 v)) = x v := fun v =>
    (shift.smul l.toNNReal).label_node hE _
  have six : node p 6 = (6 : ZMod p) := by simp [node]
  obtain ⟨split, inN, cut⟩ := T.curve_cut_eq j hj r hr E₁ E₂ hE
  have hu := integerNodeFiber_eq_rationalNodeFiber label 6
  refine ⟨?_, ?_, fun Z y hZ hy => ?_⟩
  · rwa [← nodes_eq_nodesZeroTwoThree, ← six, ← hu] at inN
  · rwa [← nodes_eq_nodesZeroTwoThree, ← six, ← hu, PShift.label_node (T.q_shift j hj) hE] at cut
  · have ext := (node_injective (threeNodes_injective_zmod hp)).extend_apply y fun _ => 0
    rw [integerNodeFiber_eq_rationalNodeFiber (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), integerNodeFiber_eq_rationalNodeFiber ext]
    refine (split Z _ _ _ hZ fun v hv => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, node p (n3 i) = v := by simpa [nodes] using hv
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem nodes_mix (h : Par p η l) {α : ℝ} (hα : 2 * Real.exp (wd η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      loNNReal η l • (boxConvexCombination α (T.G j (ln E₁ E₂ (c v))) (T.G (j + 1) (ln E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * nrm (x v)) ^ 2 - nrm (hZ p c x s) ^ 2 ≤ 2 * k * lo η l * (hi η l - lo η l)) ∧
    dist (((k : ℝ≥0) * loNNReal η l)⁻¹ • hZ p c x s)
      (boxConvexCombination (α - 1 / k) (T.G j (ln E₁ E₂ s)) (T.G (j + 1) (ln E₁ E₂ s)) ⊞₂
        boxConvexCombination (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * wd η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have lo₀ : 0 ≤ lo η l := mul_nonneg (by linarith [h.l2]) (by linarith [h.η4])
  have lohi : lo η l ≤ hi η l := by rw [lo, hi]; nlinarith [h.η0, h.l2]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ wd η by linarith [h.wd_le.1, h.η0])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨isNormalPoint₂, -, -⟩ := T.mix_normalPoint j hj α le
  have low := T.GWindowIsNormalPoint j hj.le
  have label : ∀ t, lab (mix (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (node p t) =
      mix (T.G j) (T.G (j + 1)) α (ln E₁ E₂ t) ⊞₂ T.G j E₂ := PShift.label_node (T.mix_shift j hj α le) hE
  have hx : ∀ v, x v = loNNReal η l • (mix (T.G j) (T.G (j + 1)) α (ln E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, realMix_eq_mix_toNNReal _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, near⟩ := T.curve_mix_estimate j hj α le (nodes p c) E₁ E₂ (node p s) hE
    (by rw [card_nodes hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← integerNodeFiber_eq_rationalNodeFiber (z := x) fun v => by rw [hx, label]; rfl, card_nodes hc] at norm near
  refine ⟨fun v => ?_, ?_⟩
  · have same : nrm (x v) ^ 2 = nrm ((lo η l).toNNReal •
        lab (mix (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (node p s)) ^ 2 := by
      rw [hx, label, nrm_smul, nrm_smul, mul_pow, mul_pow, nrm_label isNormalPoint₂ low.eqv hE, nrm_label isNormalPoint₂ low.eqv hE, loNNReal]
    have gap : 0 ≤ 2 * k * lo η l * (hi η l - lo η l) := by have := sub_nonneg.2 lohi; positivity
    rw [mul_pow, same, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ gap, pow_le_pow_left₀ lo₀ lohi 2]
  · obtain ⟨npt₁, -, -⟩ := T.mix_normalPoint j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨npt₂, -, above⟩ := T.mix_normalPoint j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := PShift.trans (T.mix_shift j hj _ (tsub_le_self.trans le)) npt₁.eqv low npt₂.eqv above
    rw [shift.label_node hE] at near
    rwa [coe_inv, ← NNReal.coe_sub inv', realMix_eq_mix_toNNReal _ _ (NNReal.coe_nonneg _), realMix_eq_mix_toNNReal _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem nodes_Phi (s : ℤ) : dist (hZ p c (fun v => T.q j (ln E₁ E₂ (c v)) ⊞₂ hiN η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (ln E₁ E₂ s) ⊞₂ hiN η l • T.G j E₂)) ≤ 7 * l * √(wd η) := by
  have label := PShift.label_node (y := UniformVariablePoint.mul (WindowUpperEndNNReal η l) (T.G j)) (T.q_shift j hj) hE
  have near := T.curve_q_near j hj (nodes p c) E₁ E₂ (node p s) hE ((card_nodes hc).symm ▸ hk)
  dsimp only at near
  rwa [← integerNodeFiber_eq_rationalNodeFiber fun v => label (c v), card_nodes hc, label] at near

end AbcFoundations.JetTheory.WindowTowerLifts
