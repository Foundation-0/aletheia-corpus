module
public import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting
public import AbcConjecture.Foundations.JetTheory.Lifts.CurveLattice
public import AbcConjecture.Foundations.JetTheory.BlockGradings
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
import AbcConjecture.Foundations.Preliminaries.Probability.NormalMoments
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.LatticeMaps

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
section Exact
variable {L : Type*} [RkLat L]
private theorem inRange_iff {z : Fil L} {R : ℝ} : InRange z R ↔ z.Within R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem cut_sq_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem ratio_pow_le {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.AbcNumberFields.LiftsT.eventually_dist_clip_le_atScale (c : ℕ)
    (hbe0 : 4 * c + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {L : Type} [RkLat L] (x : Fil L) (a : ℝ≥0), HasSubGaussianMoments x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(AbcNumberFields.LiftsT.tt s) * nrm x ≤ a → dist x (x.clip a) ≤ s.ti c := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_log_J_le,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_J 1 (4 * c) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale] with s hlogJ ⟨ht, hl, hJ⟩ hJc ⟨_, _, ti, _⟩ L _ x a hx ha hσ
  clear hbe0
  have hl0 : 0 < s.lam := by linarith
  have hJ0 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(AbcNumberFields.LiftsT.tt s) := by positivity
    have zero : x = 0 := nrm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (nrm_nonneg x))
    have range : InRange x (0 : ℝ≥0) := zero ▸ ⟨Fil.const_step_of_le (by simp), fun _ => Fil.const_step_of_lt⟩
    rw [range.clip_eq_self_of_inRange, dist_self]
    exact (ti c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (ti c).le two_ne_zero).1 ?_
  calc dist x (x.clip a) ^ 2 ≤ a ^ 2 * (2 * ⌈(AbcNumberFields.LiftsT.tt s)⌉₊ * nrm x ^ 2 / a ^ 2) ^ ⌈(AbcNumberFields.LiftsT.tt s)⌉₊ :=
        hx.dist_clip_sq_le_of_subGaussian le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(AbcNumberFields.LiftsT.tt s)) := by
        gcongr
        exact ratio_pow_le ht pos (nrm_nonneg x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ hJ0 ((Real.log_le_iff_le_exp hJ0).1 hlogJ)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJc
    _ = s.ti c ^ 2 := by rw [Sc.ti, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
end Model
end AbcFoundations.JetTheory
