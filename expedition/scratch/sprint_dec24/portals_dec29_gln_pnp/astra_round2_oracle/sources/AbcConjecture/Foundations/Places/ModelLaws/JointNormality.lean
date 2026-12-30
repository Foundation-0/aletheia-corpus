module

public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus
public import AbcConjecture.Foundations.Places.JoinDegree
public import AbcConjecture.Foundations.Preliminaries.Probability.Quadrant
import AbcConjecture.Foundations.Places.BitsToNames.NormalLaws
import AbcConjecture.Foundations.Places.NormalLaw.Basic
import AbcConjecture.Foundations.Preliminaries.Probability.IntegratedTail

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AbcFoundations.ModelLaws
open HCone
universe u

theorem map_fst_normalPair (p q r : ℝ) : (normalPair p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [normalPair, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem joinDegree_pair_of_mean_eq_zero {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} (hm : M.mass = 1) (y : M.F) {y' : M.F}
    (h0 : y'.mean = 0) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Fil.law2 y y' := by
  have snd := Fil.integrable_snd y y'
  have raised : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Fil.law2 y y') := snd.add (integrable_const ϑ)
  have excess : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Fil.law2 y y') :=
    StopLoss.integrable_cut ((Fil.integrable_fst y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [joinDegree_pair_eq_integral_max hm, split]
  rw [integral_add raised excess, integral_add snd (integrable_const ϑ), ← Fil.mean_eq_snd, h0, integral_const,
    Fil.jointLaw_univ, FiniteLengthSystem.mass_eq, hm, one_smul, zero_add]

variable {N : Type} [Alphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {Q : LeveledPartitionParty N → Prop}
  {F : LeveledPartitionParty N → M.F} (h : ChainNormal Q F) {I : Finset N} {x x' : LeveledPartitionParty N}
include h

theorem exists_jointLaw_normal (hx : Q x) (hx' : Q x') (hc : LeveledPartitionParty.OneChain I x x') :
    ∃ q r, Fil.law2 (F x) (F x') = normalPair x.norm q r ∧ LeveledPartitionParty.entropyDist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := LeveledPartitionParty.entropyInner_sq_le hc.1 hc.2.1
  rw [← hc.1.norm_sq, ← hc.2.1.norm_sq] at cs
  obtain ⟨-, h₂, h₃⟩ := BitsToIndicesExtension.cholesky_factor_two (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.norm_nonneg] at h₂ h₃
  refine ⟨_, _, Fil.jointLaw_unique _ _ fun a b => (normalPair_quadrant _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.norm_sq h₂ (h₃.trans hc.2.1.norm_sq) a b).symm, ?_⟩
  rw [LeveledPartitionParty.entropyDist_sq hc.1 hc.2.1, ← hc.1.norm_sq, ← hc.2.1.norm_sq]
  linear_combination 2 * h₂ - h₃

theorem dist_eq (hx : Q x) (hx' : Q x') (hc : LeveledPartitionParty.OneChain I x x') :
    dist (F x) (F x') = LeveledPartitionParty.entropyDist I x x' := by
  obtain ⟨q, r, law, sq⟩ := exists_jointLaw_normal h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [Fil.dist_sq, law, integral_sub_sq_normalPair, ← sq, LeveledPartitionParty.entropyDist]

theorem law_eq (hx : Q x) (hI : x.IsOn I) : (F x).law = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.oneChain_scale one_pos one_pos
  rw [LeveledPartitionParty.scale_one] at self
  obtain ⟨q, r, law, -⟩ := exists_jointLaw_normal h hx hx self
  rw [Fil.law, law, map_fst_normalPair]

theorem mean_eq (hx : Q x) (hI : x.IsOn I) : (F x).mean = 0 := by
  rw [Fil.mean, law_eq h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem nrm_eq (hx : Q x) (hI : x.IsOn I) : nrm (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (nrm_nonneg _) x.norm_nonneg).1 ?_
  rw [Fil.nrm_sq_eq, law_eq h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem length_step_of_isOn (hx : Q x) (hI : x.IsOn I) (b : ℝ) : FiniteLengthSystem.lg ((F x).step b) = normalTail x.norm b := by
  rw [← FiniteLengthSystem.val_eq_length, ← Fil.law_Ici, law_eq h hx hI, NormalLaw.normal_Ici]

theorem F_zero (h₀ : Q LeveledPartitionParty.zero) : F LeveledPartitionParty.zero = 0 :=
  nrm_eq_zero.1 ((nrm_eq h h₀ (LeveledPartitionParty.isOn_zero (I := ∅))).trans LeveledPartitionParty.leveledPartitionParty_norm_zero)

theorem inner_eq_entropyInner (hx : Q x) (hx' : Q x') (hc : LeveledPartitionParty.OneChain I x x') : ip (F x) (F x') = LeveledPartitionParty.entropyInner I x x' := by
  rw [ip, nrm_eq h hx hc.1, nrm_eq h hx' hc.2.1, dist_eq h hx hx' hc, LeveledPartitionParty.entropyDist_sq hc.1 hc.2.1, hc.1.norm_sq,
    hc.2.1.norm_sq]
  ring

theorem F_scale (hQ : IsLeveledPartitionClass Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.oneChain_scale pos one_pos
  have apart := hI.entropyDist_scale pos one_pos
  rw [LeveledPartitionParty.scale_one] at chain apart
  refine NormalLaw.eq_smul_of_dist ?_ ?_
  · rw [nrm_eq h (hQ.scale hx pos) (hI.scale pos), nrm_eq h hx hI, (hQ.plus hx).norm_scale pos]
  · rw [dist_eq h (hQ.scale hx pos) hx chain, apart, nrm_eq h hx hI]

theorem joinDeg_pair (hm : M.mass = 1) (hx : Q x) (hx' : Q x') (hc : LeveledPartitionParty.OneChain I x x') (ϑ : ℝ) :
    joinDeg F (Sys.pair x x' ϑ) = ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := exists_jointLaw_normal h hx hx' hc
  rw [← integral_excess_normalPair sq, ← law, ← joinDegree_pair_of_mean_eq_zero hm _ (mean_eq h hx' hc.2.1), joinDeg_eq]
  simp only [Sys.pair, apply_ite F]

theorem eq_box_of_entropyInner {w y z : LeveledPartitionParty N} (hw : Q w) (hy : Q y) (hz : Q z) (wy : LeveledPartitionParty.OneChain I w y)
    (wz : LeveledPartitionParty.OneChain I w z) (yz : LeveledPartitionParty.OneChain I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.IsOn I → LeveledPartitionParty.entropyInner I w u = ϱ * LeveledPartitionParty.entropyInner I z u + LeveledPartitionParty.entropyInner I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w wy.1
  have ey := add y wy.2.1
  have ez := add z wz.2.1
  rw [LeveledPartitionParty.entropyInner_comm I z w, LeveledPartitionParty.entropyInner_comm I y w] at ww
  rw [LeveledPartitionParty.entropyInner_comm I y z] at ez
  have box : nrm ((ϱ • F z) ⊞₂ F y) ^ 2 = LeveledPartitionParty.entropyInner I w w := by
    rw [nrm_box_sq, nrm_smul, mul_pow, coneInner_smul_left, nrm_eq h hz yz.2.1, nrm_eq h hy yz.1, inner_eq_entropyInner h hz hy yz.symm,
      yz.1.norm_sq, yz.2.1.norm_sq, ww, ey, ez]
    ring
  refine eq_box (le_of_eq ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_)) (le_of_eq ?_)
  · rw [box, nrm_eq h hw wy.1, wy.1.norm_sq]
  · rw [box, coneInner_smul_right, inner_eq_entropyInner h hw hz wz, inner_eq_entropyInner h hw hy wy, ww]

end AbcFoundations.ModelLaws
