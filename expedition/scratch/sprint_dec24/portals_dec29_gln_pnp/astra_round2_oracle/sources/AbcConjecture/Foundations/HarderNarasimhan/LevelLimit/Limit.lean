module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Bundle
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod
import AbcConjecture.Foundations.HarderNarasimhan.LevelLimit.OneLevel

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.LevelLimit
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem dist_box_right (x y y' : FiberFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box x y x y'

theorem stable_intPart {S : PreSL2Structure M} {y : FiberFiltration M} (hy : ∀ a, S.Stable (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.Stable ((intPart R (c • y)).step a) := by
  rw [intPart, Fil.round_step, Fil.step_clip_eq_ite, Fil.smul_step hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (PP.Sub.mapEnd_bot _).le, fun _ => ⟨(PP.Sub.mapEnd_bot _).le, (PP.Sub.mapEnd_bot _).le⟩⟩

theorem eventually_dist_intPart (z : FiberFiltration M) : ∀ᶠ R : ℕ in atTop, dist z (intPart R z) ≤ 1 + √M.mass := by
  have lim := (z.tendsto_clip.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.clip R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (Fil.dist_round one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_sub_wt_le (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem tendsto_star {X : Type*} [MetricSpace X] [HCone X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, nrm (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (best : ∀ e, IsBest (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((lineGap (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (lineVal (f e) (g e) s)) atTop (𝓝 (deltaStarWeighted C ω • x (weightStarMap C ω s))) := by
  obtain ⟨gap, val⟩ := star_spec C ω f g best
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((lineGap (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (deltaStarWeighted C ω)) := by
    refine NNReal.tendsto_coe.1 (gap.congr fun e => ?_)
    obtain ⟨f₀, g₀, best₀, nonneg⟩ := exists_best (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((lineGap (wt p ω e) C (f e) (g e)).toNat : ℝ) = lineGap (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((best e).2 f₀ g₀ best₀.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := deltaStarWeighted C ω)).eq_or_lt with zero | pos
  · rw [← zero, HCone.zero_smul, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (lineVal (f e) (g e) s), ← nrm_smul, nrm]
  · have := (HCone.continuous_smul.tendsto (deltaStarWeighted C ω, x (weightStarMap C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SL2Structure M} {m : ℕ} (hS : S.toIntGrading.Bdd m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → FiberFiltration M} (hy : ∀ v ∈ C, ∀ a, S.Stable ((y (rat p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (rat p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem dist_level (e : ℕ) {f g : (ZMod p)[X]} (best : IsBest (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • hInf p (C.map (rat p)) (fun v => w v • S.wh v ⊞₂ y v) (rat p s))
      (((lineGap (wt p ω e) C f g).toNat : ℝ≥0) • S.wh (rat p (lineVal f g s)) ⊞₂
        (p : ℝ≥0) ^ e • hInf p (C.map (rat p)) y (rat p s)) ≤
      C.card * (2 * nrm S.toIntGrading.w + 2 * (1 + √M.mass)) := by
  have Q0 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (rat p)).eventually_all).2 fun v _ =>
    eventually_dist_intPart ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → FiberFiltration M, z = fun v => intPart R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (rat p v) = wt p ω e v :=
    ⟨Function.extend (rat p) (wt p ω e) 0, (rat p).injective.extend_apply _ _⟩
  have exact := hInf_level p hS C best (z := z) (z' := fun v => (a v : ℝ≥0) • S.wh v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ intLab_intPart R _⟩) (fun v hv => hz ▸ stable_intPart (hy v hv) Q0 R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → FiberFiltration M, (p : ℝ≥0) ^ e • hInf p (C.map (rat p)) x (rat p s) =
      hInf p (C.map (rat p)) (fun v => (p : ℝ≥0) ^ e • x v) (rat p s) := fun x => by
    rw [← hInf_smul, (root_rat p e s).1]
  have near : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (rat p v)) (z (rat p v)) ≤ 1 + √M.mass := fun v hv =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ hv)
  have h₁ := hInf_lip p (C.map (rat p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.wh v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.wh v ⊞₂ z v) (rat p s)
  have h₂ := hInf_lip p (C.map (rat p)) (fun v => (p : ℝ≥0) ^ e • y v) z (rat p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ near)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * nrm S.toIntGrading.w + (1 + √M.mass)) fun v hv => by
    rw [smul_box, ← mul_smul, hw v hv, ha]
    refine (dist_box _ _ _ _).trans (add_le_add ?_ (near v hv))
    rw [dist_ray, ← nrm, norm_wHat]
    exact mul_le_mul_of_nonneg_right (abs_sub_wt_le p ω e v) (nrm_nonneg _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (dist_box_right _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem hInf_eq_of_bdd : hInf p (C.map (rat p)) (fun v => w v • S.wh v ⊞₂ y v) (rat p s) =
    deltaStarWeighted C ω • S.wh (rat p (weightStarMap C ω s)) ⊞₂ hInf p (C.map (rat p)) y (rat p s) := by
  choose f g best _ using fun e => exists_best (wt p ω e) (fun v => even_two_mul _) C
  have star := tendsto_star p (fun l => S.wh (rat p l)) (fun l => norm_wHat S _) C ω best s
  have sum := (continuous_box.tendsto (_, hInf p (C.map (rat p)) y (rat p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * nrm S.toIntGrading.w + 2 * (1 + √M.mass)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have Q0 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (dist_level p hS C hy hw s e (best e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← HCone.dist_smul, smul_box, inv_smul_smul₀ Q0, inv_smul_smul₀ Q0, ← mul_smul, dist_comm] at this
  simpa using this

end AbcFoundations.JetTheory.LevelLimit
