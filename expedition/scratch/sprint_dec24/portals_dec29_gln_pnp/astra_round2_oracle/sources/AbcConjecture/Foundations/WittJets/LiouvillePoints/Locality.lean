module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses
import AbcConjecture.Foundations.Heights.AlmostIsometry.Estimate
import AbcConjecture.Foundations.WittJets.LiouvillePoints.InterlacingWeights.IteratedInterlacing
import AbcConjecture.Foundations.WittJets.LiouvillePoints.InterlacingWeights.Weights

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights
open OrderLadder

theorem interlace_orderClassWeight {n : ℕ} (o : Fin n) (i : ℕ) : Interlace (orderClassWeight o (i + 1)) (orderClassWeight o i) := by
  have up : ∀ l, lev (orderClassWeight o (i + 1)) l ≤ lev (orderClassWeight o i) l + 1 := fun l => by
    rw [orderClassWeight_succ, lev_add, lev_sing]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [orderClassWeight_succ, lev_add]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := lev_succ (orderClassWeight o i) ⟨l, by omega⟩
      rw [orderClassWeight, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [lev_orderClassWeight_of_lt o _ (by omega)]
      exact zero_le

theorem lev_sing_mono {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : lev (sing o t) l ≤ lev (sing o t') l := by
  rw [lev_sing, lev_sing]
  split_ifs
  exacts [h, le_rfl]

namespace LimData
open Regime
variable {R : Regime} (W : LimData R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem ζo_smul {X z} (h : R.HasSize X z) (s t : ℝ≥0) : W.ζo o (s * t) X = s • W.ζo o t X := by
  rw [ζo, ζo, ← W.K_smul (Fam.of_config h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [sing]

theorem nrm_ζo_sq {X z} (h : R.HasSize X z) (t : ℝ≥0) : nrm (W.ζo o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [BoxCone.nrm_sq, ζo, W.inner_cone_cone (Fam.of_config h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, sum_sing_mul, min_self]
  ring

theorem nrm_ζo_le {X z} (h : R.HasSize X z) (t : ℝ≥0) : nrm (W.ζo o t X) ≤ t * √W.z2 := by
  have hκ := W.κ_pos.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.nrm_ζo_sq h, mul_pow, Real.sq_sqrt (by unfold z2; positivity), z2]
  gcongr

theorem ζo_mem {Z : σ → IntVariableSeq} (h : Fam R Z) (t : ℝ≥0) (α : σ) : W.ζo o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.K_single h α (sing o t)⟩

theorem K_split [DecidableEq σ] {Z : σ → IntVariableSeq} (h : Fam R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = sing o t j) :
    W.K Z a = W.ζo o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      ip (W.ζo o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then sing o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [ζo, ← W.K_single h α (sing o t), ← W.K_add h, ← split, W.inner_cone_cone h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem dist_endWt {X Y : IntVariableSeq} {x y} (h : R.Config ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (endWt (orderClassWeight o) r)) (W.ζo o r X) ≤ (o : ℕ) * √W.z2 := by
  have hF := Fam.of_config h
  have hζ : W.ζo o r X = W.K ![X, Y] fun p => sing o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.K_single hF 0 (sing o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [sing]
  have hκ := W.κ_pos.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_K_sq hF, mul_pow, Real.sq_sqrt (by unfold z2; positivity)]
  simp only [endWt, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => sum_orderClassWeight_sub_sing_le o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, z2]
  ring

theorem dist_nu_shear_le_of_config {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.Ladder 𝔭 𝔖 r z)
    {Z Y : IntVariableSeq} (h : R.Config ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζo o r Z)) (W.ν 𝔭 (W.ζo o r (Z + (𝔭.mult ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.z2 := by
  obtain ⟨h', e⟩ := ν_endWt (interlace_orderClassWeight o) h𝔭 hc hr hl h
  have d := (W.ν_lip 𝔭 _ _ h𝔭).trans (W.dist_endWt (o := o) h r)
  have d' := (W.ν_lip 𝔭 _ _ h𝔭).trans (W.dist_endWt (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζo o r Z)) (W.ν 𝔭 (W.ζo o r (Z + (𝔭.mult ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (endWt (orderClassWeight o) r)))]

theorem dist_nu_shear_ord {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z} (hl : W.Ladder 𝔭 𝔖 r z) {Z Y : IntVariableSeq}
    (hZ : R.HasSize Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Below Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζo o r Z)) (W.ν 𝔭 (W.ζo o r (Z + (𝔭.mult ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.z2 := by
  have small : R.Below ((𝔭.mult ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine ShearWords.below_smul hb _ ?_
    filter_upwards [ShearWords.pow_mul_exp_le hl r le_rfl, ShearDivision.eventually_J_pos] with i h hJ
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (ShearWords.mult_nonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJ.le
  have hZ' : R.HasSize (Z + (𝔭.mult ^ r) • Y) (z 0) :=
    (hasSize_nearlyIndependent_add_small hZ (fun _ => hY) (nInd_unit (hZ.1 ()) hY hi) (fun i y => (𝔭.mult ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.ζo_smul hZ, W.ζo_smul hZ', BoxCone.zero_smul', BoxCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZ.1 (), hY]
  obtain ⟨T, hT, hind⟩ := fresh l (hl.1 r le_rfl).2
  have hTi := nInd_of_indepFun (R := R) (hT.1 ()) l hind
  obtain ⟨hT', hTi'⟩ := hasSize_nearlyIndependent_add_small hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.Config ![Z, T + Y] ![z 0, z r] :=
    config_pair_swap hZ hT' (hTi'.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.Config ![Z + (𝔭.mult ^ r) • Y, T] ![z 0, z r] :=
    config_pair_swap hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.mult ^ r) i * x 1)
  have d₁ := W.dist_nu_shear_le_of_config (o := o) h𝔭 hc hr hl c₁
  have d₂ := W.dist_nu_shear_le_of_config (o := o) h𝔭 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζo o r Z)) (W.ν 𝔭 (W.ζo o r (Z + (𝔭.mult ^ r) • Y)))
    (W.ν 𝔭 (W.ζo o r (Z + (𝔭.mult ^ r) • Y + (𝔭.mult ^ r) • T)))]

theorem dist_ν_update [DecidableEq σ] {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {Z : σ → IntVariableSeq} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : IntVariableSeq} (h : R.Config Z z) (h' : R.Config (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = sing o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.ζo o t (Z α))) (W.ν 𝔭 (W.ζo o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * nrm (W.K Z a) + 4 * δ ^ 2 := by
  have hF := Fam.of_config h
  have hF' := Fam.of_config h'
  set rest : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with hrest
  have same : W.K (Function.update Z α Z') rest = W.K Z rest := W.K_congr hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.K_split hF a α ha
  obtain ⟨e', p'⟩ := W.K_split hF' a α ha
  rw [← hrest] at e p
  rw [← hrest, same, Function.update_self] at e' p'
  have hcd : W.cd 𝔭 (W.K Z rest) (W.ζo o t (Z α)) = 0 := hc Z z h hz _ (W.ζo_mem hF t α) _ ⟨rest, rfl⟩
  have h4 := AlmostIsometry.dist_nu_box_sq_of_le W h𝔭 (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : nrm (W.K Z rest) ≤ nrm (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [BoxCone.nrm_sq (W.K Z a), e, BoxCone.norm_box, p, ← BoxCone.nrm_sq, ← BoxCone.nrm_sq]
    linarith [sq_nonneg (nrm (W.ζo o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end LimData
end AbcFoundations.Heights
