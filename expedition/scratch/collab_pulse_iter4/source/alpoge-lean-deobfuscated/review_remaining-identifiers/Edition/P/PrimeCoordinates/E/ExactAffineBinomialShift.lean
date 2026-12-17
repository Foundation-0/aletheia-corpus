/- Reading edition
Combines generic fiber distance bounds with vanishing error dimensions to prove an exact
binomial filtration shift when the grading spacing is a reciprocal prime power.
-/

module
public import P.PrimeCoordinates.A.AffineBinomialShiftErrorBound
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.F.FirstMomentIntegralFormula

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dist_translate_one (x : M.F) : dist (x.translate2 1) x = √M.mass2 := by
  have h := dist_sq_eq_norm_sq_sub_inner (x.translate2 1) x
  rw [← inner_self, ← inner_self, Filtration2.inner_translate_left, Filtration2.inner_translate_right, Filtration2.inner_translate_left,
      Filtration2.degree_translate] at h
  rw [← Real.sqrt_sq dist_nonneg, h, FiniteRankModel.lattice_unitDim_eq]
  congr 1
  ring

theorem eventually_dist_normalize_trunc_le (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (normalizeTrunc R z) z ≤ √M.mass2 + 1 := by
  filter_upwards [(Filtration2.tendsto_dist_truncate z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (normalizeTrunc R z) (z.truncate2 R) ≤ √M.mass2 := by
    rw [normalizeTrunc, dist_comm]
    exact (Filtration2.dist_discretize_le one_pos (z.truncate2 R)).trans_eq (one_mul _)
  linarith [dist_triangle (normalizeTrunc R z) (z.truncate2 R) z, dist_comm z (z.truncate2 R)]

theorem half_norm_sq_sub_le_of_dist_bounds {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (norm2 x ^ 2 - norm2 y ^ 2) / 2 ≤ 4 * c * (norm2 z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ norm2 w := fun w => dist_nonneg
  have hx' : norm2 x ≤ norm2 z + c := by unfold norm2; linarith [dist_triangle x z 0]
  have hy' : norm2 z - 3 * c ≤ norm2 y := by unfold norm2; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (norm2 z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (norm2 y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem M)

theorem dim_upperTail_inf_lower_le {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    size2 (S.G.upperTail H ⊓ S.Lower θ H) ≤ size2 (S.L₀.step (H * S.h)) - size2 (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, Lower]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := dim_sup_add_dim_inf (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, dim_bot] at hm
  linarith [dim_strictMono.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem eventually_dim_errorSubspace_le (hh : 0 < S.h) (ha : ∀ a, S.L₀.extendedGroupLaw {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → size2 (errorSubspace S.G (S.Lower θ) N) ≤ ε := by
  have hEpsThirdPos : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((Filtration2.tendsto_val_step_atTop S.L₀).eventually (gt_mem_nhds hEpsThirdPos)).and
    ((Filtration2.tendsto_val_step_atTop S.L').eventually (gt_mem_nhds hEpsThirdPos))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have hNLeNMulH : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (size2 (S.L₀.step (i * S.h)) - size2 (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (size2 (S.L₀.step (i * S.h)) - size2 (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (Filtration2.continuousAt_val_step_of_no_atom S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds hEpsThirdPos)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, size2 (S.G.upperTail i ⊓ S.Lower θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.dim_upperTail_inf_lower_le hθ₀ i
  have h₁ : size2 (S.G.upperTail N) ≤ size2 (S.L₀.step n) := by
    rw [S.ge]; exact dim_strictMono.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : size2 (S.G.lowerTail (-N)) ≤ size2 (S.L'.step n) := by
    rw [S.lt]; exact dim_strictMono.monotone (S.L'.anti (by push_cast; linarith))
  change size2 (S.L₀.step n) < ε / 3 at hn₀
  change size2 (S.L'.step n) < ε / 3 at hn'
  linarith [dim_errorSubspace_le S.G (Lower := S.Lower θ) (T := N)]

variable [Infinite K]

def GenericFiberDistBound (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : ThreePointData M, dist (T.exists_geometric_base_change.supportFiltration.eval2 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem eventually_half_norm_sq_loss_le (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.GenericFiberDistBound v Λ → ∀ᶠ R in atTop,
    (norm2 (S.component2 hΛ R).x₁ ^ 2 - norm2 ((S.component2 hΛ R).exists_geometric_base_change.supportFiltration.eval2 v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.mass2 := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.mass2 + 1) * (norm2 S.L₁ + 2 * (2 * √M.mass2 + 1)), fun Λ hΛ hLambdaLower hfix => ?_⟩
  filter_upwards [eventually_dist_normalize_trunc_le (Λ • S.L₀), eventually_dist_normalize_trunc_le (Λ • S.L₁),
    eventually_dist_normalize_trunc_le ((Λ • S.L').translate2 1)] with R h₀ h₁ h'
  have hf := hfix (S.component2 hΛ R)
  have e₀ : (S.component2 hΛ R).x₀ = normalizeTrunc R (Λ • S.L₀) := rfl
  have e₁ : (S.component2 hΛ R).x₁ = normalizeTrunc R (Λ • S.L₁) := rfl
  have e' : (S.component2 hΛ R).x' = normalizeTrunc R ((Λ • S.L').translate2 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (normalizeTrunc R ((Λ • S.L').translate2 1)) ((Λ • S.L').translate2 1) (Λ • S.L')
  have ha := dist_translate_one (Λ • S.L')
  have hx : dist (S.component2 hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.mass2 + 1 := by rw [e₁]; linarith
  have hy : dist ((S.component2 hΛ R).exists_geometric_base_change.supportFiltration.eval2 v) (Λ • S.L₁) ≤ 3 * (2 * √M.mass2 + 1) := by linarith
  have hOneLeLambda : (1 : ℝ) ≤ Λ := by exact_mod_cast hLambdaLower
  refine (half_norm_sq_sub_le_of_dist_bounds hx hy).trans ?_
  rw [normOf_smul]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.mass2 + 1))) (sub_nonneg.2 hOneLeLambda),
    (dist_nonneg : 0 ≤ norm2 S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem rel_binomial_image_le_dim_error {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (hWitness : v ≠ 0) (hfix : ∀ e, S.GenericFiberDistBound v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ size2 (errorSubspace S.G (S.Lower (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.eventually_half_norm_sq_loss_le v
  obtain ⟨J, hNLtPPowJ⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        size2 (errorSubspace S.G (S.Lower (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have hKLeScaledK : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.rel_binomial_map_le_norm_defect p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) hNLtPPowJ rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) hWitness
    have hRZeroApplied := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right hRZeroApplied (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have hMLtPPowM : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left hMLtPPowM hε]
  linarith [key m]

theorem localPairScore {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.extendedGroupLaw {a} = 0) {v : K × K} (hWitness : v ≠ 0)
    (hfix : ∀ e, S.GenericFiberDistBound v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hInvPPowPos : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using hInvPPowPos 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine ValuedLattice.le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.eventually_dim_errorSubspace_le hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using hInvPPowPos a⟩
  have hStepLeftComp := (Filtration2.tendsto_val_step_left S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (hStepLeftComp.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have hStepAux12 : size2 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < size2 (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have hStepLeShiftedStep : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [hInvPPowPos a])
  have hShiftedStepRelEq : ValuedLattice.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      size2 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - size2 (S.L₁.step (β - n * S.h)) := by
    rw [ValuedLattice.rel_eq_val_sup_sub, sup_eq_left.2 hStepLeShiftedStep]
    rfl
  have hSubmoduleRel := ValuedLattice.rel_triangle (((S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.rel_binomial_image_le_dim_error p hh hWitness hfix n a β N, ha₁ (hInvPPowPos a).le]

end AffineWeightedSystem
end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
