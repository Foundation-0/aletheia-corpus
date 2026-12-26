/- Reading edition
Defines a prime-power combination summing weighted scheme generators across coordinates
and proves additivity, Gram formulas, Gaussianity, combination laws, distance bounds and
agreement with tensor schemes.
-/

module
public import P.CoordinateModels.W.WindowSchemeGeneratorConePart2
public import P.CoordinateModels.G.GaussianSumsMatchedGeneratedPart2
public import P.CoordinateModels.G.GaussianLawsOfFiltrationSumsPart2
import P.CoordinateModels.J.JoinedRaysOfSchemeGeneratorsPart2
import P.Auxiliary.P.PatchWeightsForDyadicScaleSchemesPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
namespace Scheme2
variable (S : Scheme2 D)

def primePowerCombination (γ : ℝ → ℝ≥0) (n : ℕ) : GrowthScaleModels.PrimePowerCombination W n := fun E a =>
  coneSum Finset.univ fun α => coneSum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → SampleDomain → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem comb_eq_sum_lineFamily (γ : ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.primePowerCombination γ n E a = coneSum Finset.univ fun α => S.joinedRays γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem trivial_unit_eq_joinedRays (γ : ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.primePowerCombination γ n (fun _ : Unit => E) a = S.joinedRays γ n (fun j => a ((), j)) E := by
  simp [comb_eq_sum_lineFamily, coneSum]

omit [W.IsDense] [DecidableEq σ] in
private theorem trivial_smul (γ : ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod (p ^ n)) (t : ℝ≥0)
    (a : σ × Fin n → ℝ≥0) :
    S.primePowerCombination γ n E (t • a) = t • S.primePowerCombination γ n E a := by
  rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, smul_box_sum]
  exact finsetBoxSum_congr fun α _ => S.line_family_smul γ t _ (E α)

private theorem trivial_add (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.primePowerCombination γ n E (a + b) = S.primePowerCombination γ n E a ⊞₂ S.primePowerCombination γ n E b := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, ← flat.finsetBoxSum_box (fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _))
    fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _)]
  exact finsetBoxSum_congr fun α _ => S.line_family_add hγ (exists_uniform_multiplier_of_lifts α) _ _

theorem weightedGeneratorSum_single (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.primePowerCombination γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  have u := (nondegenerate_family_iff.1 hE).1
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  rw [comb_eq_sum_lineFamily,
    flat.finsetBoxSum_eq_single (Finset.mem_univ α) (mem α _ (S.line_family_mem_cone hγ (u α) _)) fun β _ hβ => ?_,
    S.line_family_single_support hγ (u α) j fun j' hj' => by simp [hj'], Pi.single_eq_same, one_smul]
  simpa [hβ, Pi.zero_def] using S.line_family_zero γ (E β)

private theorem gram_trivial_eq_sum (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hE : Uniform2 fun ω α => E α ω)
    (a b : σ × Fin n → ℝ≥0) : pairing2 (S.primePowerCombination γ n E a) (S.primePowerCombination γ' n E b) =
      ∑ x, ∑ y, (a x : ℝ) * GrowthScaleModels.blockMinGram σ n (logInner p γ γ') x y * b y := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, -, hLineFamily⟩ := S.exists_common_flat_orthogonal_cone hE
  rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, flat.inner_cone_sum_cone_sum (fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _))
    (fun α _ => mem α _ (S.line_family_mem_cone hγ' (exists_uniform_multiplier_of_lifts α) _))]
  simp only [Fintype.sum_prod_type, GrowthScaleModels.blockMinGram]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : α = β
  · subst e
    rw [S.gram_line_family_line_family hγ hγ' (exists_uniform_multiplier_of_lifts α)]
    simp
  · rw [hLineFamily α β _ _ e (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _) (S.line_family_mem_cone hγ' (exists_uniform_multiplier_of_lifts β) _)]
    simp [e]

private theorem comb_fixedPolar_and_fixed (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    InFixedPolar (S.primePowerCombination γ n E a) ∧ Invariant2 (fun ω α => E α ω) (S.primePowerCombination γ n E a) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.exists_common_flat_orthogonal_cone hE
  exact hN _ (flat.finsetBoxSum_mem fun α _ => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _))

private theorem comb_restrict_of_supported (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.primePowerCombination γ n E a = S.primePowerCombination γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  refine flat.finsetBoxSum_embedding i (fun α => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _)) fun α hα => ?_
  exact (congrArg (S.joinedRays γ n · (E α)) (funext fun j => ha (α, j) hα)).trans (S.line_family_zero γ (E α))

private theorem comb_split_two_lines (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) {α β : σ} (e : α ≠ β)
    (a : σ × Fin n → ℝ≥0) : S.primePowerCombination γ n E a =
      (S.joinedRays γ n (fun j => a (α, j)) (E α) ⊞₂ S.joinedRays γ n (fun j => a (β, j)) (E β)) ⊞₂
      coneSum ((Finset.univ.erase α).erase β) fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  exact flat.finsetBoxSum_split_pair e fun α => mem α _ (S.line_family_mem_cone hγ (exists_uniform_multiplier_of_lifts α) _)

private theorem trivial_update_eq (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, GrowthScaleModels.level2 (fun j => a (α, j)) m ≤ GrowthScaleModels.level2 (fun j => a (β, j)) m) :
    S.primePowerCombination γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.primePowerCombination γ n E a := by
  have two := DigitCombination.nondegenerate_fin_two_iff_pair hE e
  rw [S.comb_split_two_lines hγ (DigitCombination.nondegenerate_update_of_injective hE e u χ) e, S.comb_split_two_lines hγ hE e, Function.update_self,
    Function.update_of_ne e.symm]
  have hu : (fun ω => (u : ZMod (p ^ n)) * E α ω + χ * E β ω) =
      fun ω => (u : ZMod (p ^ n)) * (E α ω + (u⁻¹ : (ZMod (p ^ n))ˣ) * χ * E β ω) := by
    funext ω
    rw [mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hu, S.line_family_unit_invariant hγ _ u (nondegenerate_pair_iff.1 (DigitCombination.nondegenerate_shear2 two _)).1,
    S.line_family_shift_of_bounds hγ _ ha _ _ two]
  congr 1
  exact finsetBoxSum_congr fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem exists_controlled_digit_approx (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, isAdmissibleWeight p (δ α i)) ∧
      ControlledApprox Ξ (S.primePowerCombination γ n E a) (coneSum Finset.univ fun α => weighted_digit_sum_mem D n (δ α) (E α)) := by
  have exists_uniform_multiplier_of_lifts := (nondegenerate_family_iff.1 hE).1
  rcases n with _ | m
  · refine ⟨0, 0, fun _ _ => DigitCombination.zero_weight_admissible, controlled_approx_zero_iff.2 ?_⟩
    rw [comb_eq_sum_lineFamily]
    refine finsetBoxSum_congr fun α _ => ?_
    simp [joinedRays, weighted_digit_sum_mem]
  · have row : ∀ α, ratio_scalar_descends ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => by
      funext ω
      simp [ratio_scalar_descends, Matrix.one_apply]
    have hDigitComp : ∀ α i, digitLinearCombination i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = slotCompression p i ∘ E α := by
      intro α i
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by have := S.hScaledBound8; omega)⟩
      have zero : slotCompression p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [slotCompression]
      have one : slotCompression p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [slotCompression, ZMod.val_one]
      funext ω
      simp [digitLinearCombination, ratio_scalar_descends, Matrix.one_apply, apply_ite (slotCompression p 0), zero, one]
    choose δ weight3 controlled_approx_of_same_point using fun α => S.exists_digit_sum_control_line_family hγ (exists_uniform_multiplier_of_lifts α) fun j => a (α, j)
    have h := chart2 hE 1 isUnit_one δ weight3 (fun α => S.joinedRays γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [row]; exact (S.line_family_symmetric hγ _).eqv.perm_apply_eq_of_fixes_torsion (exists_uniform_multiplier_of_lifts α))
      (fun α => by rw [row]; exact controlled_approx_of_same_point α) (by have := S.hScaledBound8; omega)
    simp only [hDigitComp] at h
    exact ⟨_, δ, weight3, h⟩

theorem comb_matchedGenerated (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    MatchedGenerated (S.primePowerCombination γ n E a) := by
  obtain ⟨Ξ, δ, hδ, controlled_approx_of_same_point⟩ := S.exists_controlled_digit_approx hγ hE a
  have digits := DigitCombination.nondegenerate_digit_family hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) digits
  have sum : (coneSum Finset.univ fun α => weighted_digit_sum_mem D n (δ α) (E α)) =
      coneSum Finset.univ fun q : σ × Fin n => D.digitPartition (δ q.1 q.2) (slotCompression p q.2 ∘ E q.1) := by
    rw [flat.finsetBoxSum_prod fun q => mem _ q (hδ _ _)]
    exact finsetBoxSum_congr fun α _ => flat.finsetBoxSum_range fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)
  rw [sum] at controlled_approx_of_same_point
  rw [MatchedGenerated, controlled_approx_of_same_point.extendedGroupLaw.1, controlled_approx_of_same_point.extendedGroupLaw.2.1]
  exact matchedGenerated_weightedSupportSum D (by have := S.hScaledBound8; omega) digits (fun q => δ q.1 q.2) fun q => hδ _ _

theorem scheme_tensor_admissible (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) :
    GrowthScaleModels.PrimePowerCombinationLaws (S.primePowerCombination γ n) (logInner p γ γ) (logIntegral p γ) lam where
  add E a b hE := S.trivial_add hγ hE a b
  smul E t a _ := S.trivial_smul γ E t a
  gram E a b hE := S.gram_trivial_eq_sum hγ hγ hE a b
  sub E i a hE ha := S.comb_restrict_of_supported hγ hE i ha
  hEquivariant E a g hE := by
    rw [comb_eq_sum_lineFamily, comb_eq_sum_lineFamily, smul_finset_box_sum]
    refine finsetBoxSum_congr fun α _ => ?_
    exact (S.line_family_symmetric hγ _).eqv g _ ((nondegenerate_family_iff.1 hE).1 α)
  shearMatrix E a α β u χ e hu hE ha := S.trivial_update_eq hγ hE a e hu.unit χ ha
  independent_shift E Z f a hE ind ha := by
    have eqv := (S.line_family_symmetric hγ fun j => a ((), j)).eqv
    have bound := (S.line_family_le_smul_partition hγ le fun j => a ((), j)).mono_partition_scale eqv (mul_le_of_le_one_right' ha)
    rw [trivial_unit_eq_joinedRays, trivial_unit_eq_joinedRays]
    exact shift_eq_of_le_partition eqv bound hE ind f
  mod E E' a hE hRenamed := by
    have h := AsympMonotone (S.line_family_symmetric hγ fun j => a ((), j)).eqv
      (app_le_app_iff.1 (S.line_family_le_smul_partition hγ le fun j => a ((), j))) hE hRenamed
    rw [trivial_unit_eq_joinedRays, trivial_unit_eq_joinedRays]
    simpa using h
  independentZeta E Z a hE ind := by
    have hx := S.line_family_mem_cone hγ hE fun j => a ((), j)
    have cone := (S.generator_cone_flat_polar_fixed hE).2
    have h := indep_product_formulas ind (cone _ hx).1 (polar_partitionElement hE.1) (cone _ (hx.box (S.top_mem2 E))).1
      (cone _ hx).2
      (partitionElement_fixedByStabilizer hE.1) (stabilizer_fixed_closed_subcone Z).1.zero (partitionElement_fixedByStabilizer ind.2.1)
    rw [GrowthScaleModels.component2, one_smul, trivial_unit_eq_joinedRays, ← S.gram_line_family_partition hγ hE]
    simp [← (partitionElement_pair_of_indep ind).1] at h
    exact h.2.1
  combination_mem _ _ _ _ := EquivariantModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod E Z a b y y' hE ind hy hy' := by
    obtain ⟨hCombAPolar, fa⟩ := S.comb_fixedPolar_and_fixed hγ hE a
    obtain ⟨nb, fb⟩ := S.comb_fixedPolar_and_fixed hγ hE b
    have hCombSumPolar := S.trivial_add hγ hE a b ▸ (S.comb_fixedPolar_and_fixed hγ hE (a + b)).1
    exact (indep_product_formulas ind hCombAPolar nb hCombSumPolar fa fb hy.2 hy'.2).1
  mean E a hE := (S.comb_fixedPolar_and_fixed hγ hE a).1.mean2
  tail E a A hE := by
    obtain ⟨int, bound⟩ := (S.comb_matchedGenerated hγ hE a).gaussian_moments_and_box 2
    refine (GrowthScaleModels.ElementaryShear.dist_truncate_sq_le_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem exists_comb_of_mem_generator_cone (hγ : isWindowWeight p γ) (hE : Uniform2 fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.primePowerCombination γ n E a := by
  have zero : S.primePowerCombination γ n E 0 = 0 := by simpa using S.trivial_smul γ E 0 0
  induction hx with
  | gen h =>
    obtain ⟨α, j, hj, rfl⟩ := h
    rcases j with _ | k
    · exact ⟨0, by rw [S.generator_zero_level hγ ((nondegenerate_family_iff.1 hE).1 α), zero]⟩
    · exact ⟨Pi.single (α, ⟨k, hj⟩) 1, (S.weightedGeneratorSum_single hγ hE α ⟨k, hj⟩).symm⟩
  | zero => exact ⟨0, zero.symm⟩
  | box _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (S.trivial_add hγ hE a b).symm⟩
  | smul c _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, (S.trivial_smul γ E c a).symm⟩

omit [Fintype σ] in
private theorem blockMinGram_le_level_mul {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    GrowthScaleModels.blockMinGram σ n κ x y ≤ n * κ := by
  have := x.2.isLt
  unfold GrowthScaleModels.blockMinGram
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by omega)) hκ
  · positivity

theorem dist_sq_comb_le (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.primePowerCombination γ n E a) (S.primePowerCombination γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * logDistSq p γ γ' := by
  have hd : 0 ≤ logDistSq p γ γ' := MeasureTheory.integral_nonneg fun μ => sq_nonneg _
  have key : ∀ x y, GrowthScaleModels.blockMinGram σ n (logDistSq p γ γ') x y = GrowthScaleModels.blockMinGram σ n (logInner p γ γ) x y +
      GrowthScaleModels.blockMinGram σ n (logInner p γ' γ') x y - 2 * GrowthScaleModels.blockMinGram σ n (logInner p γ γ') x y := by
    intro x y
    rw [logDistSq_eq hγ.1 hγ'.1]
    unfold GrowthScaleModels.blockMinGram
    split_ifs <;> ring
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, S.gram_trivial_eq_sum hγ hγ hE, S.gram_trivial_eq_sum hγ' hγ' hE,
    S.gram_trivial_eq_sum hγ hγ' hE, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (blockMinGram_le_level_mul hd x y) (a x).coe_nonneg)
    (a y).coe_nonneg
  rw [key] at h
  linarith

private theorem comb_eq_sum_window_generators {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) (𝒥 : CombinationSystem W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : Uniform2 fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = coneSum Finset.univ fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  have hG : ∀ q : σ × Λ × Fin n, w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) ∈ ℒ := fun q =>
    mem q.1 _ (.smul _ (S.cone_generators_stepLevel (isWindowWeight_windowIndicator (hΛ _ q.2.1.2)) q.2.2.2 _))
  have one : ∀ q : σ × Λ × Fin n,
      𝒥.comb E (Pi.single q 1) = S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro q
    rw [𝒥.sub E ⟨fun _ : Unit => q.1, fun _ _ _ => rfl⟩ _ hE fun r hr => ?_]
    · convert h q.2.1 q.2.2 (E q.1) (exists_uniform_multiplier_of_lifts q.1) using 2
      all_goals first
        | rfl
        | funext r
          simp only [Pi.single_apply, Prod.ext_iff]
          exact if_congr ⟨And.right, fun h => ⟨rfl, h⟩⟩ rfl rfl
    · have : r.1 ≠ q.1 := fun e => hr ⟨(), e.symm⟩
      simp [Prod.ext_iff, this]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, w q • Pi.single q 1) =
      coneSum s fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.weighted_sum_smul E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.weightedGeneratorSum_add E _ _ hE, 𝒥.weighted_sum_smul E _ _ hE, one, ih,
        finset_box_sum_insert_of_flat flat hq fun r _ => hG r]
  rw [← part]
  congr 1
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem schemeTensor_eq_window_comb {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) (𝒥 : CombinationSystem W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : Uniform2 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    GrowthScaleModels.schemeTensor 𝒥 E a = S.primePowerCombination (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) n E a := by
  obtain ⟨exists_uniform_multiplier_of_lifts, -⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone hE
  have m : ∀ α (l : Λ) (j : Fin n) (c : ℝ≥0), c • S.G (windowIndicator η l) n (j + 1) (E α) ∈ ℒ :=
    fun α l j c => mem α _ (.smul c (S.cone_generators_stepLevel (isWindowWeight_windowIndicator (hΛ _ l.2)) j.2 _))
  have steps : ∀ α (j : Fin n), S.G (∑ l : Λ, (lo η l).toNNReal • windowIndicator η l) n (j + 1) (E α) =
      coneSum Finset.univ fun l : Λ => (lo η l).toNNReal • S.G (windowIndicator η l) n (j + 1) (E α) := by
    intro α j
    rw [S.generator_finset_sum (fun l _ => (isWindowWeight_windowIndicator (hΛ _ l.2)).smul _) j.2 (exists_uniform_multiplier_of_lifts α)]
    exact finsetBoxSum_congr fun l _ => S.generator_smul_weight (isWindowWeight_windowIndicator (hΛ _ l.2)) _ j.2 (exists_uniform_multiplier_of_lifts α)
  rw [← Finset.sum_coe_sort Λ, GrowthScaleModels.schemeTensor, S.comb_eq_sum_window_generators hΛ 𝒥 h hE, comb_eq_sum_lineFamily,
    flat.finsetBoxSum_prod fun q => m _ _ _ _]
  refine finsetBoxSum_congr fun α _ => ?_
  rw [flat.finsetBoxSum_prod fun q => m _ _ _ _, joinedRays, flat.cone_sum_comm fun l _ j _ => m _ _ _ _]
  refine finsetBoxSum_congr fun j _ => ?_
  rw [steps, smul_box_sum]
  exact finsetBoxSum_congr fun l _ => mul_smul _ _ _

end Scheme2
end AuxiliaryTheory.CoordinateModels
