/- Reading edition
Establishes entrywise bounds for block and scaled rational matrices and computes rational
volumes of block sums under column-concatenated matrices, including vanishing on
coordinate projections and a multiplicativity formula.
-/

module

public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

private theorem arithmeticAction_reindex (e : ι ≃ κ) (y : ι → A.M.W) :
    act2 A.M.W (equivMatrix ℚ e) y = fun k => y (e.symm k) := by
  funext k
  rw [arithmeticAction_apply, Finset.sum_eq_single (e.symm k)
    (fun i _ h => by simp [equivMatrix, Equiv.apply_eq_iff_eq_symm_apply, h]) (by simp)]
  simp [equivMatrix]

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  refine SubmoduleModel.Sub.mem_map2.trans ⟨?_, fun h => ⟨_, h, by rw [arithmeticAction_reindex]; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [arithmeticAction_reindex] using hy
theorem mem_sigmaTensor_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 :=
  LocalModels.mem_sigmaTensor_iff U x
omit [Fintype ι] [Fintype ι'] in
theorem sum_elim_restrict_eq {W : Type} (x : ι ⊕ ι' → W) :
    Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | i) <;> rfl
abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := perm_matrix (Equiv.sumComm ι ι') X

theorem swap_directSum (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (blockSum2 S S') = blockSum2 S' S := by
  ext x
  simp only [swap, mem_reindex, mem_prod2]
  exact and_comm
theorem swap_directSum_inf_kernel (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥) =
      blockSum2 S' S ⊓ SubmoduleModel.Sub.comap2 (fromCols t' t) ⊥ := by
  ext x
  simp only [swap, mem_reindex, val_inf, Submodule.mem_inf, mem_prod2, mem_comap2, val_bot2,
    Submodule.mem_bot, arithmeticAction_fromCols]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨h₂, h₁⟩, by rwa [add_comm]⟩
theorem generated_inf_kernel {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℚ) :
    A.Generated (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
  generated_inf hS (generated_comap t generated_bot)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem entriesBoundedBy_fromBlocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ}
    {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : entriesBoundedBy a N) (hb : entriesBoundedBy b N) (hc : entriesBoundedBy c N) (he : entriesBoundedBy e N) :
    entriesBoundedBy (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
theorem entriesBoundedBy_zero : entriesBoundedBy (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
theorem entriesBoundedBy_one [DecidableEq ι] : entriesBoundedBy (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
theorem entriesBoundedBy_smul {g : Matrix κ ι ℚ} {N : ℝ} (hg : entriesBoundedBy g N) (x : ℚ) :
    entriesBoundedBy (x • g) (|(x : ℝ)| * N) := fun k i => by
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
theorem entries_bounded_by_mono {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : entriesBoundedBy g N) (h : N ≤ N') : entriesBoundedBy g N' :=
  fun k i => (hg k i).trans h
theorem exists_rat_entry_bound {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : entriesBoundedBy g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ entriesBoundedBy g x := by
  obtain ⟨q, hq, hQLt⟩ := exists_rat_btwn hN
  by_cases hNonzero : Nonempty (κ × ι)
  · obtain ⟨p, -, hp⟩ := Finset.univ.exists_max_image (fun p : κ × ι => |g p.1 p.2|)
      (Finset.univ_nonempty_iff.2 hNonzero)
    refine ⟨max q |g p.1 p.2|, lt_max_of_lt_left (by exact_mod_cast hq), ?_, fun k i => ?_⟩
    · push_cast
      exact max_le hQLt.le (hg p.1 p.2)
    · push_cast
      exact le_max_of_le_right (by exact_mod_cast hp (k, i) (Finset.mem_univ _))
  · exact ⟨q, by exact_mod_cast hq, hQLt.le, fun k i => (hNonzero ⟨(k, i)⟩).elim⟩
theorem mul_log_two_le_sizeLogCost (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sizeLogCost]
  unfold sizeLogCost
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
theorem rowLogCost_le_sizeLogCost (g : Matrix ι ι ℤ) : logRowSupport g ≤ sizeLogCost (Fintype.card ι) := by
  unfold logRowSupport sizeLogCost
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (2 * Fintype.card ι)) fun k _ => ?_).trans
    (by rw [Finset.card_univ, nsmul_eq_mul])
  have h₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h₂ : ∀ s : Finset ι, (1 + s.card : ℝ) ≤ 2 * Fintype.card ι := fun s => by
    have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
    linarith
  exact Real.log_le_log (by positivity) (h₂ _)
theorem log_cleared_size_le_log_denominator {g : Matrix κ ι ℚ} (hg : entriesBoundedBy g 1) :
    Real.log (matrixHeight (clearDenominators g)) ≤ Real.log (denominatorProduct g) := by
  have hle : matrixHeight (clearDenominators g) ≤ denominatorProduct g := Finset.sup_le fun p _ => by
    have e : ((clearDenominators g p.1 p.2 : ℤ) : ℝ) = denominatorProduct g * g p.1 p.2 := by
      exact_mod_cast congrFun (congrFun (intMatrixCast_clearDenominators g) p.1) p.2
    have : (((clearDenominators g p.1 p.2).natAbs : ℕ) : ℝ) ≤ denominatorProduct g := by
      rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (matrixHeight (clearDenominators g)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle)
variable (d : DegreeTheory A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem rationalVolume_le_sizeLogCost [DecidableEq ι] (hS : A.Generated S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : entriesBoundedBy g 1) :
    d.rationalVolume S g ≤ sizeLogCost (Fintype.card ι) := by
  have hc : (denominatorProduct g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (denominatorProduct_pos g).ne'
  have hu := intMatrixCast_clearDenominators g
  have hK : S ⊓ SubmoduleModel.Sub.comap2 g ⊥ = ⊥ := eq_bot_iff.2 fun x hx => by
    have h := congrArg (act2 A.M.W s) ((Submodule.mem_bot ℚ).1 (mem_comap2.1 hx.2))
    rw [arithmeticAction_comp_apply, hs, arithmeticAction_one_apply, map_zero] at h
    exact (Submodule.mem_bot ℚ).2 h
  have hinj : Function.Injective (clearDenominators g).mulVec := fun v w hvw => by
    have h₀ : (clearDenominators g).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h₁ : intMatrixCast ℚ (clearDenominators g) *ᵥ (Int.cast ∘ (v - w)) = 0 := funext fun k => by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (clearDenominators g) (v - w) k
      rw [h₀, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [hu, Matrix.smul_mulVec, smul_eq_zero_iff_right hc] at h₁
    have h₂ := congrArg (s *ᵥ ·) h₁
    simp only [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.mulVec_zero] at h₂
    funext i
    simpa [sub_eq_zero] using congrFun h₂ i
  have hInjectiveBound := d.commutant_bound_of_pow_sub (clearDenominators g) S hS hinj
  have hlg := FiniteRankModel.dim_eq_map_add_ker g S
  rw [hK, FiniteRankModel.dim_bot, add_zero] at hlg
  have hScaledGBound := mul_le_mul_of_nonneg_left (log_cleared_size_le_log_denominator hg) (FiniteRankModel.dim_nonneg S)
  have hrows := rowLogCost_le_sizeLogCost (clearDenominators g)
  rw [DegreeTheory.rationalVolume, DegreeTheory.volume3, ArithmeticModel.infKer, ArithmeticModel.mapIntMatrix, hu, comap_smul_of_isUnit hc.isUnit, hK,
    d.deg_bot, map_smul_of_isUnit hc.isUnit, ← hlg]
  rw [ArithmeticModel.mapIntMatrix, hu, map_smul_of_isUnit hc.isUnit] at hInjectiveBound
  linarith
private theorem intMatrixCast_fromCols2 [DecidableEq ι] :
    intMatrixCast ℚ (projLeft ι ι') = fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ) := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h
      simp [projLeft]
    · simp [projLeft, Matrix.one_apply, h, Ne.symm h]
  · simp [projLeft]
private theorem arithmeticAction_inr (y : ι' → A.M.W) :
    act2 A.M.W (intMatrixCast ℚ (inclRight ι ι')) y = Sum.elim (0 : ι → A.M.W) y := by
  funext j
  rcases j with i | k
  · simp [arithmeticAction_apply, inclRight]
  · rw [arithmeticAction_apply, Finset.sum_eq_single k (fun k' _ h => by simp [inclRight, Ne.symm h]) (by simp)]
    simp [inclRight]
theorem height_fst_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) :
    d.rationalVolume X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤
      sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  have hk : ArithmeticModel.infKer (projLeft ι ι') X = blockSum2 ⊥ (ArithmeticModel.flat X) := by
    ext x
    simp only [ArithmeticModel.infKer, ArithmeticModel.flat, intMatrixCast_fromCols2, val_inf, Submodule.mem_inf, mem_comap2, mem_prod2,
      val_bot2, Submodule.mem_bot, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero, arithmeticAction_inr]
    constructor
    · rintro ⟨hx, h₀⟩
      exact ⟨h₀, by rwa [← h₀, sum_elim_restrict_eq]⟩
    · rintro ⟨h₀, hx⟩
      rw [← h₀, sum_elim_restrict_eq] at hx
      exact ⟨hx, h₀⟩
  have hCut := d.cut X hX
  have h₂ := mul_log_two_le_sizeLogCost (Fintype.card (ι ⊕ ι'))
  rw [Fintype.card_sum] at hCut h₂
  rw [← intMatrixCast_fromCols2, d.rationalVolume_intMatrixCast hX, DegreeTheory.volume3, hk, d.blockSum _ _ generated_bot (generated_comap _ hX),
    d.deg_bot]
  have hs : ArithmeticModel.mapIntMatrix (projLeft ι ι') X = ArithmeticModel.sharp_inequalities_and_all_degrees X := rfl
  rw [hs]
  push_cast at hCut h₂
  linarith
theorem rationalVolume_swap_fromCols {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.rationalVolume (swap X) (fromCols t' t) = d.rationalVolume X (fromCols t t') := by
  have h : (fromCols t t').submatrix (Equiv.refl κ).symm (Equiv.sumComm ι ι').symm =
      fromCols t' t := by
    ext k (j | j) <;> rfl
  rw [← h]
  exact d.rationalVolume_reindex _ _ hX _
theorem rationalVolume_rightProjection_le [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) :
    d.rationalVolume X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤
      sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  rw [← rationalVolume_swap_fromCols d hX, Nat.add_comm]
  exact height_fst_le d (generated_map _ hX)

theorem rationalVolume_fromCols_of_map_le2 [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.rationalVolume (blockSum2 S S') (fromCols t t') = d.rationalVolume S' t' -
      d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥)
        (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← rationalVolume_swap_fromCols d (generated_direct_sum hS hS'), swap_directSum, d.rationalVolume_fromCols_of_map_le hS' hS t' t h, ← swap_directSum_inf_kernel,
    rationalVolume_swap_fromCols d (generated_inf_kernel (generated_direct_sum hS hS') _)]
private theorem rationalVolume_blockSum_zero_left (hS : A.Generated S) (hS' : A.Generated S') (t' : Matrix κ ι' ℚ) :
    d.rationalVolume (blockSum2 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rationalVolume S' t' := by
  have h := d.rationalVolume_blockDiagonal hS hS' (0 : Matrix Empty ι ℚ) t'
  rw [d.rationalVolume_eq_zero_of_map_bot hS (map_zero2 S), zero_add] at h
  rw [← h]
  refine Eq.trans ?_ (d.rationalVolume_reindex (Equiv.refl _) (Equiv.emptySum Empty κ) (generated_direct_sum hS hS') _)
  congr 1
  · ext x
    rw [mem_reindex]
    rfl
theorem rationalVolume_directSum_snd [DecidableEq ι'] (hS : A.Generated S) (hS' : A.Generated S') :
    d.rationalVolume (blockSum2 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  rw [rationalVolume_blockSum_zero_left d hS hS', d.rationalVolume_one hS']
theorem rationalVolume_directSum_fst [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') :
    d.rationalVolume (blockSum2 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← rationalVolume_swap_fromCols d (generated_direct_sum hS hS'), swap_directSum, rationalVolume_blockSum_zero_left d hS' hS, d.rationalVolume_one hS]
theorem rationalVolume_mul_of_fixed_kernel [DecidableEq ι] (hS : A.Generated S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ SubmoduleModel.Sub.comap2 (p * g) ⊥ ≤ SubmoduleModel.Sub.comap2 (g - 1) ⊥) :
    d.rationalVolume S (p * g) = d.rationalVolume S g + d.rationalVolume (S.map g : A.M.Sub ι) p := by
  have hK := generated_inf_kernel hS (p * g)
  have := d.rationalVolume_mul_add_kernel hS p g
  rwa [d.rationalVolume_congr_on hK h, d.rationalVolume_one hK, add_zero] at this
theorem rationalVolume_fromCols_zero_left (hS : A.Generated S) (hS' : A.Generated S') (t' : Matrix κ ι' ℚ) :
    d.rationalVolume (blockSum2 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rationalVolume S' t' :=
  rationalVolume_blockSum_zero_left d hS hS' t'
theorem rationalVolume_fromRows_zero_bottom (hS : A.Generated S) (t : Matrix κ ι ℚ) :
    d.rationalVolume S (fromRows t (0 : Matrix κ' ι ℚ)) = d.rationalVolume S t := by
  have h := d.rationalVolume_blockDiagonal hS (generated_bot (ι := Empty)) t (0 : Matrix κ' Empty ℚ)
  rw [d.rationalVolume_eq_zero_of_map_bot generated_bot (map_bot2 _), add_zero] at h
  rw [← h, ← d.rationalVolume_reindex (Equiv.sumEmpty ι Empty).symm (Equiv.refl _) hS]
  congr 1
  · ext x
    have h₀ : (fun k : Empty => x (.inr k)) ∈ (⊥ : A.M.Sub Empty).1 :=
      (Submodule.mem_bot ℚ).2 (funext fun k => k.elim)
    rw [mem_reindex, mem_prod2]
    exact (and_iff_left h₀).symm
  · ext (k | k) (j | j) <;> first | exact j.elim | simp
end DegreeEstimates2
end AuxiliaryTheory
