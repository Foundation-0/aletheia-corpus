/- Reading edition
Bounds matrix volumes using entry sizes, logarithmic row supports and image dimensions,
and derives a degree inequality for joins and meets.
-/

module
public import P.Auxiliary.L.LocalDefectsAndMatrixVolumeIdentities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace MatrixAndDegreeTheory
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem row_log_cost_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    logRowSupport (fromRows g g') = logRowSupport g + logRowSupport g' := by
  rw [logRowSupport, Fintype.sum_sum_type]
  rfl

theorem rowLogCost_le_sizeLogCost {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    logRowSupport g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold logRowSupport
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem mul_log_le_size_log_cost {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ sizeLogCost m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [sizeLogCost]
  · unfold sizeLogCost
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem mul_log_two_le_size_log_cost (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [sizeLogCost]
  · exact mul_log_le_size_log_cost two_pos (by norm_cast; omega)

theorem log_entry_size_le_log_bound {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (matrixHeight g) ≤ Real.log q := by
  rcases (matrixHeight g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : ArithmeticModel} (d : DegreeTheory A) {S S' : A.M.Sub ι}

theorem volume_le_of_scalar_left_inverse [DecidableEq ι] (hS : A.Generated S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.volume3 S g ≤ FiniteRankModel.size2 S * Real.log q + logRowSupport g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have hKernelEq : infKer g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← kernel_kernel_mul s g S, hs, int_kernel_eq_inf_ker_of_smul hc' (t := 1) (by rw [MatrixAndDegreeTheory.intMatrixCast_smul, MatrixAndDegreeTheory.intMatrixCast_one]) S,
      SubmoduleModel.Sub.comap_one, inf_bot_eq]
    exact bot_inf_eq _
  unfold DegreeTheory.volume3
  rw [hKernelEq, deg_bot]
  linarith [d.commutant_bound_of_pow_sub g S hS hinj, mul_le_mul_of_nonneg_left (log_entry_size_le_log_bound hq) (FiniteRankModel.dim_nonneg S)]

theorem volume_block_map_le_card_log_two {X : A.M.Sub (ι ⊕ κ)} (hX : A.Generated X) :
    d.volume3 X (projLeft ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold DegreeTheory.volume3
  rw [kernel_fst_eq_bot_sum_flat, d.blockSum _ _ (SubmoduleModel.Generated.bot ι) (generated_comap _ hX), deg_bot, zero_add]
  linarith [d.cut X hX]

theorem volume_scaled_inclusion (hS : A.Generated S) {q : ℤ} (hq : q ≠ 0) :
    d.volume3 S (q • inclRight κ ι) = FiniteRankModel.size2 S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (inclRight κ ι)ᵀ * inclRight κ ι = 1 := by
    ext i j
    simp [inclRight, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [height_smul_origin_fixed d hS hq, volume_eq_add_of_split d hsplit, image_inr_eq_bot_sum, d.blockSum _ _ (SubmoduleModel.Generated.bot κ) hS, deg_bot]
  simp [blockSum2, FiniteRankModel.dim_sum, FiniteRankModel.dim_bot]

theorem volume_le_image_dim_log_add_cost (hS : A.Generated S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.volume3 S t ≤ FiniteRankModel.size2 (mapIntMatrix t S) * Real.log q + 2 * sizeLogCost (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := volume_mul_add_volume_kernel d hS (projLeft κ ι) g
  rw [show projLeft κ ι * g = t by ext k i; simp [g, projLeft, Matrix.mul_apply]] at hmul
  have hKernelEq : d.volume3 (infKer t S) g = FiniteRankModel.size2 (infKer t S) * Real.log q := by
    rw [volume_eval_scale d (t' := (q : ℤ) • inclRight κ ι), volume_scaled_inclusion d (generated_inf_ker t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (SubmoduleModel.Sub.mem_bot2.1 (SubmoduleModel.Sub.mem_inf2.1 hx).2)
      refine SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.Sub.mem_bot2.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, arithmeticAction_apply, inclRight, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S)
  have hrows := rowLogCost_le_sizeLogCost (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have hRowBound := volume_block_map_le_card_log_two d (generated_map (intMatrixCast ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows hRowBound
  linarith [volume_le_of_scalar_left_inverse d hS hq' hs hg, mul_log_two_le_size_log_cost (Fintype.card ι + Fintype.card κ),
    mul_log_le_size_log_cost (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem sup_left [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') :
    d.deg S + d.deg S' + A.tau2 (fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.Generated (blockSum2 S S') := SubmoduleModel.Generated.blockSum hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have hSU : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, hSU] using congrArg (s *ᵥ ·) h
  have hpu : projLeft ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, projLeft, Matrix.mul_apply]
  have hCommutantBound := d.commutant_bound_of_pow_sub u _ hX hinj
  rw [tau_zero_of_left_inverse hSU, d.blockSum _ _ hS hS'] at hCommutantBound
  have hsup := mul_le_mul_of_nonneg_left (log_entry_size_le_log_bound (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (FiniteRankModel.dim_nonneg (blockSum2 S S'))
  have hrows := rowLogCost_le_sizeLogCost (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have hCut := d.cut _ (generated_map (intMatrixCast ℚ u) hX)
  have hTauProjLeft := tau_mul_add_tau_kernel d hX (projLeft ι ι) u
  rw [hpu, tau_zero_of_left_inverse hSU, tau_zero_of_left_inverse hSU, add_zero, add_zero] at hTauProjLeft
  have hImageEqSup : sharp_inequalities_and_all_degrees (mapIntMatrix u (blockSum2 S S')) = S ⊔ S' := by
    unfold sharp_inequalities_and_all_degrees mapIntMatrix blockSum2
    rw [SubmoduleModel.Sub.map_map2, ← MatrixAndDegreeTheory.intMatrixCast_mul, hpu, MatrixAndDegreeTheory.intMatrixCast_fromCols, MatrixAndDegreeTheory.intMatrixCast_one, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2]
  have hact : ∀ x, act2 A.M.W (intMatrixCast ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, arithmeticAction_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hFlatEqInf : flat (mapIntMatrix u (blockSum2 S S')) = S ⊓ S' := by
    refine SubmoduleModel.Sub.ext2 fun y => ?_
    simp only [flat, mapIntMatrix, blockSum2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_prod2,
      arithmeticAction_sndInclusion, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, hImageEqSup, hFlatEqInf] at hrows hCut hsup
  have hLogTwoAddLogThreeLe : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hLogTwoAddLogThreeLe (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end MatrixAndDegreeTheory
end AuxiliaryTheory
