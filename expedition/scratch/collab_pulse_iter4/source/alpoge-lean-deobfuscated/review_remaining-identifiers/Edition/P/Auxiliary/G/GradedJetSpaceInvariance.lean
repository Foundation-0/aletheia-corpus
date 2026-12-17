/- Reading edition
Shows the graded jet space is monotone in 𝔟. For det g ≠ 0, gives cell splitting on
constants and kernel-vector evaluation at z = 0, opposite integer-shift invariance, and
equality for invertible g' with proportional row 0 via lower-triangular symmetric powers.
-/

module

public import P.Auxiliary.G.GradedJetsForOppositeFiltrations

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem gradedJetSpace_mono {𝔟 otherFamily2 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily2) (g : Matrix (Fin 2)
    (Fin 2) K) (c : CellDecomposition M) :
    𝔟.gradedJetSpace g c ≤ otherFamily2.gradedJetSpace g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (map_mono2 _ (inf_le_inf_right _ (SaturatedFamily.jets_mono h g _))) _)

theorem gradedJetSpace_const (hg : g.det ≠ 0) (c : CellDecomposition M) (S : M.Sub Unit) :
    (SaturatedFamily.const S).gradedJetSpace g c = c.cellSplit Unit S := by
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ (by rw [dim_gradedJetSpace hg, SaturatedFamily.growthRate_const, c.dim_cellSplit])
  rw [gradedJetSpace_eq_iSup_intStep, gradedSubobject_eq_iSup]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (le_of_toSubmodule_le fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := mem_leadingCoefficientSpace.1 hw
  rw [SaturatedFamily.jet_const S hg, mem_productSub_iff] at hx
  exact mem_sup_toSubmodule_iff_sub.2 ⟨x j, mem_inf_toSubmodule.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : CellDecomposition M} {m : ℤ} (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m))
include hz hz'

omit hz' in
private theorem intStep_shift_left (k : ℤ) : intStep c'.z k = intStep c.z (k - m) := by
  rw [hz, intStep, Filtration2.step_translate, step_eq_intStep _ (Int.cast_sub k m).symm]

omit hz in
private theorem intStep_shift_right (k : ℤ) : intStep c'.z' k = intStep c.z' (k + m) := by
  rw [hz', intStep, Filtration2.step_translate, step_eq_intStep _ (m := k + m) (by simp)]

theorem jetSum_shift_invariant (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : stableLead 𝔟 g c' = stableLead 𝔟 g c := by
  have e : ∀ n N, coefficientWindow (intStep c'.z) n (N + m) = coefficientWindow (intStep c.z) n N := fun n N =>
    congrArg productSub (funext fun i => by rw [intStep_shift_left hz]; congr 1; ring)
  have e' : ∀ n N, diagonal2 c' n (N + m) = diagonal2 c n N := fun n N =>
    congrArg productSub (funext fun i => by simp only [intStep_shift_left hz, intStep_shift_right hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← lead_eq_stable_lead 𝔟 hg h.1.1 h.1.2, ← lead_eq_stable_lead 𝔟 hg h.2.1 h.2.2, lead, lead, filteredWindow,
      filteredWindow, add_right_comm, e, e, e']

theorem swap_subobject_shift_invariant (S : M.Sub Unit) : (swap c').cellSplit Unit S = (swap c).cellSplit Unit S := by
  rw [gradedSubobject_eq_iSup, gradedSubobject_eq_iSup, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ intStep (swap c).z k) ⊔ intStep (swap c).z (k + 1)) ⊓ intStep (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, intStep_shift_left hz, intStep_shift_right hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem gradedJetSpace_shift_invariant (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : 𝔟.gradedJetSpace g c' = 𝔟.gradedJetSpace g c := by
  rw [gradedJetSpace_eq_graded_jetLead, gradedJetSpace_eq_graded_jetLead, jetSum_shift_invariant hz hz' hg,
      swap_subobject_shift_invariant hz hz']
end Cells

theorem gradedJetSpace_congr (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : CellDecomposition M} (hz : c'.z =
    c.z) (hz' : c'.z' = c.z') :
    𝔟.gradedJetSpace g c' = 𝔟.gradedJetSpace g c :=
  gradedJetSpace_shift_invariant (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem gradedJetSpace_of_zero (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c : CellDecomposition M} (hz : c.z =
    0) : 𝔟.gradedJetSpace g c = 𝔟.eval2 (firstRowKernelVector g) := by
  have hp : firstRowKernelVector g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ (by rw [dim_gradedJetSpace hg, 𝔟.dim_eval_eq_growthRate hp])
  let c₀ : CellDecomposition M := ⟨c.z, c.z', 0, c.isOpposite, hz ▸ IsIntegerStep.zero_filtration⟩
  rw [← gradedJetSpace_congr hg 𝔟 (c := c) (c' := c₀) rfl rfl, gradedJetSpace_eq_iSup_intStep, ← 𝔟.map_first_coord_jet_eq_eval hg]
  refine iSup_le fun j => inf_le_left.trans (le_of_toSubmodule_le fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := mem_leadingCoefficientSpace.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [intStep_eq_bot_of_lt c₀.int (by simp), mem_bot_toSubmodule_iff, sub_eq_zero] at h
  exact mem_map_toSubmodule.2 ⟨x, hx, (coordinate_action_eq_apply (0 : Fin 1) x).trans h.symm⟩

section Basic2
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem action_sub_diag_mem (h : ∀ k < i, y k ∈ U) : matrixAction M.W T y i - T i i • y i ∈ U := by
  rw [matrixAction_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem action_mem_of_lower (h : ∀ k ≤ i, y k ∈ U) : matrixAction M.W T y i ∈ U := by
  rw [← sub_add_cancel (matrixAction M.W T y i) (T i i • y i)]
  exact U.add_mem (action_sub_diag_mem hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end Basic2

private theorem symPowMatrix_lowerTriangular {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    symPowMatrix τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (linearForm τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [symPowMatrix, linearForm, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem leadingSpace_mul_lower_le {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : SaturatedFamily M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.leadingCoefficientSpace (τ * g) z R j ≤
        𝔟.leadingCoefficientSpace g z R j := by
  have mono := 𝔟.monotone_jet_truncated_images (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (map_le_iff_le_comap2.2 ?_) le_sup_right
  rw [inf_comm, SaturatedFamily.jets, CompleteValuedLattice.inf_iSup_directed mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → symPowMatrix τ e i k = 0 := fun i k hi => by
    rw [symPowMatrix_lowerTriangular h, ite_eq_right (by omega)]
  have hDiagNeZero : symPowMatrix τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [symPowMatrix_lowerTriangular h, linearForm, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (intStep z (R - i + if i < j then 1 else 0)).toSubmodule2 := fun k i hk => by
    have := (mem_productSub_iff _ _).1 hx'.1 i
    rw [trunc_action_eq_restrict he, step_eq_intStep z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have jets : matrixAction M.W (trunc K (2 * R + 1) e) (matrixAction M.W (symPowMatrix τ e) y) ∈ (𝔟.jets g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, mem_comap2, matrixAction_comp_apply, ← symPowMatrix_mul], rfl⟩
  rw [mem_comap2, mem_iff_mem_toSubmodule, coordinate_action_eq_apply, trunc_action_eq_restrict he]
  rw [trunc_action_eq_restrict he] at jets
  refine mem_leadingCoefficientSpace.2 ⟨_, Submodule.smul_mem _ (symPowMatrix τ e (j.castLE he) (j.castLE he))⁻¹ jets, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (action_mem_of_lower hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine toSubmodule_mono (intStep_antitone z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ hDiagNeZero (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (action_sub_diag_mem hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine toSubmodule_mono (intStep_antitone z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem gradedJetSpace_of_row_proportional (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M) : 𝔟.gradedJetSpace g' c = 𝔟.gradedJetSpace g c := by
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ (by rw [dim_gradedJetSpace hg, dim_gradedJetSpace hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have hOffDiagZero : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (leadingSpace_mul_lower_le hOffDiagZero (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end LocalModels.OppositePair
end AuxiliaryTheory
