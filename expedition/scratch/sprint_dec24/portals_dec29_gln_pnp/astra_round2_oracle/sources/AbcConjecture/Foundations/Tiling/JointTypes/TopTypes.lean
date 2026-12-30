module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
public import AbcConjecture.Foundations.Tiling.JointTypes.CompactnessEntropy

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.JointTypes
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ}

theorem eventually_stage : ∀ᶠ p in stages, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [stages, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_height : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) stages atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [stages, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem stageU_le : (stageU : Filter (ℕ × ℕ)) ≤ stages := Ultrafilter.of_le _

theorem tendsto_div_height (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) stageU (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_height.mono_left stageU_le)

omit [Fintype ρ] [Fintype κ] in
theorem valid_withβ {s : Sys Bit ρ κ} {Q : LeveledPartitionParty Bit → Prop} (hs : s.Valid Q) (β : κ → ℝ) :
    (s.withβ β).Valid Q := hs

theorem integral_part {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (part c T n τ) := by
  intro z
  unfold part
  split_ifs
  · exact hT.pw n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem tileVal_of_isEmpty [IsEmpty ρ] (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (j : ℕ) (L : ℝ) :
    tileVal φ s I j L = 0 := by simp [tileVal]

theorem tileVal_mono {φ ψ : IntegralFunctional (TileParty E)} {s : Sys Bit ρ κ} {Q : LeveledPartitionParty Bit → Prop} (hs : s.Valid Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : TileParty E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : tileVal φ s I j L ≤ tileVal ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [tileVal_of_isEmpty]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.weightedValue_le_of_val_part_le ψ (tile_ne_zero hs hj) _ fun n τ hτ =>
    h _ (integral_part _ (tile_integral s j) n τ) hτ

omit [DecidableEq ρ] in
theorem typeWt_idxWt (s : Sys Bit ρ κ) (j : ℕ) (τ : TileParty E → κ ⊕ ρ → ℕ) :
    typeWt (Λ := fun _ => κ ⊕ ρ) (idxWt s I E j) τ =
      ∑ i, colCount τ i * s.β i - ∑ i, colCount τ i * latWt (s.x i) I j := by
  simp [typeWt, Fintype.sum_sum_type, idxWt, ← sum_sub_distrib, mul_sub, mul_comm]

def partVal (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (I : Finset Bit) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : TileParty E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (tilePart s I E j n τ) - ∑ i, colCount τ i * latWt (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + Lam I j)

theorem partVal_le (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) {j n : ℕ} (L : ℝ) {τ : TileParty E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : tilePart s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (partVal φ s I j L n τ + ∑ i, colCount τ i / n * β i) ≤ tileVal φ (s.withβ β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.val_part_add_typeWt_le_weightedValue (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (idxWt (s.withβ β) I E j) (tile s I E j) n τ h
  rw [typeWt_idxWt, ← tileWt_eq, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [partVal, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, colCount τ i * β i - ∑ i, colCount τ i * latWt (s.x i) I j)) / _ ≤
    φ.letterWeightedValue (tile (s.withβ β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem exists_log_le (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, hn0⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hn0, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hn0)] at hn
  exact hn.le

structure IsTop (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (I : Finset Bit) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : TileParty E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : tilePart s I E j n τ ≠ 0
  top : tileVal φ s I j L ≤ Fintype.card ρ * (partVal φ s I j L n τ + ∑ i, colCount τ i / n * s.β i + 1 / L)

theorem exists_isTop [Nonempty ρ] (φ : IntegralFunctional (TileParty E)) {s : Sys Bit ρ κ} {Q : LeveledPartitionParty Bit → Prop} (hs : s.Valid Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, IsTop φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : TileParty E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, hlog⟩ := exists_log_le (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.exists_top (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (idxWt s I E j) (tile_ne_zero hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [typeWt_idxWt, ← tileWt_eq, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans hlog) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [partVal, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans hlog

structure IsJointType (v : Matrix ρ κ ℤ) (τ : TileParty E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = rowCount τ r
  col : ∀ i, ∑ r, π r i = colCount τ i

theorem exists_jointType {s : Sys Bit ρ κ} {j n : ℕ} {τ : TileParty E → κ ⊕ ρ → ℕ} (h : tilePart s I E j n τ ≠ 0) :
    ∃ π, IsJointType s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [part, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = tileLetters s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω hzω hv using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (hzω m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (hzω m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => hv m ?_)
    rw [hm.1, hm.2, h0]
  · rw [rowCount, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [colCount, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def jointTypeLaw (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section freq
variable {s : Sys Bit ρ κ} {j n : ℕ} {τ : TileParty E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem IsJointType.sum_row_frequency (h : IsJointType s.v τ π) (r : ρ) : ∑ i, jointTypeLaw π n r i = rowCount τ r / n := by
  simp only [jointTypeLaw, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem IsJointType.sum_col_frequency (h : IsJointType s.v τ π) (i : κ) : ∑ r, jointTypeLaw π n r i = colCount τ i / n := by
  simp only [jointTypeLaw, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem IsJointType.rowEntropy_frequency (h : IsJointType s.v τ π) :
    rowEnt (jointTypeLaw π n) = ∑ r, Real.negMulLog (rowCount τ r / n) := by
  simp only [rowEnt, h.sum_row_frequency]

theorem IsJointType.isJoint (h : IsJointType s.v τ π) (hn : 0 < n) (h0 : tilePart s I E j n τ ≠ 0) :
    IsJoint s.v (jointTypeLaw π n) := by
  classical
  refine ⟨fun r i => by unfold jointTypeLaw; positivity, fun r i hv => by simp [jointTypeLaw, h.supp r i hv], ?_⟩
  simp only [h.sum_row_frequency, ← sum_div]
  rw [← Nat.cast_sum, (tilePart_counts h0).2, div_self (by exact_mod_cast hn.ne')]
end freq

end AbcFoundations.Tiling.JointTypes
