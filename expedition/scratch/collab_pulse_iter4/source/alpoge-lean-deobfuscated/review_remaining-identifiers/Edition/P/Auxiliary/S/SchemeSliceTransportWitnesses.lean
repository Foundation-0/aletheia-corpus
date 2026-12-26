/- Reading edition
For standard schemes with nonempty rows, j ≥ |I| and L > 0, finds near-optimal slices. A nonzero
slice gives an integer transport supported on nonzero entries. For n > 0 this yields a probability.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms
public import P.Auxiliary.T.TransportEntropyCompactness

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeTransport
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem eventually_scale_and_size_bounds : ∀ᶠ p in scaleLevelFilter, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [scaleLevelFilter, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_fst_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) scaleLevelFilter atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [scaleLevelFilter, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem scheme_ultrafilter_le : (scaleLevelUltrafilter : Filter (ℕ × ℕ)) ≤ scaleLevelFilter := Ultrafilter.of_le _

theorem tendsto_const_div_fst (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) scaleLevelUltrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_fst_atTop.mono_left scheme_ultrafilter_le)

omit [Fintype ρ] [Fintype κ] in
theorem isStandard_withShifts {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) (β : κ → ℝ) :
    (s.withShifts β).IsStandard Q := hs

theorem integral_frequencySlice {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (frequencySlice c T n τ) := by
  intro z
  unfold frequencySlice
  split_ifs
  · exact hT.tensorPow n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem normalizedValue_eq_zero_of_isEmpty [IsEmpty ρ] (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (j : ℕ) (L : ℝ) :
    normalizedSchemeValue φ s I j L = 0 := by simp [normalizedSchemeValue]

theorem normalizedValue_mono {φ ψ : WeightedValuationBounds (SchemeVertex E)} {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : normalizedSchemeValue φ s I j L ≤ normalizedSchemeValue ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [normalizedValue_eq_zero_of_isEmpty]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.weighted_mono_of_typeClass ψ (tensorModel_ne_zero hs hj) _ fun n τ hτ =>
    h _ (integral_frequencySlice _ (tensorModel_integral s j) n τ) hτ

omit [DecidableEq ρ] in
theorem scheme_frequencyWeight_eq (s : PathScheme BinaryIndex ρ κ) (j : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    frequencyWeight (Λ := fun _ => κ ⊕ ρ) (typeWeights s I E j) τ =
      ∑ i, colCount τ i * s.β i - ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j := by
  simp [frequencyWeight, Fintype.sum_sum_type, typeWeights, ← sum_sub_distrib, mul_sub, mul_comm]

def sliceBaseValue (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : SchemeVertex E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (schemeSlice s I E j n τ) - ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + logBalancedWordCount I j)

theorem slice_le_shifted_normalizedValue (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) {j n : ℕ} (L : ℝ) {τ : SchemeVertex E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : schemeSlice s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (sliceBaseValue φ s I j L n τ + ∑ i, colCount τ i / n * β i) ≤ normalizedSchemeValue φ (s.withShifts β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.val_typeClass_add_le (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (typeWeights (s.withShifts β) I E j) (schemeTensor s I E j) n τ h
  rw [scheme_frequencyWeight_eq, ← schemeWeights_eq_typeWeights_fst, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [sliceBaseValue, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, colCount τ i * β i - ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j)) / _ ≤
    φ.weightedValue (schemeTensor (s.withShifts β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem exists_log_le_linear2 (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, hnLt⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hnLt, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hnLt)] at hn
  exact hn.le

structure NearOptimalSlice (φ : WeightedValuationBounds (SchemeVertex E)) (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : SchemeVertex E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : schemeSlice s I E j n τ ≠ 0
  top : normalizedSchemeValue φ s I j L ≤ Fintype.card ρ * (sliceBaseValue φ s I j L n τ + ∑ i, colCount τ i / n * s.β i + 1 / L)

theorem exists_nearOptimalSlice [Nonempty ρ] (φ : WeightedValuationBounds (SchemeVertex E)) {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, NearOptimalSlice φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : SchemeVertex E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, hnSpec⟩ := exists_log_le_linear2 (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.exists_typeClass_lower_bound (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (typeWeights s I E j) (tensorModel_ne_zero hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [scheme_frequencyWeight_eq, ← schemeWeights_eq_typeWeights_fst, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans hnSpec) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [sliceBaseValue, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans hnSpec

structure IsSliceTransport (v : Matrix ρ κ ℤ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = trueRowMultiplicity τ r
  col : ∀ i, ∑ r, π r i = colCount τ i

theorem exists_sliceTransport {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ} (h : schemeSlice s I E j n τ ≠ 0) :
    ∃ π, IsSliceTransport s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [frequencySlice, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = schemeAssignment s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω hAssign hWitness using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (hAssign m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (hAssign m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => hWitness m ?_)
    rw [hm.1, hm.2, h0]
  · rw [trueRowMultiplicity, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [colCount, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def normalizeTransport (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section normalizeTransport
variable {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem IsSliceTransport.normalized_row_sum (h : IsSliceTransport s.v τ π) (r : ρ) : ∑ i, normalizeTransport π n r i = trueRowMultiplicity τ r / n := by
  simp only [normalizeTransport, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem IsSliceTransport.normalized_col_sum (h : IsSliceTransport s.v τ π) (i : κ) : ∑ r, normalizeTransport π n r i = colCount τ i / n := by
  simp only [normalizeTransport, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem IsSliceTransport.normalized_row_entropy (h : IsSliceTransport s.v τ π) :
    rowEntropy (normalizeTransport π n) = ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n) := by
  simp only [rowEntropy, h.normalized_row_sum]

theorem IsSliceTransport.normalized_isProbabilityTransport (h : IsSliceTransport s.v τ π) (hn : 0 < n) (h0 : schemeSlice s I E j n τ ≠ 0) :
    IsProbabilityTransport s.v (normalizeTransport π n) := by
  classical
  refine ⟨fun r i => by unfold normalizeTransport; positivity, fun r i hEntryZero => by simp [normalizeTransport, h.supp r i hEntryZero], ?_⟩
  simp only [h.normalized_row_sum, ← sum_div]
  rw [← Nat.cast_sum, (typeClass_sums_eq h0).2, div_self (by exact_mod_cast hn.ne')]
end normalizeTransport

end AuxiliaryTheory.PlanarValuation.SchemeTransport
