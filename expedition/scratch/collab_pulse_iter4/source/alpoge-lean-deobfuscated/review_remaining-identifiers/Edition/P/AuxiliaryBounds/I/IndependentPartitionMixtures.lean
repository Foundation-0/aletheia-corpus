/- Reading edition
Bounds partition distance by disagreement probability and derives additivity and an
entropy-weighted Gram formula for mixtures of mutually independent local partitions.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.AuxiliaryBounds.D.DenseCorePushforward
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable {K : Type} [Field K] (W : EquivariantModel K)

theorem partition_dist_le_of_disagreement {Γ : Type} [Fintype Γ] {Z Z' : SampleDomain → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : prob (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (partitionValue W Z) (partitionValue W Z') ≤ 2 * entropyScale τ T := by
  set pNeq := prob (fun ω => Z ω ≠ Z' ω) with hpe
  have hPNonneg : 0 ≤ pNeq := by simp only [hpe, prob]; exact MeasureTheory.measureReal_nonneg
  have hTauNonneg : 0 ≤ τ := hPNonneg.trans hτ
  have hcard : ∀ Y : SampleDomain → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := entropy_pair_sub_le_fano h h' (hcard Z)
  have h2 := entropy_pair_sub_le_fano h' h (hcard Z')
  have hsym : prob (fun ω => Z' ω ≠ Z ω) = pNeq := by simp only [hpe, ne_comm]
  have hEntropySymm : H (pair2 Z' Z) = H (pair2 Z Z') := by
    apply le_antisymm
    · exact entropy_le_of_measurable (h.pair2 h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact entropy_le_of_measurable (h'.pair2 h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have hBinEntropyLe : Real.binEntropy pNeq ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hPNonneg, by linarith⟩ ⟨hTauNonneg, by linarith⟩ hτ
  have hPLogLe : pNeq * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) hTauNonneg
  have hA : H (pair2 Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (pair2 Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← hEntropySymm]; rw [hsym] at h2; linarith
  calc dist (partitionValue W Z) (partitionValue W Z') ≤ √(H (pair2 Z Z') - H Z') + √(H (pair2 Z Z') - H Z) := dist_partition_element_le h h'
    _ ≤ entropyScale τ T + entropyScale τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * entropyScale τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type}

theorem smul_box_sum (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • coneSum s u = coneSum s fun i => c • u i := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, MetricCone.smul_box, ih]

theorem finset_box_sum_eq_single2 [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : coneSum s u = u j := by
  unfold coneSum
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, MetricCone.zero_box]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem foldr_box_map_mem {𝒦 : Set X} (h : FlatSubcone 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem finsetBoxSum_mem {𝒦 : Set X} (h : FlatSubcone 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    coneSum s u ∈ 𝒦 :=
  foldr_box_map_mem h _ hu

theorem box_interchange2 {𝒦 : Set X} (h : FlatSubcone 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.box_assoc2 ha hA (h.box _ hb _ hB), ← h.box_assoc2 hA hb hB, box_comm A b, h.box_assoc2 hb hA hB,
    ← h.box_assoc2 ha hb (h.box _ hA _ hB)]

theorem box_sum_add_box_sum {𝒦 : Set X} (h : FlatSubcone 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (hWitness : ∀ i, v i ∈ 𝒦) : coneSum s u ⊞₂ coneSum s v = coneSum s fun i => u i ⊞₂ v i := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, box_interchange2 h (hu a) (foldr_box_map_mem h l hu) (hWitness a) (foldr_box_map_mem h l hWitness)]

theorem gram_finset_box_sum {𝒦 : Set X} (h : FlatSubcone 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : pairing2 z (coneSum s u) = ∑ i ∈ s, pairing2 z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (foldr_box_map_mem h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j}

omit [Fintype ι] in
theorem partition_list_eq_foldr_of_disjoint {I : ι → Finset CoordSlot} (hCoordinateDependence : ∀ j, DependsOn (Z j) (I j : Set CoordSlot))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    partitionValue W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => partitionValue W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← partitionElement_const (W := W) ()]
    exact partitionElement_eq_of_refines (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set CoordSlot) := by
      intro x y hxy
      funext j
      exact hCoordinateDependence j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (partitionElement_pair_of_indep (W := W) (indep_of_disjoint_supports (hCoordinateDependence a) hdl hdis)).1]
    apply partitionElement_eq_of_refines
    · intro ω ω' e
      simp only [pair2, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem partition_eq_box_sum_of_disjoint {I : ι → Finset CoordSlot} (hCoordinateDependence : ∀ j, DependsOn (Z j) (I j : Set CoordSlot))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    partitionValue W (fun ω j => Z j ω) = coneSum Finset.univ fun j => partitionValue W (Z j) := by
  unfold coneSum
  rw [← partition_list_eq_foldr_of_disjoint W hCoordinateDependence hd _ (Finset.nodup_toList _)]
  apply partitionElement_eq_of_refines
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem loc_family_of_loc (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem gram_eq_zero_of_mutually_indep (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    pairing2 (partitionValue W (Z j)) (partitionValue W (Z k)) = 0 := by
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hDataZ.exists_injective_variable_code
  rw [← inner_smul_smul2 g, smul_partitionElement g (hL j), smul_partitionElement g (hL k)]
  exact (partitionElement_pair_of_indep (indep_of_disjoint_supports (hCoordinateDependence j) (hCoordinateDependence k) (hd hjk))).2

private theorem shift_increment_finset_box_sum (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.shift_increment_zero2
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.shift_increment_box, ih]

theorem shift_increment_mix_rows (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.shiftIncrement (mixRows c.W' Z t) = mixRows W Z t := by
  unfold mixRows
  rw [shift_increment_finset_box_sum]
  congr 1
  funext j
  rw [c.shift_increment_smul, c.pushforward_partition_element (hL j)]

theorem exists_flat_subcone_of_mutually_indep (c : Core W) (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, FlatSubcone 𝒦 ∧ ∀ j, partitionValue c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flatSubcone_of_indep (W := c.W') hDataZ (x := fun j => partitionValue c.W' (Z j))
    fun j => ⟨polar_partitionElement (hL j), partitionElement_fixedByStabilizer (hL j)⟩
  exact ⟨𝒦, hCone5, hmem⟩

theorem gram_mix_rows_of_flat_subcone {𝒦 : Set W.M.F} (hCone5 : FlatSubcone 𝒦) (hmem : ∀ j, partitionValue W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : pairing2 z (mixRows W Z s) = ∑ j, (s j : ℝ) * pairing2 z (partitionValue W (Z j)) := by
  unfold mixRows
  rw [gram_finset_box_sum hCone5 hz _ fun i => hCone5.smul _ _ (hmem i)]
  simp only [MetricCone.inner_smul_right2]

theorem mix_rows_smul (c : ℝ≥0) (t : ι → ℝ≥0) : mixRows W Z (c • t) = c • mixRows W Z t := by
  simp only [mixRows, smul_box_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem mix_rows_single [DecidableEq ι] (j : ι) (c : ℝ≥0) : mixRows W Z (Pi.single j c) = c • partitionValue W (Z j) := by
  unfold mixRows
  rw [finset_box_sum_eq_single2 _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem mix_rows_add (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    mixRows W Z (t + t') = mixRows W Z t ⊞₂ mixRows W Z t' := by
  obtain ⟨c⟩ := nonempty_core_of_exists_ne_zero_one hK W
  obtain ⟨𝒦, hCone5, hmem⟩ := exists_flat_subcone_of_mutually_indep W c hDataZ hL
  rw [← shift_increment_mix_rows W c hL, ← shift_increment_mix_rows W c hL, ← shift_increment_mix_rows W c hL, ← c.shift_increment_box]
  congr 1
  unfold mixRows
  rw [box_sum_add_box_sum hCone5 _ (fun i => hCone5.smul _ _ (hmem i)) fun i => hCone5.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, MetricCone.smul_box_smul_same]

theorem gram_mixed_rows (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    pairing2 (mixRows W Z t) (mixRows W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := nonempty_core_of_exists_ne_zero_one hK W
  obtain ⟨𝒦, hCone5, hmem⟩ := exists_flat_subcone_of_mutually_indep W c hDataZ hL
  rw [← shift_increment_mix_rows W c hL, ← shift_increment_mix_rows W c hL, (c.pushforward_gram_and_norm_from_zero _ _).1]
  have hm : mixRows c.W' Z t ∈ 𝒦 := finsetBoxSum_mem hCone5 _ fun i => hCone5.smul _ _ (hmem i)
  rw [gram_mix_rows_of_flat_subcone c.W' hCone5 hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricCone.inner_comm, gram_mix_rows_of_flat_subcone c.W' hCone5 hmem (hmem k), Finset.sum_eq_single k]
  · rw [MetricCone.inner_self, normFromZero_partitionElement_sq (hL k)]
    ring
  · intro j _ hjk
    rw [gram_eq_zero_of_mutually_indep c.W' hDataZ hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem mix_rows_one_eq_partition_element (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) : mixRows W Z 1 = partitionValue W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hDataZ.exists_injective_variable_code
  apply MulAction.injective g
  simp only [mixRows, smul_finset_box_sum, Pi.one_apply, one_smul]
  rw [smul_partitionElement g (loc_family_of_loc hL)]
  have h1 : (fun j => g • partitionValue W (Z j)) = fun j => partitionValue W (rename2 g (Z j)) := funext fun j => smul_partitionElement g (hL j)
  rw [h1]
  exact (partition_eq_box_sum_of_disjoint W (Z := fun j => rename2 g (Z j)) hCoordinateDependence hd).symm

end ZeroEstimates
