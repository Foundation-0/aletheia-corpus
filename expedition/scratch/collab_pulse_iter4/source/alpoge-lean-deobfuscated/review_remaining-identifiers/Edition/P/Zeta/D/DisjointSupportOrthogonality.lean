/- Reading edition
Proves layers supported on disjoint measurable bands are gram-orthogonal, so squared norms
of their box sums add, and box addition is associative for such disjointly supported
pieces.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.C.ConeDominationByShiftInvariance
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.ShiftInvariantCone

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem mem_closure_of_subset {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : BoxClosure G y) : BoxClosure G' y := by
  induction hy with
  | pt hx => exact BoxClosure.pt (h hx)
  | box _ _ ih₁ ih₂ => exact BoxClosure.box ih₁ ih₂

theorem supportedValues_mono {J J' : Set ℝ} (h : J ⊆ J') : supportedValues S n Z J ⊆ supportedValues S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun hMem => hμ (h hMem), rfl⟩

theorem boxClosure_supported_fixed (hDataZ : Uniform2 Z) {J : Set ℝ} {y : W.M.F} (hy : BoxClosure (supportedValues S n Z J) y) :
    Invariant2 Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact nodeShellPoint_fixedByStabilizer S ht hDataZ u
  | box _ _ ih₁ ih₂ => exact fixedByStabilizer_add ih₁ ih₂

theorem gram_node_eval_nonneg_of_fixed_by_stabilizer (hDataZ : Uniform2 Z) {t : ProfileFamily r} (ht : IsDecreasingTable n t) (u : IntegralProjectivePoint) {Y : W.M.F}
    (hY : Invariant2 Z Y) : 0 ≤ pairing2 (nodeShellPoint S n t Z u) Y :=
  gram_nodeShellPoint_nonneg S ht hDataZ u (hY.fixed_by_finite_coord_stabilizer hDataZ.1)

theorem is_decreasing_profile_indicator_const {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    IsDecreasingProfile n (prefixProfile n (I.indicator fun _ => c)) :=
  isDecreasingProfile_truncatedRamp (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem partition_element_eq_constant_profile_eval (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) :
    partitionValue W Z = coneSum2 S n (fun _ => prefixProfile n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, Uniform2 fun ω => Z ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => Z ω α)).1 hDataZ).1 α
  rw [partitionElement_eq_boxSum (e := fun α ω => Z ω α) hDataZ Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [coneSum2]
  refine finsetBoxSum_congr fun α _ => ?_
  rw [layered_digit_sum_unit_step S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem constant_profile_eq_indicator_add_compl (I : Set ℝ) :
    (fun _ : Fin (r + 1) => prefixProfile n (1 : ℝ → ℝ≥0)) =
      (fun _ => prefixProfile n (I.indicator fun _ => 1)) + fun _ => prefixProfile n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, prefixProfile]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem pairing_eq_compl_of_supported_on_compl {I : Set ℝ} {t : ProfileFamily r} (ht : supportedIn Iᶜ t) :
    tableGram p n (fun _ => prefixProfile n 1) t = tableGram p n (fun _ => prefixProfile n (Iᶜ.indicator fun _ => 1)) t := by
  unfold tableGram blockMinGram
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold logInner
  congr 1
  funext μ
  simp only [prefixProfile, if_pos hm', ZeroEstimates.cut2, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem gram_nonpos_of_gram_box_le_right {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : pairing2 F Y ≤ pairing2 b Y) : pairing2 a Y ≤ 0 := by
  have h2 := inner_box_left_of_compatible Y a b
  rw [← hF, inner_comm Y a, inner_comm Y b, inner_comm Y F] at h2
  linarith

theorem gram_indicator_nonpos_of_mem_compl_closure (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {Y : W.M.F} (hY : BoxClosure (supportedValues S n Z Iᶜ) Y) :
    pairing2 (coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have hIndicator := is_decreasing_profile_indicator_const (n := n) hI 1
  have hComplIndicator := is_decreasing_profile_indicator_const (n := n) hI.compl 1
  have h1 : IsDecreasingProfile n (prefixProfile n (1 : ℝ → ℝ≥0)) :=
    isDecreasingProfile_truncatedRamp measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have hOneFamily : IsDecreasingTable n (fun _ : Fin (r + 1) => prefixProfile n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have hComplIndicatorFamily : IsDecreasingTable n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => hComplIndicator
  have hF : partitionValue W Z = coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => 1)) Z ⊞₂
      coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [partition_element_eq_constant_profile_eval S hW hDataZ, constant_profile_eq_indicator_add_compl I]
    exact cone_add_eq_join S (fun _ => hIndicator) (fun _ => hComplIndicator) hDataZ
  have key : ∀ {y : W.M.F}, BoxClosure (supportedValues S n Z Iᶜ) y → Invariant2 Z y ∧
      pairing2 (partitionValue W Z) y ≤ pairing2 (coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, hSupp6, rfl⟩ := hx
      refine ⟨nodeShellPoint_fixedByStabilizer S ht hDataZ u, le_of_eq ?_⟩
      rw [partition_element_eq_constant_profile_eval S hW hDataZ, ← nodeShellPoint_of_constant_rows S hOneFamily (fun _ => rfl) hDataZ u,
        ← nodeShellPoint_of_constant_rows S hComplIndicatorFamily (fun _ => rfl) hDataZ u, gram_nodeShellPoint_same S hOneFamily ht hDataZ u, gram_nodeShellPoint_same S hComplIndicatorFamily ht hDataZ u]
      exact pairing_eq_compl_of_supported_on_compl hSupp6
    | box _ _ ih₁ ih₂ =>
      refine ⟨fixedByStabilizer_add ih₁.1 ih₂.1, ?_⟩
      rw [gram_box_add hDataZ ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (inner_box_left_of_compatible _ _ _)
  exact gram_nonpos_of_gram_box_le_right hF (key hY).2

theorem box_assoc_of_gram_subadditive {x y z : W.M.F} (h : pairing2 x (y ⊞₂ z) ≤ pairing2 x y + pairing2 x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : norm2 ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      norm2 x ^ 2 + norm2 y ^ 2 + 2 * pairing2 x y + norm2 z ^ 2 + 2 * pairing2 (x ⊞₂ y) z := by
    rw [normOf_box_sq, normOf_box_sq]
  have hNestedBoxNormSq : norm2 (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      norm2 x ^ 2 + (norm2 y ^ 2 + norm2 z ^ 2 + 2 * pairing2 y z) + 2 * pairing2 x (y ⊞₂ z) := by
    rw [normOf_box_sq, normOf_box_sq]
  have hGramSelf : ∀ a : W.M.F, pairing2 a a = norm2 a ^ 2 := fun a => by simp only [MetricCone.pairing2, dist_self]; ring
  have h1 := inner_box_left_of_compatible ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := inner_box_left_of_compatible ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := inner_box_left_of_compatible x (x ⊞₂ y) z
  have hInnerXXY := inner_box_left_of_compatible x x y
  have h4 := inner_box_left_of_compatible y (x ⊞₂ y) z
  have hInnerYYX := inner_box_left_of_compatible y y x
  have h5 := inner_box_left_of_compatible z (x ⊞₂ y) z
  rw [box_comm y x] at hInnerYYX
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = norm2 ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      norm2 (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * pairing2 ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [MetricCone.pairing2]; ring
  have hc1 := inner_comm ((x ⊞₂ y) ⊞₂ z) x
  have hInnerBoxCommY := inner_comm ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := inner_comm ((x ⊞₂ y) ⊞₂ z) z
  have hInnerCommYX := inner_comm y x
  have hInnerCommBoxZ := inner_comm (x ⊞₂ y) z
  have hxx := hGramSelf x
  have hGramSelfY := hGramSelf y
  have hGramSelfZ := hGramSelf z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

end ZetaTheory.LayerDecomposition.ShiftInvariantCone

namespace ZetaTheory.LayerDecomposition

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem gram_layer_nonpos_on_compl_closure (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : ProfileFamily r} (ht : IsDecreasingTable n t) (hSupp6 : supportedIn I t) (u : IntegralProjectivePoint) {Y : W.M.F}
    (hY : BoxClosure (supportedValues S n Z Iᶜ) Y) :
    pairing2 (nodeShellPoint S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := ShiftInvariantCone.is_decreasing_profile_indicator_const (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ prefixProfile n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [prefixProfile]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [hSupp6 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have hFibreProp := ShiftInvariantCone.boxClosure_supported_fixed S hDataZ hY
  have h1 := ShiftInvariantCone.gram_layer_le_cone_of_dominated S hDataZ ht hη hle u hDataZ.1 hFibreProp
  have hIndicatorEq : coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => c)) Z =
      c • coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => 1)) Z := by
    rw [← cone_sum_smul S (fun _ => ShiftInvariantCone.is_decreasing_profile_indicator_const hI 1) c hDataZ]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, prefixProfile]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [hIndicatorEq, inner_smul_left2] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (ShiftInvariantCone.gram_indicator_nonpos_of_mem_compl_closure S hW hDataZ hI hY))

theorem norm_sq_boxSum_disjoint_eq (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → ProfileFamily r) (ht : ∀ k, IsDecreasingTable n (t k)) (hSupp6 : ∀ k, supportedIn (I k) (t k)) (u : κ → IntegralProjectivePoint) :
    norm2 (coneSum s fun k => nodeShellPoint S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, norm2 (nodeShellPoint S n (t k) Z (u k)) ^ 2 := by
  classical
  have hListFoldAux : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, supportedIn J (t k)) →
      BoxClosure (supportedValues S n Z J) ((l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : nodeShellPoint S n (t k) Z (u k) ∈ supportedValues S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases hNonzero : l = []
      · subst hNonzero
        simpa using BoxClosure.pt hk
      · exact BoxClosure.box (BoxClosure.pt hk) (ih hNonzero fun j hj => hl j (by simp [hj]))
  have hNodupSum : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      norm2 ((l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => norm2 (nodeShellPoint S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [norm2]
    | cons k l ih =>
      intro hnd hs
      have hNodupCons := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [normOf_box_sq, ih hNodupCons.2 fun j hj => hs j (by simp [hj])]
      have h0 : pairing2 (nodeShellPoint S n (t k) Z (u k))
          ((l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases hNonzero : l = []
        · subst hNonzero
          simp
        · have hon : ∀ j ∈ l, supportedIn (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => hNodupCons.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact hSupp6 j i m μ fun hMemLeft => Set.disjoint_left.1 hd hMemLeft (by simpa using hμ)
          have hw := hListFoldAux l (I k)ᶜ hNonzero hon
          exact le_antisymm (gram_layer_nonpos_on_compl_closure S hW hn hDataZ (hI k) (ht k) (hSupp6 k) (u k) hw)
            (ShiftInvariantCone.gram_node_eval_nonneg_of_fixed_by_stabilizer S hDataZ (ht k) (u k) (ShiftInvariantCone.boxClosure_supported_fixed S hDataZ hw))
      rw [h0]
      ring
  rw [coneSum, hNodupSum s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem box_assoc_three_disjoint (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (hIndexJ : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ supportedValues S n Z I)
    (hy : BoxClosure (supportedValues S n Z J) y) (hz : BoxClosure (supportedValues S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, hSupp6, rfl⟩ := hx
  have hyI := ShiftInvariantCone.mem_closure_of_subset (ShiftInvariantCone.supportedValues_mono S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := ShiftInvariantCone.mem_closure_of_subset (ShiftInvariantCone.supportedValues_mono S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine ShiftInvariantCone.box_assoc_of_gram_subadditive ?_
  have h1 := gram_layer_nonpos_on_compl_closure S hW hn hDataZ hI ht hSupp6 u (BoxClosure.box hyI hzI)
  have h2 := ShiftInvariantCone.gram_node_eval_nonneg_of_fixed_by_stabilizer S hDataZ ht u (ShiftInvariantCone.boxClosure_supported_fixed S hDataZ hy)
  have h3 := ShiftInvariantCone.gram_node_eval_nonneg_of_fixed_by_stabilizer S hDataZ ht u (ShiftInvariantCone.boxClosure_supported_fixed S hDataZ hz)
  linarith

theorem box_assoc_with_indep_polar (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {Δ : Type} {Z' : SampleDomain → Δ}
    (hZZPrime : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (hIndexJ : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : BoxClosure (supportedValues S n Z I) x) (hy : BoxClosure (supportedValues S n Z J) y) (hw : Invariant2 Z' w)
    (hW16 : InFixedPolar w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (dist_box_and_assoc_of_indep hZZPrime.symm hW16 hw (ShiftInvariantCone.boxClosure_supported_fixed S hDataZ hy) (ShiftInvariantCone.boxClosure_supported_fixed S hDataZ hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [box_comm, box_comm x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [box_comm, box_comm w y]

end ZetaTheory.LayerDecomposition
