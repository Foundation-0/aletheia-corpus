/- Reading edition
Develops box-closure of supported layer values, showing closures stay stabiliser-fixed,
gram pairings vanish or sign-control on complementary supports, and the high,
odd-resonance and remainder tables are supported on their bands.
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

namespace ZetaTheory.LayerDecomposition.BoxClosurePolarity

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem boxClosure_mono {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : BoxClosure G y) : BoxClosure G' y := by
  induction hy with
  | pt hx => exact BoxClosure.pt (h hx)
  | box _ _ ih₁ ih₂ => exact BoxClosure.box ih₁ ih₂

theorem supportedValues_mono {J J' : Set ℝ} (h : J ⊆ J') : supportedValues S n Z J ⊆ supportedValues S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun hMem => hμ (h hMem), rfl⟩

theorem fixed_of_boxClosure_fixed {Γ : Type} {V : SampleDomain → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, Invariant2 V x) {y : W.M.F}
    (hy : BoxClosure G y) : Invariant2 V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact fixedByStabilizer_add ih₁ ih₂

theorem boxClosure_supported_fixed (hDataZ : Uniform2 Z) {J : Set ℝ} {y : W.M.F} (hy : BoxClosure (supportedValues S n Z J) y) :
    Invariant2 Z y :=
  fixed_of_boxClosure_fixed (G := supportedValues S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ nodeShellPoint_fixedByStabilizer S ht hDataZ u) hy

theorem boxClosure_insert_fixed_fixed (hDataZ : Uniform2 Z) {J : Set ℝ} {q : W.M.F} (hq : GloballyFixed q) {y : W.M.F}
    (hy : BoxClosure (supportedValues S n Z J ∪ {q}) y) : Invariant2 Z y := by
  refine fixed_of_boxClosure_fixed (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ nodeShellPoint_fixedByStabilizer S ht hDataZ u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.perm_apply_eq_of_fixes_torsion Z

theorem gram_layer_nonneg_of_fixed (hDataZ : Uniform2 Z) {t : ProfileFamily r} (ht : IsDecreasingTable n t) (u : IntegralProjectivePoint) {Y : W.M.F}
    (hY : Invariant2 Z Y) : 0 ≤ pairing2 (nodeShellPoint S n t Z u) Y :=
  gram_nodeShellPoint_nonneg S ht hDataZ u (hY.fixed_by_finite_coord_stabilizer hDataZ.1)

theorem prefixProfile_indicator_decreasing {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    IsDecreasingProfile n (prefixProfile n (I.indicator fun _ => c)) :=
  isDecreasingProfile_truncatedRamp (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem partitionElement_eq_constant_cone (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) :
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

theorem constant_profile_split_indicator (I : Set ℝ) :
    (fun _ : Fin (r + 1) => prefixProfile n (1 : ℝ → ℝ≥0)) =
      (fun _ => prefixProfile n (I.indicator fun _ => 1)) + fun _ => prefixProfile n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, prefixProfile]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem gram_one_eq_compl_of_supported {I : Set ℝ} {t : ProfileFamily r} (ht : supportedIn Iᶜ t) :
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

theorem gram_left_nonpos_of_box_le {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : pairing2 F Y ≤ pairing2 b Y) : pairing2 a Y ≤ 0 := by
  have h2 := inner_box_left_of_compatible Y a b
  rw [← hF, inner_comm Y a, inner_comm Y b, inner_comm Y F] at h2
  linarith

theorem gram_indicator_cone_nonpos (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {q : W.M.F} (hq : GloballyFixed q) {Y : W.M.F} (hY : BoxClosure (supportedValues S n Z Iᶜ ∪ {q}) Y) :
    pairing2 (coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have hIndicator := prefixProfile_indicator_decreasing (n := n) hI 1
  have hComplIndicator := prefixProfile_indicator_decreasing (n := n) hI.compl 1
  have h1 : IsDecreasingProfile n (prefixProfile n (1 : ℝ → ℝ≥0)) :=
    isDecreasingProfile_truncatedRamp measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have hOneFamily : IsDecreasingTable n (fun _ : Fin (r + 1) => prefixProfile n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have hComplIndicatorFamily : IsDecreasingTable n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => hComplIndicator
  have hF : partitionValue W Z = coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => 1)) Z ⊞₂
      coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [partitionElement_eq_constant_cone S hW hDataZ, constant_profile_split_indicator I]
    exact cone_add_eq_join S (fun _ => hIndicator) (fun _ => hComplIndicator) hDataZ
  have key : ∀ {y : W.M.F}, BoxClosure (supportedValues S n Z Iᶜ ∪ {q}) y → Invariant2 Z y ∧
      pairing2 (partitionValue W Z) y ≤ pairing2 (coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, hIndexed, rfl⟩ | hx
      · refine ⟨nodeShellPoint_fixedByStabilizer S ht hDataZ u, le_of_eq ?_⟩
        rw [partitionElement_eq_constant_cone S hW hDataZ, ← nodeShellPoint_of_constant_rows S hOneFamily (fun _ => rfl) hDataZ u,
          ← nodeShellPoint_of_constant_rows S hComplIndicatorFamily (fun _ => rfl) hDataZ u, gram_nodeShellPoint_same S hOneFamily ht hDataZ u, gram_nodeShellPoint_same S hComplIndicatorFamily ht hDataZ u]
        exact gram_one_eq_compl_of_supported hIndexed
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.perm_apply_eq_of_fixes_torsion Z, ?_⟩
        have hN : pairing2 (partitionValue W Z) q ≤ 0 := by
          rw [partitionElement_eq_constant_cone S hW hDataZ, ← nodeShellPoint_of_constant_rows S hOneFamily (fun _ => rfl) hDataZ none]
          exact nodeShellPoint_inFixedPolar S hOneFamily hDataZ none q hq
        have hP : 0 ≤ pairing2 (coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← nodeShellPoint_of_constant_rows S hComplIndicatorFamily (fun _ => rfl) hDataZ none]
          exact gram_layer_nonneg_of_fixed S hDataZ hComplIndicatorFamily none (hq.perm_apply_eq_of_fixes_torsion Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨fixedByStabilizer_add ih₁.1 ih₂.1, ?_⟩
      rw [gram_box_add hDataZ ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (inner_box_left_of_compatible _ _ _)
  exact gram_left_nonpos_of_box_le hF (key hY).2

theorem gram_layer_nonpos_on_compl (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : ProfileFamily r} (ht : IsDecreasingTable n t) (hIndexed : supportedIn I t) (u : IntegralProjectivePoint) {q : W.M.F} (hq : GloballyFixed q) {Y : W.M.F}
    (hY : BoxClosure (supportedValues S n Z Iᶜ ∪ {q}) Y) :
    pairing2 (nodeShellPoint S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := prefixProfile_indicator_decreasing (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ prefixProfile n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [prefixProfile]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [hIndexed i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have hYAux := boxClosure_insert_fixed_fixed S hDataZ hq hY
  have h1 := ShiftInvariantCone.gram_layer_le_cone_of_dominated S hDataZ ht hη hle u hDataZ.1 hYAux
  have hIndicatorEq : coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => c)) Z =
      c • coneSum2 S n (fun _ : Fin (r + 1) => prefixProfile n (I.indicator fun _ => 1)) Z := by
    rw [← cone_sum_smul S (fun _ => prefixProfile_indicator_decreasing hI 1) c hDataZ]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, prefixProfile]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [hIndicatorEq, inner_smul_left2] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (gram_indicator_cone_nonpos S hW hDataZ hI hq hY))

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

theorem inFixedPolar_box_of_split_support (hW : StandardWindowConventions) (hDataZ : Uniform2 Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ supportedValues S n Z I) (hy : y = 0 ∨ BoxClosure (supportedValues S n Z Iᶜ) y) (hYValid : InFixedPolar y) :
    InFixedPolar (x ⊞₂ y) := by
  obtain ⟨t, u, ht, hIndexed, rfl⟩ := hx
  intro q hq
  have hw : BoxClosure (supportedValues S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [zero_box]
      exact BoxClosure.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact BoxClosure.box (boxClosure_mono Set.subset_union_left hy)
        (BoxClosure.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := gram_layer_nonpos_on_compl S hW hDataZ hI ht hIndexed u hq hw
  have hxq := gram_layer_nonneg_of_fixed S hDataZ ht u (hq.perm_apply_eq_of_fixes_torsion Z)
  have hxy : 0 ≤ pairing2 (nodeShellPoint S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact gram_layer_nonneg_of_fixed S hDataZ ht u (boxClosure_supported_fixed S hDataZ hy)
  have hTriangle := hYValid q hq
  have hRes := box_assoc_of_gram_subadditive (x := nodeShellPoint S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := normOf_box_sq (nodeShellPoint S n t Z u ⊞₂ y) q
  have e2 := normOf_box_sq (nodeShellPoint S n t Z u) (y ⊞₂ q)
  have hNormSqFirst := normOf_box_sq (nodeShellPoint S n t Z u) y
  have hNormSqSecond := normOf_box_sq y q
  rw [hRes] at e1
  linarith

theorem measurableSet_highRange (a : ℝ) : MeasurableSet (highRange a) := measurableSet_Ici

theorem measurableSet_resonanceBand (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (nearMultipleSet a B e) :=
  (hB.diff (measurableSet_highRange a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem measurableSet_remainderRange (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (remainderRange a lo B) :=
  ((measurableSet_highRange a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurableSet_resonanceBand a hB e)).compl

theorem resonanceBand_disjoint2 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (nearMultipleSet a B e) (nearMultipleSet a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨hLower1, h1b⟩ := abs_lt.1 h1
  obtain ⟨hLower2, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem supportedIn_mono3 {I I' : Set ℝ} (h : I ⊆ I') {t : ProfileFamily r} (ht : supportedIn I t) : supportedIn I' t :=
  fun i j μ hμ => ht i j μ fun hEq => hμ (h hEq)

theorem highWeightTable_supportedIn (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : supportedIn (highRange a) (highWeightTable r a b c) := by
  intro i j μ hμ
  simp [highWeightTable, Set.indicator, hμ]

theorem oddResonanceTable_supportedIn (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (weightDepth : ℕ) (B : Set ℝ) (e : ℕ) :
    supportedIn (nearMultipleSet a B e) (oddResonanceTable r a c weightDepth B e) := by
  intro i j μ hμ
  simp [oddResonanceTable, Set.indicator, hμ]

theorem remainderTable_supportedIn (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : supportedIn (remainderRange a lo B) (remainderTable r a lo b c B) := by
  intro i j μ hμ
  simp [remainderTable, Set.indicator, hμ]

theorem foldr_box_zero_or_boxClosure {ι : Type} (t : ι → ProfileFamily r) (ht : ∀ k, IsDecreasingTable n (t k)) (u : ι → IntegralProjectivePoint) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, supportedIn J (t k)) :
    (l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      BoxClosure (supportedValues S n Z J) ((l.map fun k => nodeShellPoint S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : nodeShellPoint S n (t k) Z (u k) ∈ supportedValues S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, box_zero]
      exact BoxClosure.pt hk
    · exact BoxClosure.box (BoxClosure.pt hk) h

end ZetaTheory.LayerDecomposition.BoxClosurePolarity
