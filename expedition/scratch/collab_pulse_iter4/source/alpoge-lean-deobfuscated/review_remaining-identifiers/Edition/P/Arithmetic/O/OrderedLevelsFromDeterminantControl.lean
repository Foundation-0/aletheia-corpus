/- Reading edition
Converts local volume bounds into determinant control and uses generation by controlled
ratios to construct sections with algebraically independent ratios at prescribed levels.
-/

import P.Arithmetic.L.LogarithmicVolumeAtDiscreteValuations
import P.Arithmetic.P.PluricanonicalRatiosOverConstants
import P.Arithmetic.I.IndependentMonomialsOfSections

noncomputable section

namespace ArithmeticCore.DoubleExpInput

open IntermediateField MvPolynomial HeightTransfer2 ProjectiveHeights2

variable {M r : ℕ} (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def convolveMatrix (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsValuationChart X O b ∧ IsAdapted X B O b then 1 else 0

theorem chart_indicator_eq_one {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsValuationChart X O b ∧ IsAdapted X B O b) : convolveMatrix X B O = 1 := by
  unfold convolveMatrix
  split_ifs
  rfl

theorem chart_indicator_eq_zero {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsValuationChart X O b ∧ IsAdapted X B O b)) : convolveMatrix X B O = 0 := by
  unfold convolveMatrix
  split_ifs
  rfl

theorem det_coordinate_derivations_eq_jacobian {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => coordinateDerivationsOverConstants X i (w j : X.K)).det = base_scale_input (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem valuation_eq_one_of_mem_inv_mem5 {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have hNonzero : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 hNonzero)).1 h₂')

theorem exists_valuation_chart {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, IsValuationChart X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have hValXNeZero : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => hValXNeZero (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 hValXNeZero)).2 (hb i (Finset.mem_univ _))

theorem det_controlled_of_volume_bound {m : ℕ} {f : X.K} (hf : ∀ O b, IsValuationChart X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.determinantValue u) ^ m ∧ (IsAdapted X B O b → ∀ l, O.valuation (u l) = 1)) :
    HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using rat_mem_of_constants_mem X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsValuationChart X O b ∧ IsAdapted X B O b
  · obtain ⟨b, hbMem44, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b hbMem44
    have hValEq : O.valuation (X.determinantValue u) = O.valuation (base_scale_input (fun j => X.D j) u) :=
      valuation_volume_eq_of_units O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [det_coordinate_derivations_eq_jacobian, chart_indicator_eq_one X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← hValEq]
    exact hfu
  · obtain ⟨b, hbMem44⟩ := exists_valuation_chart X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b hbMem44
    obtain ⟨w, hw, hwv⟩ := exists_integral_tuple_volume_bound O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [det_coordinate_derivations_eq_jacobian, chart_indicator_eq_zero X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.determinantValue u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.determinantValue u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem isSection_of_det_controlled (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m g) : X.CoordinateDomination B m 0 g := by
  classical
  intro O b hO hb hi
  have hValSpec := dvr_of_site_valuation_condition X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hPiNeZero : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O hValSpec (constants_mem_of_rat_mem X hq) π hπ
  rw [det_coordinate_derivations_eq_jacobian] at hw
  have hJacDetNeZero : base_scale_input (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ convolveMatrix X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hPiNeZero)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, IsValuationChart X O b ∧ IsAdapted X B O b
  · rw [chart_indicator_eq_one X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have hJacDetEq : base_scale_input (fun j => X.D j) (fun l => (w' l : X.K)) = base_scale_input (fun j => X.D j) fun l => (w l : X.K) := by
      unfold base_scale_input
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.determinantValue fun l => (w' l : X.K)) =
        O.valuation (base_scale_input (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← hJacDetEq]
      exact valuation_volume_eq_of_units O _ hv1
    have hFormNeZero : X.determinantValue (fun l => (w' l : X.K)) ≠ 0 := fun h0 => hJacDetNeZero (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), hFormNeZero, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hJacDetNeZero)))).2 hw
  · rw [chart_indicator_eq_zero X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := exists_log_det_uniformizer_bound O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) hJacDetNeZero
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have hValPowPos : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hPiNeZero))
    have hvu : O.valuation (volume3 (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ hValPowPos).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (base_scale_input (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (volume3 (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.determinantValue u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem is_algebraic_of_intermediate_le {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem exists_algebraic_controlledRatioField (hL : HasVolumeControlledRatios X B) : ∃ l, Algebra.IsAlgebraic (jacobianRatioField (coordinateDerivationsOverConstants X) (convolveMatrix X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have hfMem : ∀ i, HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m (f i) := fun i => det_controlled_of_volume_bound X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have hzSpec := transcendence_basis_over_constants X hz
  have hle : adjoin (constantField6 X) (Set.range z) ≤ jacobianRatioField (coordinateDerivationsOverConstants X) (convolveMatrix X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, hfMem _, hfMem _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (constantField6 X) (Set.range z)) X.K := hzSpec.isAlgebraic_field
  exact ⟨m, is_algebraic_of_intermediate_le hle⟩

theorem chart_indicator_eq_one_of_inv_mem {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : convolveMatrix X B O = 1 := by
  refine chart_indicator_eq_one X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact valuation_eq_one_of_mem_inv_mem5 hj hmem (hO _ (Set.mem_insert _ _))

theorem exists_independent_controlled_ratios {m : ℕ} (h : adjoin (constantField6 X) {a | ∃ g g', HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m g ∧
    HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m (g i)) ∧
      (∀ i, HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m g ∧ HasJacobianValuationBound (coordinateDerivationsOverConstants X) (convolveMatrix X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (constantField6 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (constantField6 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, htSub, ht⟩ := exists_isTranscendenceBasis_subset (R := constantField6 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (transcendence_basis_over_constants X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (constantField6 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => htSub (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem ordered_levels_from_controlled_ratios : OrderedLevelsFromControlledRatios := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (constantField6 X) X.K (X.x ∘ X.T) (coordinateDerivationsOverConstants X) (fg_top_over_constants X) (mem_bot_of_algebraic_over_constants X)
    (transcendence_basis_over_constants X X.basis) (constant_derivations_matrix_eq_one X) (convolveMatrix X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => chart_indicator_eq_one_of_inv_mem X B hj O fun t ht => hO t (by simpa using ht)) (exists_algebraic_controlledRatioField X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := exists_independent_controlled_ratios X B hgen
  have hNonzero : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.CoordinateDomination B (m₀ X.n) 0 (g i) := fun i =>
    isSection_of_det_controlled X B hn (hm₀ _) (hNonzero i).1 (hg i)
  have hr' : ∀ i, X.CoordinateDomination B (m₀ X.n) 0 (g' i) := fun i =>
    isSection_of_det_controlled X B hn (hm₀ _) (hNonzero i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.CoordinateDomination B (m₀ X.n) 0 (a j)) →
      X.CoordinateDomination B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using CoordinateDomination.abelianProd (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (hNonzero j).2]
      · simp
    rw [this]
    exact hind

end ArithmeticCore.DoubleExpInput
