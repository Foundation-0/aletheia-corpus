/- Reading edition
Combines reconstruction of marked forms over rational subalgebras with complex evaluation
estimates and a logarithmic mass bound to derive the weighted form conclusion.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Cone ArithmeticModel Genus2 ArithmeticCore.Hyperbolic2

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev chartAlgHom {R : Subalgebra ℚ K} (φ : ComplexPoint R) : R →ₐ[ℚ] ℂ := φ

private def restrictToComplex {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : ComplexPoint R') : R →+* ℂ :=
  ((chartAlgHom φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma val_eq_apply2 {R : Subalgebra ℚ K} (φ : ComplexPoint R) {a : K} (h : a ∈ R) : φ.val a = chartAlgHom φ ⟨a, h⟩ := by
  simp only [ComplexPoint.val, h, ↓reduceDIte]

private lemma restrictToComplex_apply {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : ComplexPoint R') (a : R) :
    restrictToComplex hle φ a = φ.val (a : K) := by
  rw [val_eq_apply2 φ (hle a.2)]
  rfl

private lemma val_ne_zero_of_inv_mem {R : Subalgebra ℚ K} (φ : ComplexPoint R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (chartAlgHom φ) e
  rw [map_mul, map_one, ← val_eq_apply2 φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma val_div_aeval {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : ComplexPoint R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => chartAlgHom φ (y p) := funext fun p => val_eq_apply2 φ (hx p)
  have hValEq14 : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [hValEq14 s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [hValEq14, hValEq14]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [val_eq_apply2 φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [hValEq14])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (chartAlgHom φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma val_div_eq_of_agree_on_coordinates {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : ComplexPoint R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [val_div_aeval x hx r s hs, val_div_aeval x hx r s hs, funext h]

end Points

private lemma countable_of_fg_rat_subalgebra {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma effectiveForm_mono {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {β β' : X → ℝ} (h : U.Vojta β)
    (hle : U.Le β β') : U.Vojta β' := by
  obtain ⟨k, hk, f, ⟨hFirst, hSecond, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨hFirst, hSecond, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma projectiveLevelBound_pos2 {Q : System} (hQ : Q.BoxEstimates) (c : ℕ) : 0 < Q.valuationExponent c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma small_is_unit_in_rat_subalgebra {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma coordinate_map6 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : PointedFiltration R g n) (ρ : R →+* R')
    (q : PointedFiltrationCoord n) : (M.map ρ).coordinate9 q = ρ (M.coordinate9 q) := by
  rcases q with q | q <;> rfl

private lemma isForm_map2 (additionLawsExistIff : MarkedBasisChangeProperties) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : PointedFiltration R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.IsForm2 S) (ρ : R →+* R') : (M.map ρ).IsForm2 S := by
  refine ⟨⟨BaseChange.isStandard_map2 ρ h.1.1, fun j w hw => ?_, BaseChange.matched_generated_map ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((additionLawsExistIff R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma exists_marked_form_over_subalgebra (additionLawsExistIff : MarkedBasisChangeProperties) (table : ValuationSubringModelDescent) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → PointedFiltrationCoord n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : MarkedSystemPresentation g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.IsPoint2 x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : PointedFiltration R g n, M.IsForm2 S₀ ∧ M.coordinate9 ∘ co = x' := by
  obtain ⟨M, hM, hMSpec⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := small_is_unit_in_rat_subalgebra R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, hM0Mem, hM0Spec⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.coordinate9 (co p) = (M.coordinate9 ∘ co) p from rfl, hMSpec, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact isForm_map2 additionLawsExistIff hg hM0Mem e
  · have := congrArg (fun E : PointedFiltration K g n => E.coordinate9 (co p)) hM0Spec
    simp only [coordinate_map6] at this
    rw [show M.coordinate9 (co p) = (M.coordinate9 ∘ co) p from rfl, hMSpec, ← hx' p] at this
    rw [Function.comp_apply, coordinate_map6]
    exact this

section GoodModelExistence
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : BranchedDomain (ComplexPoint R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma normSq_pos_of_exists_ne_zero (φ : ComplexPoint R) {len : ℕ} (v : Fin len → K) (hWitness : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (hNonzero : ∃ l, v l ≠ 0) : 0 < normSq2 (φ.evalFamily v) := by
  obtain ⟨l, hl⟩ := hNonzero
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (val_ne_zero_of_inv_mem φ hl (hWitness l).1 (hWitness l).2)) 2⟩

private lemma upper_level_functions_bounded (hU : IsGoodAnalyticModel U ξ D) (P : RepresentsUpperLevels K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hNonzero : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.IsLogSumOfSquares (P.logNormSq i) :=
  ⟨P.len, fun l => ComplexPoint.val (P.w i l), fun l => hU.hData27 _ (hw i l).1,
    fun φ _ => ⟨normSq_pos_of_exists_ne_zero φ (P.w i) (hw i) (hNonzero i), rfl⟩⟩

private lemma theta_nonneg_of_dominates (hU : IsGoodAnalyticModel U ξ D) (P : RepresentsUpperLevels K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hNonzero : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, Dominates2 ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.bounds2 (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := normSq_pos_of_exists_ne_zero φ (P.w 2) (hw 2) (hNonzero 2)
  have h3 := normSq_pos_of_exists_ne_zero φ (P.w 3) (hw 3) (hNonzero 3)
  have hle : normSq2 (φ.evalFamily (P.w 3)) ≤ (∑ l, B l) * normSq2 (φ.evalFamily (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, RepresentsUpperLevels.θ, Pi.sub_apply, RepresentsUpperLevels.logNormSq]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end GoodModelExistence

private lemma val_zero2 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  unfold ComplexPoint.val
  split_ifs
  · exact map_zero (chartAlgHom φ)
  · rfl

private lemma val_pow2 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : ComplexPoint R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [ComplexPoint.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (chartAlgHom φ) ⟨a, ha⟩ k

private lemma disjoint_support_of_system_point {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → PointedFiltrationCoord n}
    {cell : Fin Q.r → Finset ℕ} (hD : MarkedSystemPresentation g n S₀ Q co cell) {R : Type} [CommRing R] {M : PointedFiltration R g n}
    (hM : M.IsForm2 S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (hCompat79 : Q.IsPoint2 (ρ ∘ M.coordinate9 ∘ co)) : (M.map ρ).IsAdmissible4 := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := hCompat79.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.coordinate9 ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.coordinate9 ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.coordinate9 ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma log_norm_sq_le_log_mass_add {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → PointedFiltrationCoord n}
    {cell : Fin Q.r → Finset ℕ} (hD : MarkedSystemPresentation g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : PointedFiltration R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.coordinate9 (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (hWitness : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (hUnit29 : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (hNonzero : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : ComplexPoint R', Real.log (normSq2 (φ.evalFamily v)) ≤ Real.log (M.map (restrictToComplex hle φ)).mass2 + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (coordinateBox g n).filter (fun q => 0 < q.lossWeight),
      0 ≤ ‖(M.map (restrictToComplex hle φ)).coordinate9 q‖ ^ (2 * (small g / q.lossWeight.toNat)) := fun _ _ => by positivity
  have hNormSqLe : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (restrictToComplex hle φ)).mass2 := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, val_zero2, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := hWitness ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (coordinateBox g n).filter (fun q => 0 < q.lossWeight) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (coordinateBox g n : Set (PointedFiltrationCoord n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (restrictToComplex hle φ)).coordinate9 (co p) = φ.val (x p) := by
      rw [coordinate_map6, ← hC p, ← restrictToComplex_apply hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.coordinate9 (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [val_pow2 φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.weightEq2.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := hNonzero
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := val_ne_zero_of_inv_mem φ hl₀ (hUnit29 l₀).1 (hUnit29 l₀).2
    positivity
  have hNormSqEq : normSq2 (φ.evalFamily v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have hTermLe : ‖φ.val (v l₀)‖ ^ 2 ≤ normSq2 (φ.evalFamily v) := by
    rw [hNormSqEq]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have hSumLe : normSq2 (φ.evalFamily v) ≤ len * (M.map (restrictToComplex hle φ)).mass2 := by
    rw [hNormSqEq]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (restrictToComplex hle φ)).mass2 :=
          Finset.sum_le_sum fun l _ => hNormSqLe l
      _ = len * (M.map (restrictToComplex hle φ)).mass2 := by simp
  have hM : 0 < (M.map (restrictToComplex hle φ)).mass2 := lt_of_lt_of_le hpos (hNormSqLe l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos hTermLe) hSumLe

theorem weighted_form_from_model_estimates : WeightedFormEstimateReduction := by
  intro fieldInputs additionLawsExistIff table boxEstimates reindexPullback auxStatement tower frameNorm g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.BoxEstimates := boxEstimates g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, hRData, hx', hCoordSpec, hFourth⟩ := reindexPullback Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, hCoordEq17⟩ := exists_marked_form_over_subalgebra additionLawsExistIff table hg hD x hx R x' hx'
  have hm := projectiveLevelBound_pos2 hQ c
  let P : RepresentsUpperLevels K := ⟨len, fun i l => (w i l : K), Q.valuationExponent c⟩
  have hRK := hCoordSpec K R.val.toRingHom
  have hNonzero : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, Dominates2 ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, hFourth, fun O _ => ?_⟩
  swap
  · have hSplit := ((hCoordSpec L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at hSplit
    exact ⟨fun a ha => (hSplit.1 a).1 ha, fun hg => hSplit.2.1 hg⟩
  classical
  have hu := small_is_unit_in_rat_subalgebra R g
  have : Countable R := countable_of_fg_rat_subalgebra hRData
  have hMappedCoordSpec : IsValuativeCertificate Q (M.coordinate9 ∘ co) w (Q.valuationExponent c) := hCoordEq17 ▸ hCoordSpec
  have hsmooth : M.IsGeometricallyNormal := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (disjoint_support_of_system_point hD hMf hu ρ (hMappedCoordSpec L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (disjoint_support_of_system_point hD hMf hu ρ (hMappedCoordSpec _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, hTower, hFinrankTower⟩ := tower g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := hRData
  refine ⟨hm, hNonzero, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.Vojta.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR hTRSub => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have hValEq14 : ∀ a : R, (fun φ => restrictToComplex hle φ a) = ComplexPoint.val (a : K) :=
    fun a => funext fun φ => restrictToComplex_apply hle φ a
  have hRegular : ∀ a : R, U.IsRegularFunction fun φ => restrictToComplex hle φ a := fun a => by
    rw [hValEq14]; exact hU.hData27 _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have hAux := auxStatement g n S₀ Q co cell hg hD R M len (Q.valuationExponent c) k w (ComplexPoint R') U (restrictToComplex hle) hMf hm
    hMappedCoordSpec hU.regular8.1 hRegular
  have hwt : ∀ i, lossWeight (restrictToComplex hle) (w i) = P.logNormSq i := fun i => funext fun φ => by
    simp only [lossWeight, RepresentsUpperLevels.logNormSq, restrictToComplex_apply]
    rfl
  have hψ : ((Q.valuationExponent c : ℝ)⁻¹ • (lossWeight (restrictToComplex hle) (w 0) - lossWeight (restrictToComplex hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : lossWeight (restrictToComplex hle) (w 2) - lossWeight (restrictToComplex hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at hAux
  have hcont : ∀ a : R, Continuous fun φ => restrictToComplex hle φ a := fun a => by
    rw [hValEq14]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : ComplexPoint R') (s : K) => φ.val s))
  have hh : ∀ φ, restrictToComplex hle φ h ≠ 0 := fun φ => by
    rw [restrictToComplex_apply]
    exact val_ne_zero_of_inv_mem φ (fun h' => hTower (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, hAMem, hASpec⟩ := hFinrankTower k (ComplexPoint R') U (restrictToComplex hle) P.ψ P.θ hcont hh hU.regular8 hRegular hAux
  have hWUnit : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := hTRSub
  have hVanish := upper_level_functions_bounded hU P hWUnit hNonzero
  have hPsiMem : U.IsAdmissibleFunction P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (hVanish 0)) (Submodule.subset_span (hVanish 1)))
  have hThetaMem : U.IsAdmissibleFunction P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (hVanish 2)) (Submodule.subset_span (hVanish 3))
  have hModel : ∀ φ, (M.map (restrictToComplex hle φ)).IsForm2 S₀ ∧ IsIntegrallyClosed (M.map (restrictToComplex hle φ)).ring :=
    fun φ => ⟨isForm_map2 additionLawsExistIff hg hMf _, (disjoint_support_of_system_point hD hMf hu _ (hMappedCoordSpec ℂ (restrictToComplex hle φ)).1).1⟩
  have hRegularMat : ∀ q, U.IsRegularFunction fun φ => (M.map (restrictToComplex hle φ)).coordinate9 q := fun q => by
    simp only [coordinate_map6]; exact hRegular (M.coordinate9 q)
  refine ⟨⟨A, hAMem, hASpec⟩, ?_, ?_⟩
  · intro Y _ V ι hV hMapC hCardIota hCoordBound hOptionEq
    have hb := fieldInputs.bounded k (ComplexPoint R') Y U V ι A P.ψ P.θ hU.regular8.1 hV.1 hMapC hCardIota hCoordBound hPsiMem hThetaMem
      (theta_nonneg_of_dominates hU P hWUnit hNonzero hdom) hAMem hASpec hOptionEq
    have hBounded := (fieldInputs.structureData4 k (ComplexPoint R') U hU.regular8.1).2 1 Y V ι hV.1 hMapC hCardIota hCoordBound
    obtain ⟨E, hE⟩ := (frameNorm g n 1 S₀ Y V (fun y => M.map (restrictToComplex hle (ι y))) (P.ψ ∘ ι) hg hV
      (hBounded.2.2.2 _ hPsiMem) (fun q => hBounded.2.1 _ (hRegularMat q)) (fun y _ => hModel (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, hBound124, -⟩ := (hAux (ι ∘ σ) (hBounded.1 σ hσ)).1
        exact ⟨N, e, C', hC', hBound124⟩)).2 rfl hb.1 hb.2
    have hxMem : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have hEval : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.coordinate9 (co p) := fun y hy p => by
      rw [← hE y hy, coordinate_map6, restrictToComplex_apply, ← hx' p, ← hCoordEq17]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [ComplexPoint.evalFamily, hrs]
      exact val_div_eq_of_agree_on_coordinates x hxMem (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [hEval y hy, hEval y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (frameNorm g n k S₀ (ComplexPoint R') U (fun φ => M.map (restrictToComplex hle φ)) P.ψ hg hU.regular8 hPsiMem hRegularMat
      (fun φ _ => hModel φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, hBound124, -⟩ := (hAux σ hσ).1
        exact ⟨N, e, C', hC', hBound124⟩)).1 ε hε
    obtain ⟨B, hB⟩ := log_norm_sq_le_log_mass_add hD hle M x (fun p => by rw [← hx' p, ← hCoordEq17]; rfl) (P.w 4) hFourth (hWUnit 4)
      (hNonzero 4)
    refine effectiveForm_mono hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.weightEq2.2, RepresentsUpperLevels.logNormSq]
    push_cast
    linarith

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
