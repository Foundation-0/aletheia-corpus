/- Reading edition
Defines auxiliary difference polynomials and tangent data for shifted points, proves
degree, height and place lemmas, then combines a height realization hypothesis with a
fibre bound to derive a cell estimate.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open NumberField Height Real Module MvPolynomial IsDedekindDomain ArithmeticCore.ReciprocalDifferenceHeights ArithmeticCore.ProjectiveVanishingOrders ArithmeticCore.V.Vojta
  ArithmeticResults.RelativeHeightBounds ArithmeticResults.UniformPowerValues

namespace LocalClusterHeightEstimate

abbrev AuxVarIndex (k n : ℕ) : Type := (Fin (k + 2) × Fin (k + 2)) ⊕ Fin (k + 2) ⊕ Fin n

def clusterDifferencePoly (k n : ℕ) (a : Fin (k + 2)) : MvPolynomial (AuxVarIndex k n ⊕ Unit ⊕ Fin (k + 2)) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) - X (.inl (.inr (.inl a)))

variable {L : Type} [Field L] {k n : ℕ}

def scalar_descends (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ : L) : AuxVarIndex k n → L :=
  Sum.elim (fun p => prependZero ρ p.1 - prependZero ρ p.2) (Sum.elim (fun a => x₀ - prependZero ρ a) z)

def trivialAbelianVariety (ρ : Fin (k + 1) → L) (x₀ x : L) : Unit ⊕ Fin (k + 2) → L :=
  Sum.elim (fun _ => x - x₀) (fun a => x - prependZero ρ a)

def unitConstants (L : Type) [Field L] (k : ℕ) : Unit → Unit ⊕ Fin (k + 2) → L := fun _ _ => 1

theorem det_tangent_eq_inv (y : Unit ⊕ Fin (k + 2) → L) (I : Unit → Unit ⊕ Fin (k + 2)) :
    tangentLogMinor y (unitConstants L k) I = (y (I ()))⁻¹ := by
  rw [tangentLogMinor, Matrix.det_unique]
  simp [unitConstants]

theorem line_estimates_bounded {g : ℕ} (hg : 4 ≤ g) (a : Fin (k + 2)) : Bounded2 g (clusterDifferencePoly k n a) := by
  constructor
  · have h1 := totalDegree_sub (X (.inr (.inr a)) - X (.inr (.inl ())) : MvPolynomial (AuxVarIndex k n ⊕ Unit ⊕ Fin (k + 2)) ℤ)
      (X (.inl (.inr (.inl a))))
    have h2 := totalDegree_sub (X (.inr (.inr a)) : MvPolynomial (AuxVarIndex k n ⊕ Unit ⊕ Fin (k + 2)) ℤ) (X (.inr (.inl ())))
    simp only [totalDegree_X] at h1 h2
    unfold clusterDifferencePoly
    omega
  · have hs : (clusterDifferencePoly k n a).support ⊆ {Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
        Finsupp.single (.inl (.inr (.inl a))) 1} := by
      intro m hm
      have h := support_sub _ _ _ hm
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp (support_sub _ _ _ h) with h | h <;> simp_all [support_X]
      · simp_all [support_X]
    have hc : ∀ m, ((clusterDifferencePoly k n a).coeff m).natAbs ≤ 3 := by
      intro m
      simp only [clusterDifferencePoly, coeff_sub, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (clusterDifferencePoly k n a).support, ((clusterDifferencePoly k n a).coeff m).natAbs
        ≤ ∑ m ∈ ({Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
          Finsupp.single (.inl (.inr (.inl a))) 1} : Finset _), ((clusterDifferencePoly k n a).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ ≤ 3 * 3 := by
          refine (Finset.sum_le_card_nsmul _ _ 3 fun m _ => hc m).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right 3 Finset.card_le_three
      _ ≤ 2 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)

theorem line_tangent_compatible (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ x : L) :
    IsRegularPointWithTangentBasis (clusterDifferencePoly k n) (scalar_descends ρ z x₀) (trivialAbelianVariety ρ x₀ x) (unitConstants L k) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · simp [clusterDifferencePoly, scalar_descends, trivialAbelianVariety]
  · have : (Matrix.of fun i j => aeval (Sum.elim (scalar_descends ρ z x₀) (trivialAbelianVariety ρ x₀ x))
        (pderiv (.inr (.inr j)) (clusterDifferencePoly k n i))) = 1 := by
      ext i j
      simp [clusterDifferencePoly, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · simp [unitConstants]
  · simp [unitConstants, clusterDifferencePoly, pderiv_X, Pi.single_apply]


theorem natDegree_uniqueAlgEquiv_le (H : MvPolynomial Unit L) : (uniqueAlgEquiv L Unit H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [uniqueAlgEquiv_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf () hd).trans (degreeOf_le_totalDegree H ()))

theorem hasDenseRange_of_card_gt (ρ : Fin (k + 1) → L) (x₀ : L) (X : Finset L) (N : ℕ) (hN : N < X.card) :
    HasDenseRange N ((fun x => (trivialAbelianVariety ρ x₀ x, unitConstants L k)) '' (X : Set L)) := by
  classical
  intro H hH hIndexWeightEq
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  set P := uniqueAlgEquiv L Unit H with hPEq
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv L Unit).injective).mpr hH
  have hShiftedRoots : ∀ x ∈ X, P.IsRoot (x - x₀) := by
    intro x hx
    have h0 := imported_bound_spec _ ⟨x, hx, rfl⟩
    have e := eval₂_const_uniqueAlgEquiv (f := H) (φ := RingHom.id L) (a := x - x₀)
    simp only [Polynomial.IsRoot, Polynomial.eval]
    rw [e]
    simpa [trivialAbelianVariety] using h0
  have hsub : X.image (· - x₀) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hShiftedRoots x hx))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have h3 : P.natDegree ≤ H.totalDegree := natDegree_uniqueAlgEquiv_le H
  omega

theorem logHeight_cons_zero_le {ρ : Fin (k + 1) → L} {J : ℝ} [NumberField L] (hIndexJ : 0 ≤ J)
    (hρ : ∀ j, logHeight₁ (ρ j) ≤ J) (a : Fin (k + 2)) : logHeight₁ (prependZero ρ a) ≤ J := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [prependZero] using hIndexJ
  · simpa [prependZero] using hρ j

theorem logHeight_sub_le2 [NumberField L] {J : ℝ} (hIndexWeightEq : finrank ℚ L ≤ n) (hIndexJ : 1 ≤ J) {u v : L}
    (hu : logHeight₁ u ≤ J) (hWitness : logHeight₁ v ≤ J) : logHeight₁ (u - v) ≤ (n + 2) * J := by
  have h := logHeight₁_sub_le u v
  rw [totalWeight_eq_finrank] at h
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : (finrank ℚ L : ℝ) * Real.log 2 ≤ n * J :=
    mul_le_mul (by exact_mod_cast hIndexWeightEq) (hLogTwoLeOne.trans hIndexJ) (Real.log_nonneg (by norm_num)) (by positivity)
  nlinarith

theorem place_eq_one_iff_order_zero [NumberField L] (w : FinitePlace L) {y : L} (hy : y ≠ 0) :
    w y = 1 ↔ projectiveVanishingOrder (FinitePlace.maximalIdeal w) y = 0 := by
  have hValuationYNeZero : (FinitePlace.maximalIdeal w).valuation L y ≠ 0 := by simpa using hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _))]
  constructor
  · intro h
    simp only [projectiveVanishingOrder, h, WithZero.log_one, neg_zero]
  · intro h
    have h' : WithZero.log ((FinitePlace.maximalIdeal w).valuation L y) = 0 := by simpa [projectiveVanishingOrder] using h
    rw [← WithZero.exp_log hValuationYNeZero, h', WithZero.exp_zero]

theorem finsum_bound_of_restricted_sum [NumberField L] {A E : ℝ} {F : FinitePlace L → ℝ} {c : FinitePlace L → Prop}
    {dec : DecidablePred c} (h : A + ∑ᶠ w, (F w - if c w then ArithmeticCore.V.importedCharts.logNorm2 w else 0) ≤ E)
    (S : Set (HeightOneSpectrum (𝓞 L))) {U : Set (FinitePlace L)} (hU : U.Finite) (hF : ∀ w, F w ≠ 0 → w ∈ U)
    (hc : ∀ w, c w → w ∈ U ∧ FinitePlace.maximalIdeal w ∈ S)
    (hS : ∀ w, FinitePlace.maximalIdeal w ∈ S → w ∈ U) : A + ∑ᶠ w, F w ≤ placeLogNormSum S + E := by
  have hG : ∀ w, (if c w then ArithmeticCore.V.importedCharts.logNorm2 w else 0) ≠ 0 → w ∈ U := by
    intro w hw
    by_cases hCw2 : c w
    · exact (hc w hCw2).1
    · simp [hCw2] at hw
  rw [finsum_sub_distrib (hU.subset hF) (hU.subset hG)] at h
  have hI : ∀ w : FinitePlace L, (if c w then ArithmeticCore.V.importedCharts.logNorm2 w else 0) ≤
      S.indicator logNorm2 (FinitePlace.equivHeightOneSpectrum w) := by
    intro w
    by_cases hCw2 : c w
    · simp only [hCw2, ↓reduceIte, FinitePlace.equivHeightOneSpectrum_apply, Set.indicator_of_mem (hc w hCw2).2]
      rfl
    · simp only [hCw2, ↓reduceIte]
      exact Set.indicator_nonneg (fun v _ => Real.log_natCast_nonneg _) _
  have hle : ∑ᶠ w, (if c w then ArithmeticCore.V.importedCharts.logNorm2 w else 0) ≤ placeLogNormSum S := by
    calc _ ≤ ∑ᶠ w, S.indicator logNorm2 (FinitePlace.equivHeightOneSpectrum w) :=
          finsum_le_finsum (hU.subset hG) (hU.subset fun w hw => hS w (Set.mem_of_indicator_ne_zero hw)) hI
      _ = ∑ᶠ v, S.indicator logNorm2 v := finsum_comp_equiv _
      _ = placeLogNormSum S := (finsum_mem_def _ _).symm
  linarith

end LocalClusterHeightEstimate

open LocalClusterHeightEstimate in
theorem cellEstimate_of_fibre (hHeightPlace : HeightPlaceRealization) (G : ℕ → ℕ) (fibre : BoundedDegreeDenseHeightBound G) : LocalClusterHeightEstimate G := by
  intro k n g J θ L _ _ ρ z w₀ x₀ X hKLeN hL hg hIndexJ hθ hThetaLe hρ hRhoHeight hEvalZero hEvalNeZero hx₀ hX hcard
  classical
  have hIndexCardLeG : Fintype.card (AuxVarIndex k n ⊕ Unit ⊕ Fin (k + 2)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨p, hpT, hp⟩ := fibre g (AuxVarIndex k n) Unit (Fin (k + 2)) (clusterDifferencePoly k n) hIndexCardLeG
    (fun a => line_estimates_bounded (by nlinarith) a) L (hL.1.trans (by nlinarith)) (scalar_descends ρ z x₀)
    ((fun x => (trivialAbelianVariety ρ x₀ x, unitConstants L k)) '' (X : Set L)) (by rintro _ ⟨x, -, rfl⟩; exact line_tangent_compatible ρ z x₀ x)
    (hasDenseRange_of_card_gt ρ x₀ X _ hcard)
  obtain ⟨x, hXMem, rfl⟩ := hpT
  refine ⟨x, hXMem, ?_⟩
  obtain ⟨hxr, hxx₀, hxh, hcell⟩ := hX x hXMem
  have hRootDiffNeZero : ∀ a, x - prependZero ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
  have hXDiffNeZero : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  obtain ⟨maxInvIndex, bL, hH⟩ := hHeightPlace L (k + 1) (fun a => (x - prependZero ρ a)⁻¹) (fun a => inv_ne_zero (hRootDiffNeZero a))
  let a' : InfinitePlace L → Unit → Unit ⊕ Fin (k + 2) :=
    fun w => if w = w₀ then fun _ => .inl () else fun _ => .inr (maxInvIndex w)
  let b' : FinitePlace L → Unit → Unit ⊕ Fin (k + 2) := fun w _ => .inr (bL w)
  have ha' : ∀ w, tangentLogMinor (trivialAbelianVariety ρ x₀ x) (unitConstants L k) (a' w) ≠ 0 := by
    intro w
    rw [det_tangent_eq_inv]
    simp only [a']
    split_ifs <;> simp [trivialAbelianVariety, hXDiffNeZero, hRootDiffNeZero]
  have hb' : ∀ w, tangentLogMinor (trivialAbelianVariety ρ x₀ x) (unitConstants L k) (b' w) ≠ 0 := by
    intro w
    rw [det_tangent_eq_inv]
    simp [b', trivialAbelianVariety, hRootDiffNeZero]
  have key := hp a' b' ha' hb'
  simp only [det_tangent_eq_inv, b', trivialAbelianVariety, Sum.elim_inr] at key
  have hinf : ∑ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - prependZero ρ (maxInvIndex w))⁻¹) - log θ ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) *
        log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - prependZero ρ a) (a' w ()))⁻¹) := by
    have hInfiniteLogSum : ∀ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - prependZero ρ (maxInvIndex w))⁻¹) +
        (if w = w₀ then -log θ else 0) ≤
        (w.mult : ℝ) * log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - prependZero ρ a) (a' w ()))⁻¹) := by
      intro w
      by_cases hw : w = w₀
      · have hA : 0 < w (x - x₀) := w.pos_iff.mpr hXDiffNeZero
        have hB : 0 < w (x - prependZero ρ (maxInvIndex w)) := w.pos_iff.mpr (hRootDiffNeZero _)
        have hl : log (w (x - x₀)) ≤ log θ + log (w (x - prependZero ρ (maxInvIndex w))) := by
          rw [← Real.log_mul hθ.ne' hB.ne']
          exact Real.log_le_log hA (hw ▸ hcell _)
        have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
        have hlt : log θ ≤ 0 := Real.log_nonpos hθ.le hThetaLe
        simp only [a', hw, ite_true, Sum.elim_inl, map_inv₀, Real.log_inv]
        rw [← hw]
        nlinarith
      · simp [a', hw]
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hInfiniteLogSum w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w₀] at hsum
    simpa [sub_eq_add_neg] using hsum
  set U : Set (FinitePlace L) := ⋃ a, Function.mulSupport fun w : FinitePlace L => w (x - prependZero ρ a) with hUDef2
  have hU : U.Finite := Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (hRootDiffNeZero a)
  have hPlaceMemU : ∀ w (a : Fin (k + 2)), w (x - prependZero ρ a) ≠ 1 → w ∈ U := fun w a h =>
    Set.mem_iUnion.mpr ⟨a, Function.mem_mulSupport.mpr h⟩
  have hfin := finsum_bound_of_restricted_sum key (pointDifferencePlaces ρ x \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀ ∪ coordinatePrimeSupport z)) hU ?_ ?_ ?_
  rotate_left
  · intro w hw
    refine hPlaceMemU w (bL w) fun h1 => hw ?_
    rw [map_inv₀, h1, inv_one, Real.log_one]
  · rintro w ⟨rootIndex, -, hs⟩
    refine ⟨hPlaceMemU w _ hs, ⟨bL w, fun h0 => hs ((place_eq_one_iff_order_zero w (hRootDiffNeZero _)).mpr h0)⟩, ?_⟩
    simp only [Set.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, hab, hNe83⟩
      have hnz : prependZero ρ a - prependZero ρ b ≠ 0 := sub_ne_zero.mpr (hρ.2.ne hab)
      exact hNe83 ((place_eq_one_iff_order_zero w hnz).mp (rootIndex (.inl (a, b)) hnz))
    · rintro ⟨a, hNe83⟩
      have hnz : x₀ - prependZero ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
      exact hNe83 ((place_eq_one_iff_order_zero w hnz).mp (rootIndex (.inr (.inl a)) hnz))
    · rintro ⟨j, hNe83⟩
      by_cases hz : z j = 0
      · exact hNe83 (by simp [hz, projectiveVanishingOrder])
      · exact hNe83 ((place_eq_one_iff_order_zero w hz).mp (rootIndex (.inr (.inr j)) hz))
  · rintro w ⟨⟨a, hNe83⟩, -⟩
    exact hPlaceMemU w a fun h1 => hNe83 ((place_eq_one_iff_order_zero w (hRootDiffNeZero a)).mp h1)
  have hr := logHeight_cons_zero_le (by linarith) hRhoHeight
  have hcf : ∀ j, logHeight₁ (scalar_descends ρ z x₀ j) ≤ (n + 2) * J := by
    rintro (⟨a, b⟩ | a | j)
    · exact logHeight_sub_le2 hL.1 hIndexJ (hr a) (hr b)
    · exact logHeight_sub_le2 hL.1 hIndexJ hEvalNeZero (hr a)
    · have := hEvalZero j
      simp only [scalar_descends, Sum.elim_inr]
      nlinarith
  have hq : ∀ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - prependZero ρ a) l) ≤ (n + 2) * J := by
    rintro (_ | a)
    · exact logHeight_sub_le2 hL.1 hIndexJ hxh hEvalNeZero
    · exact logHeight_sub_le2 hL.1 hIndexJ hxh (hr a)
  have hs1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) => hcf j
  have hSumLeCardMul := Finset.sum_le_card_nsmul Finset.univ _ _ fun l (_ : l ∈ Finset.univ) => hq l
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul] at hs1 hSumLeCardMul
  push_cast at hs1 hSumLeCardMul
  have hKCastLeN : (k : ℝ) ≤ n := by exact_mod_cast hKLeN
  have hCountLeSquare : ((k + 2) * (k + 2) + (k + 2 + n) + (1 + (k + 2)) : ℝ) ≤ (n + 4) ^ 2 := by nlinarith
  have hMulJNonneg : (0 : ℝ) ≤ (n + 2) * J := by positivity
  set S1 := ∑ j, logHeight₁ (scalar_descends ρ z x₀ j) with hS1
  set diffHeightSum := ∑ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - prependZero ρ a) l) with hS2
  have hsum : S1 + diffHeightSum ≤ (n + 4) ^ 2 * ((n + 2) * J) := by
    have := mul_le_mul_of_nonneg_right hCountLeSquare hMulJNonneg
    nlinarith
  have hA : S1 + diffHeightSum + log |(discr L : ℝ)| ≤ (n + 4) ^ 3 * J := by
    have h2 : (1 : ℝ) ≤ 2 * (n + 4) ^ 2 := by nlinarith
    nlinarith [hL.2]
  have hg0 : (0 : ℝ) < g := by
    have : 0 < g := lt_of_lt_of_le (by positivity) hg
    exact_mod_cast this
  have hE : 1 / ((g : ℝ) + 1) * (S1 + diffHeightSum) + log |(discr L : ℝ)| / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / g := by
    have e1 : 1 / ((g : ℝ) + 1) * (S1 + diffHeightSum) + log |(discr L : ℝ)| / ((g : ℝ) + 1) =
        (S1 + diffHeightSum + log |(discr L : ℝ)|) / ((g : ℝ) + 1) := by ring
    have hN : (0 : ℝ) ≤ (n + 4) ^ 3 * J := mul_nonneg (by positivity) (by linarith)
    rw [e1]
    calc (S1 + diffHeightSum + log |(discr L : ℝ)|) / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / ((g : ℝ) + 1) := by gcongr
      _ ≤ (n + 4) ^ 3 * J / g := div_le_div_of_nonneg_left hN hg0 (by linarith)
  have hc : reciprocalDifferenceHeight ρ x = logHeight fun a => (x - prependZero ρ a)⁻¹ := rfl
  rw [hc, hH]
  linarith
end ArithmeticResults.IntegralPointCounting
