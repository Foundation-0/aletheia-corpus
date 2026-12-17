/- Reading edition
Collects monotonicity and congruence lemmas for translated weight subspaces, filtered
degree bounds under polynomial evaluation, house estimates for number field integers, and
compatibility of scaled lifts of algebraic roots into Witt vectors.
-/

import P.NumberFields.C.ConstraintSubspacesAndDimensionGain
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights
import P.Arithmetic.W.WittEvaluationAndCoordinateWeights

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace TranslatedAboveMono

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem indicator_weight_mono_of_subset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicatorWeight2 T l ≤ indicatorWeight2 T' l := by
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem translated_weight_above_mono {dep : ι → ℕ} {y : CoordinateFamily p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    translatedWeightAbove dep K y ω θ ≤ translatedWeightAbove dep K y ω' θ :=
  fun _ hQ => mem_weight_gt_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_gt_iff.1 hQ a ha) (indexWeight_mono h a)

theorem translated_weight_above_congr [Fintype ι] {dep : ι → ℕ} {y y' : CoordinateFamily p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    translatedWeightAbove dep K y (indicatorWeight2 T) θ = translatedWeightAbove dep K y' (indicatorWeight2 T) θ := by
  refine vanishing_eq_of_truncate_eq fun l hl => AdditionPullback.truncate_eq_iff_coeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [indicatorWeight2, h'])

end TranslatedAboveMono

open TranslatedAboveMono in
theorem translated_above_mono_holds : TranslatedAboveMono := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [translated_weight_above_congr h]
  exact translated_weight_above_mono (indicator_weight_mono_of_subset hT)

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2

namespace CopyIndexWeightBounds
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem weight_filtration_witt_degree_bound_eval [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittAuxiliary.HasWittDegreeBound
        (weightFiltration p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) n T) γ m (u i))
    {P : MvPolynomial σ (ResidueClosureWittVectors p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  have hSupport : ∀ s : Finset σ, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  have hc : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittAuxiliary.C_mem_weightFiltration _ _
  refine (hc.mul (hSupport a.support)).mono (SevenSlotEmbedding.filtration_mono (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem ev_monomial_mem_weight_at_most3 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : WittMultiIndex (fun _ : κ => n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1) ∈
      weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) l) := fun l => by
    have h := genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (substitutedWittFamily p (m + 1) ρ c) := fun c => by
    have h := weight_filtration_witt_degree_bound_eval zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : PrimeCoordinates.PrimeFieldClosure p)) ∈ weightAtMost p (fun _ : κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
      (indexWeight p 1 B) := by
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SevenSlotEmbedding.ev_mem_weightAtMost (fun _ => le_rfl) hz hA

end CopyIndexWeightBounds

theorem copy_index_weight_bounds_hold : CopyIndexWeightBounds := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact copy_index_mem_weight_le (frobeniusLift_mem_weightAtMost3 hn _ h1)
  · intro B
    exact copy_index_mem_weight_le (CopyIndexWeightBounds.ev_monomial_mem_weight_at_most3 ρ hρ hn B)

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace CoordDifferenceBounds

theorem mem_join_expressions2 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ResidueClosureWittVectors p} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (x₀ : LatticeExpression (Constraint ι V))
    (l : List (LatticeExpression (Constraint ι V)))
    (h0 : q ∈ expressionSubspace p dep N y x₀) (hl : ∀ w ∈ l, q ∈ expressionSubspace p dep N y w) :
        q ∈ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ expressionSubspace p dep N y a ⊓ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem coordinate_depth_le_succ : ∀ t : AuxiliaryBounds ι κ Unit s, coordinateDepth ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold coordinateDepth
  split <;> omega

theorem coord_difference_neg_degree_bound [Fintype ι] [Fintype κ] (i : Fin s) (y : CoordinateFamily p (AuxiliaryBounds ι κ Unit s) (PrimeCoordinates.PrimeFieldClosure p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots2 κ i) y) (-1) m
      (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := sub_const_vanishing_degree_bound (dep := coordinateDepth ι κ Unit (m + 1) s) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1)
      (stageSlots2 κ i)
    y (.inl l : AuxiliaryBounds ι κ Unit s) (show m < coordinateDepth ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := sub_const_vanishing_degree_bound (dep := coordinateDepth ι κ Unit (m + 1) s) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1)
      (stageSlots2 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ Unit s)
    (show m < coordinateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [Filtration12.original_mem_stage_slots, Filtration12.copy_mem_stage_slots, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - coordinateDepth ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - coordinateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (wittVariables p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inl l) -
          CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) y (.inl l)) -
        (wittVariables p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [coordDifferenceWitt, extendedWittVariables, CoordinateFamily.map, hy]
    abel
  rw [key]
  exact Filtration12.witt_degree_bound_sub2 hm hc

theorem lifted_witt_point_spec [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → ResidueClosureWittVectors p)
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (vertexInputBound ι n s k + 1)) (l : ι) :
    vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [vertexWittFamily, CoordinateFamily.iterateFrobenius2, inputTupleValue, coordinateDepth]

end CoordDifferenceBounds

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open MvPolynomial NumberField HeightElimination

namespace LogHouseEvalBound

variable {F : Type} [Field F] [NumberField F]

theorem house_le_exp_div_of_mul_log_house_le {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * logHouse c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : logHouse c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (logHouse c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (logHouse c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem integralSize_natCast (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem card_support_le_pow_of_sum_le {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end LogHouseEvalBound

open LogHouseEvalBound in
theorem log_house_eval_bound_holds : LogHouseEvalBound := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨hSFirst, hc⟩ := hS
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (HeightElimination.logHouse_nonneg2 _)) (hc 0)
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := card_support_le_pow_of_sum_le ρ hι hsum
  have hHouseLe : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [integralSize_natCast]
          exact mul_le_mul (house_le_exp_div_of_mul_log_house_le hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJNonneg (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hSizeLe : logHouse (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold logHouse
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hHouseLe)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hBPowNe : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hProdNe : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 hBPowNe
  have hExpNe : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hProdNe hExpNe, Real.log_mul n1 hBPowNe, Real.log_pow, Real.log_pow, Real.log_exp] at hSizeLe
  have hBTwoNe : ((B : ℝ) + 2) ≠ 0 := by positivity
  have hkOneNe : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul hBTwoNe hkOneNe]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hkNonneg (sub_nonneg.2 lc), la, lb, lc]

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2

namespace ScaledLiftCompatibility

theorem pow_mul_prod_eq_prod_scaled_pow {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem is_unit_prime_cast_of_ne {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : ResidueClosureWittVectors p) := by
  have : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : ResidueClosureWittVectors p).coeff 0 = (q : PrimeCoordinates.PrimeFieldClosure p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem cast_pow_mul_iterate_frobenius {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : ResidueClosureWittVectors p) :
    (q : ResidueClosureWittVectors p) ^ a * (⇑(WittVector.frobenius (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)))^[m] ((q : ResidueClosureWittVectors p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem eval_map_eq_zero_of_scaled_root {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* ResidueClosureWittVectors p) (q : ℕ) (hq : IsUnit (q : ResidueClosureWittVectors p)) (hQNeZero24 : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → ResidueClosureWittVectors p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : ResidueClosureWittVectors p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with hDDef
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hNSpec
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hNSpec, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), pow_mul_prod_eq_prod_scaled_pow (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ hQNeZero24)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : ResidueClosureWittVectors p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hNSpec, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : ResidueClosureWittVectors p) ^ D), pow_mul_prod_eq_prod_scaled_pow (q : ResidueClosureWittVectors p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem eval_natCast_map_comm {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end ScaledLiftCompatibility

open ScaledLiftCompatibility in
theorem scaled_lift_compatibility_holds : ScaledLiftCompatibility := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hQNeZero24 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => eval_map_eq_zero_of_scaled_root σ q (is_unit_prime_cast_of_ne hq hpq) hQNeZero24 y e z (ρ c)
      (hρ c) hz⟩
  rw [vertexWittFamily, CoordinateFamily.iterateFrobenius2, cast_pow_mul_iterate_frobenius]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [inputTupleValue, integralInputTuple, inputDenominatorExp]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [inputTupleValue, integralInputTuple, inputDenominatorExp]
    · exact hz _
    · simp only [inputTupleValue, integralInputTuple, inputDenominatorExp]
      split_ifs
      · exact hz m
      · simp
    · simp [inputTupleValue, integralInputTuple, inputDenominatorExp]
  · simp only [inputDenominatorExp, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [inputTupleValue, integralInputTuple, apply_ite σ, -eval_map, eval_natCast_map_comm]

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end
