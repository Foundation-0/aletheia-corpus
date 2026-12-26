/- Reading edition
Bounds label half-perimeters for positive E. For locally standard schemes, uses chained symmetry
to bound valuations of nonzero slices. With a lower bound at the minimal flat, constructs a
coupling with prescribed row and column counts controlling log-weighted prime losses.
-/

module

public import P.Auxiliary.S.SchemeTypeModels
public import P.Auxiliary.P.PrimeWeightedDefectBounds
import P.Auxiliary.I.IntegratedSchemePathSupportBound
import P.Auxiliary.S.SchemeSliceRowFiberMassBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open SchemeSliceEstimates
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BinaryIndex} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem schemeWeights_eq_typeWeights_fst (s : PathScheme BinaryIndex ρ κ) (j : ℕ) : schemeWeights s I E j = fun v a => typeWeights s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem tensorModel_ne_zero [Nonempty ρ] {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) {j : ℕ} (hj : #I ≤ j) :
    schemeTensor s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := BalancedWord.nonempty_of_card_le2 hj
  refine Function.ne_iff.2 ⟨schemeAssignment s I E j r i ω, ?_⟩
  simp [scheme_tensor_assignment, hi]

theorem tensorModel_integral (s : PathScheme BinaryIndex ρ κ) (j : ℕ) : Integral (schemeTensor s I E j) := scheme_tensor_integral

theorem typeClass_sums_eq {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ} (h : schemeSlice s I E j n τ ≠ 0) :
    ∑ i, colCount τ i = n ∧ ∑ r, trueRowMultiplicity τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_admissible_of_slice_ne_zero h
  exact ⟨ho.col ▸ sum_counts_eq_length i, ho.row ▸ sum_counts_eq_length r⟩

private def absSum (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem absSum_nonneg (E : Finset ℝ) : 0 ≤ absSum E := sum_nonneg fun _ _ => abs_nonneg _

private theorem le_absSum {e : ℝ} (he : e ∈ E) : e ≤ absSum E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem exists_halfPerimeter_bounds (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.halfSupportIntegral (schemeLabels E j L) ∧ Flat.halfSupportIntegral (schemeLabels E j L) ≤ L + K * dyadicScale j := by
  refine ⟨Real.pi * absSum E, fun j L hL => ?_⟩
  have hd : dist (0 : EuclideanPlane) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (schemeLabels E j L)).isBounded
  have hδ : 0 ≤ absSum E * dyadicScale j := mul_nonneg (absSum_nonneg E) (dyadic_scale_pos j).le
  rw [halfSupport_eq_halfPerimeter]
  refine ⟨hd.ge.trans (dist_le_halfPerimeter hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := halfPerimeter_le_of_near (K := Set.range (schemeLabels E j L)) (Set.finite_range ![(0 : EuclideanPlane), !₂[0, L]]).isBounded hδ ?_
  · rwa [← halfSupport_eq_halfPerimeter ![(0 : EuclideanPlane), !₂[0, L]], halfSupport_pair, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [schemeLabels] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [schemeLabels] using hδ⟩
  · have he : 0 ≤ e * dyadicScale j := mul_nonneg (hE e e.2).le (dyadic_scale_pos j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_absSum e.2) (dyadic_scale_pos j).le)⟩
    simp [schemeLabels, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section bounds2
variable {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

private theorem typeModel_chainedConfig (hs : s.IsStandard (Local2 I E)) (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) :
    ChainedSymmetricConfig (schemeSlice s I E j n τ) (fun e : E => e * dyadicScale j) (absSum E * dyadicScale j)
      (tensorStabilizer (schemeSlice s I E j n τ)) (stabilizerProjection _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := nonempty_of_scheme_slice_ne_zero hn h
  exact scheme_slice_symmetry_of_monotone (fun c => (hs.1 c).2.1.mono) (absSum_nonneg E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, le_absSum he⟩) h

private theorem logCoordSupport_bottom_le (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) : logCoordSupportCard (schemeSlice s I E j n τ) (.inl false) ≤
    logCoordSupportCard (schemeSlice s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (column_log_support_card_le hn h).trans (add_le_add_left (balanced_log_count_le_row_support h) _)

private def coordSupportConst (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BinaryIndex) (E : Finset ℝ) : ℝ :=
  absSum E ^ 2 * (2 * (Real.log (Fintype.card (BinaryAssignment I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem coordSupportConst_nonneg : 0 ≤ coordSupportConst ρ κ I E := by
  unfold coordSupportConst
  positivity

private theorem logCoordSupport_mul_sq_le (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) (b : Bool) :
    logCoordSupportCard (schemeSlice s I E j n τ) (.inl b) * (absSum E * dyadicScale j) ^ 2 ≤ coordSupportConst ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : logCoordSupportCard (schemeSlice s I E j n τ) (.inl b) ≤
      n * (logBalancedWordCount I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [column_log_support_card_le hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [row_log_support_le_log_card hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (logBalancedWordCount I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * dyadicScale j ^ 2 ≤
      2 * (Real.log (Fintype.card (BinaryAssignment I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [log_balanced_count_mul_dyadic_scale_sq_le I j, mul_le_mul_of_nonneg_left (dyadic_scale_sq_le_two j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (absSum E)))
  rw [coordSupportConst]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (absSum E * dyadicScale j))]

private theorem layerIntegral_le (hs : s.IsStandard (Local2 I E)) (hn : 0 < n) (h : schemeSlice s I E j n τ ≠ 0) :
    layerIntegral (schemeSlice s I E j n τ) (fun e : E => e * dyadicScale j) ≤
      ∑ c, colCount τ c * scaledPathLogCount (s.x c) I j + absSum E * Real.log (Fintype.card κ) * n :=
  support_integral_le_path_cost_sum (fun c => (hs.1 c).2.1) (absSum_nonneg E) (fun _ => le_absSum) hn h

private theorem exists_spreadGain (hs : s.IsStandard (Local2 I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → schemeSlice s I E j n τ ≠ 0 →
    n * L * (logBalancedWordCount I j + Real.log (Fintype.card ρ)) + ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j - D ≤ f →
    HasUniformSpreadGain (schemeSlice s I E j n τ) (schemeLabels E j L) (f - 1)
      (logCoordSupportCard (schemeSlice s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have hMulNonneg : 0 ≤ absSum E * c := mul_nonneg (absSum_nonneg E) hc
  have hq := coordSupportConst_nonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (absSum E * c + c + coordSupportConst ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hSpreadGain := (typeModel_chainedConfig hs hn h).uniform_spread_gain (D := D + absSum E * c * n + 1) hL (by positivity) (by positivity)
    (logCoordSupport_bottom_le hn h) (logCoordSupport_mul_sq_le hn h)
  rw [← scheme_labels_eq_scaled_labels] at hSpreadGain
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (row_log_support_le_log_card hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (halfSupport_nonneg k)) _)
    (hSpreadGain G (by linarith [layerIntegral_le hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg hMulNonneg hc) hq)]

end bounds2

theorem exists_val_upper_bound {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → schemeSlice s I E j n τ ≠ 0 →
    G.val (mkLabeled (schemeSlice s I E j n τ) (schemeLabels E j L)) ≤
      n * L * (logBalancedWordCount I j + ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n)) +
        ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + absSum E * Real.log (Fintype.card κ) + coordSupportConst ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [scheme_labels_eq_scaled_labels]
  linarith [(typeModel_chainedConfig hs hn h).flat_val_le_support_bound G hL, logCoordSupport_bottom_le hn h, layerIntegral_le hs hn h,
    logCoordSupport_mul_sq_le hn h false, mul_le_mul_of_nonneg_left (row_log_support_le_entropy hn h) (zero_le_one.trans hL)]

open Classical in
private theorem prime_sum_le_of_spreadGain (C : MinimalFlatLiouvilleData) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → EuclideanPlane} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.halfSupportIntegral y) (hSpreadGain : HasUniformSpreadGain T y (C.F.val (mkLabeled T y) - 1) (logCoordSupportCard T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled T y) - diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral y) T y) ≤ h + j :=
  prime_sum_defect_le C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy hSpreadGain (fun a => hh a _ (by simp)) S hS

theorem exists_coupling_prime_sum_bound (C : MinimalFlatLiouvilleData) {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → schemeSlice s I E j n τ ≠ 0 →
      n * L * (logBalancedWordCount I j + Real.log (Fintype.card ρ)) + ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j - D ≤
        C.F.val (mkLabeled (schemeSlice s I E j n τ) (schemeLabels E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = trueRowMultiplicity τ r) ∧
        (∀ i, ∑ r, π r i = colCount τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled (schemeSlice s I E j n τ) (schemeLabels E j L)) -
          diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E j L)) (schemeSlice s I E j n τ) (schemeLabels E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, hSpreadGain⟩ := exists_spreadGain hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, hCond⟩ := exists_joint_type_row_fiber_bound hn h
  have hν (a : ρ) : ∑ c, jointMultiplicity r i a c = trueRowMultiplicity τ a := (sum_joint_count_row r i a).trans (congrFun ho.row a)
  refine ⟨jointMultiplicity r i, fun a c h0 => joint_count_eq_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_joint_count_col r i c).trans (congrFun ho.col c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := nonempty_of_scheme_slice_ne_zero hn h
  obtain ⟨_, hV⟩ := exists_halfPerimeter_bounds (hs.1 c).2.2.1
  have hLPos : 0 < L := by linarith
  have hA := prime_sum_le_of_spreadGain C scheme_slice_integral h (by positivity) (hLPos.trans_le (hV j L hLPos.le).1)
    (hSpreadGain j n L D _ τ hL hn hD h hf) hCond S hS
  have hKLogNonneg : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have hCardDivNonneg : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [weightedConditionalEntropy, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end AuxiliaryTheory.PlanarValuation
