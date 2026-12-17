/- Reading edition
Combines monomial membership, copied product estimates and containment of earlier stage
submodules in later prefixes to establish the null membership reduction.
-/

import P.Arithmetic.W.WittPointNullMembershipIngredients
import P.Arithmetic.W.WeightFiltrationProductBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
  ConstantTuple2.CoverStage
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
variable [Size2]

namespace NullMembershipReduction

theorem algHom_mem_of_support_monomials {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section CMFieldProperties2
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → ResidueClosureWittVectors p}

def nullSpace3 (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ResidueClosureWittVectors p)
    (w : LatticeExpression (Constraint L V)) :
    Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) :=
  (expressionSubspace p dep N y w).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype

omit [Fintype L] in
theorem mem_null_space_iff3 {w : LatticeExpression (Constraint L V)} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} :
    Q ∈ nullSpace3 p dep N y w ↔ satisfiesExpression p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem null_space_inf_eq_sup (w w' : LatticeExpression (Constraint L V)) :
    nullSpace3 p dep N y (w ⊓ w') = nullSpace3 p dep N y w ⊔ nullSpace3 p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem mem_null_space_join_expressions3 {w : LatticeExpression (Constraint L V)} {l : List (LatticeExpression (Constraint L V))}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep}
    (h : Q ∈ nullSpace3 p dep N y w) (hl : ∀ x ∈ l, Q ∈ nullSpace3 p dep N y x) :
    Q ∈ nullSpace3 p dep N y (.joinExpressions w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_null_space_iff3.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_null_space_iff3.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_null_space_iff3.2 ⟨h1, h2, h3⟩
end CMFieldProperties2

theorem stage_satisfying_le_later_prefix {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ResidueClosureWittVectors p} (x : RuleParameters2 ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    nullSpace3 p (coordinateDepth ι κ Unit n s) N y (LeadIndex κ n x j) ≤
        nullSpace3 p (coordinateDepth ι κ Unit n s) N y (prefixExpression2 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [prefixExpression2]
    split_ifs with h'
    · rw [null_space_inf_eq_sup]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [prefixExpression2]
    split_ifs
    · rw [null_space_inf_eq_sup]
      exact le_sup_of_le_left ih
    · exact ih

end NullMembershipReduction

open NullMembershipReduction

theorem null_membership_of_aux_estimates : NullMembershipReduction := by
  intro hIntAux hGeneralEstimate hRhoSpec hYEstimate hPiEstimate hCopyEstimate ι κ _ _ n s k c1 c2 slotLabels widthFactor hLocalBound p _ z ρ pl g τ γ x N hA hρ _ hN _
  have hLocalLe := hLocalBound.le
  have hk : 1 ≤ k := by omega
  have hCardUnitLeK : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := epsilon_pos2 (s := s) hk
  have hThreeLeThetaMulN : 3 ≤ errorThreshold2 k s * N := hLocalBound.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have hNPos : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : quadraticFactor k = k * k + k := by rw [quadraticFactor]; ring
  have hkLeSq : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨hRhoCondition, hRhoBound⟩ := hRhoSpec ι κ n s k p ρ pl slotLabels hk hρ
  obtain ⟨r, hr⟩ : ∃ r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n), r = substitutedWittFamily p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n,
    U = fun j (_ : Unit) => wittFrobeniusSubstitution p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ResidueClosureWittVectors p,
    y' = vertexWittFamily (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := hYEstimate hIntAux ι κ n s k c1 c2 slotLabels widthFactor hLocalLe p z ρ pl N hρ
  have hπ := hPiEstimate hIntAux ι κ n s k c1 c2 slotLabels widthFactor hLocalLe p z ρ pl N
  have hcp := hCopyEstimate hIntAux ι κ n s k c1 c2 slotLabels widthFactor hLocalLe p z ρ pl N
  have hUnitEstimate := hGeneralEstimate ι κ Unit n s k c1 c2 hCardUnitLeK slotLabels widthFactor hLocalLe (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at hRhoBound hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (hInCone k s (j + 1) N : ℝ) ≤ growthScale k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (auxiliary_offset_pos2 hk j) hNPos).le
  have hScaledFamily : ∀ (j : ℕ) (P : Fin (hInCone k s (j + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
      (∀ a, P a ∈ stageSubmodule p n k r τ γ U j) →
      ∏ a, copyIndex (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ weightAtMost p (coordinateDepth ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, copy_index_mem_weight_at_most_iff2]
    refine weightAtMost_mono5 ?_ (pow_le_weightAtMost_mul (stageSpace_le_weightAtMost j) _ (prod_fin_mem_submodule_pow hP))
    have h1 := mul_le_mul_of_nonneg_right (scale_mul_offset_le_quarter (s := s) hk (j + 1)) hNPos.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ quadraticFactor k by linarith) (by linarith)
        (mul_pos (auxiliary_offset_pos2 hk j) hNPos).le
    linarith
  have hI : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r ≤ weightAtMost p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine algHom_mem_of_support_monomials (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r) fun a ha =>
        weightAtMost_mono5 ?_ (copy_index_mem_weight_at_most_iff2.1 (hRhoBound a))
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n,
          (∀ a, P a ∈ stageSubmodule p n k r τ γ U i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s),
          R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        (∏ a, copyIndex (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (LeadIndex κ n x i) from
    fun i P hP R h1 h2 => mem_null_space_iff3.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2
  subst hij
  have hs : 0 < s := i.pos
  have hNextWeightedMulLe := mul_le_mul_of_nonneg_right (tail_offset_bound_le_two_thirds hk hs (show (i : ℕ) + 1 ≤ s from i.2)) hNPos.le
  have hWeightedMulLe := mul_le_mul_of_nonneg_right (tail_offset_bound_le_two_thirds hk hs i.2.le) hNPos.le
  have hqm : quadraticFactor k * hInCone k s (i + 1) N + tailOffsetBound k s (i + 1) * N ≤ tailOffsetBound k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (offset_scale_pos hk).le
    rw [tail_bound_eq_succ_add_offset i.2]
    linarith
  have hProdMem : (∏ a, copyIndex (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ truncatedSpace p (coordinateDepth ι κ Unit n s)
      (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (hScaledFamily i P hP) hR2) (by linarith)
  refine mem_null_space_join_expressions3 (mem_null_space_iff3.2 ⟨hProdMem, hUnitEstimate i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨mappedTerm, hMappedTermMem, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hMappedTermMem
  obtain ⟨hgEq, hgPos⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace hgEq : (x.2.2.1 i f : ℕ) = g i := hgEq
  have hGiLeK : g i ≤ k := hgEq ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastGi : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 hgPos
  have hCastGiLeK : (g i : ℝ) ≤ k := Nat.cast_le.2 hGiLeK
  show _ ∈ nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (((prefixExpression2 κ n x i ⊓ coordinateStageConstraint κ n i) ⊓ baseConstraint κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) + errorThreshold2 k s)))
  rw [null_space_inf_eq_sup, null_space_inf_eq_sup, null_space_inf_eq_sup, hgEq]
  obtain ⟨Z₀, hZEqSup⟩ : ∃ Z₀, Z₀ = nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (prefixExpression2 κ n x i) ⊔
    nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (coordinateStageConstraint κ n i) ⊔ nullSpace3 p (coordinateDepth ι κ Unit n s) N y'
        (baseConstraint κ n) ⊔
    nullSpace3 p (coordinateDepth ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonnegativeOffsetGap k s (i + 1) (g i) + errorThreshold2 k s))) :=
          ⟨_, rfl⟩
  have hXSatisfyingLeZ : nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (prefixExpression2 κ n x i) ≤ Z₀ :=
    hZEqSup ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hISatisfyingLeZ : nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (coordinateStageConstraint κ n i) ≤ Z₀ :=
    hZEqSup ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hDepthBound : nullSpace3 p (coordinateDepth ι κ Unit n s) N y' (baseConstraint κ n) ≤ Z₀ :=
      hZEqSup ▸ le_sup_of_le_left le_sup_right
  have hAtomSatisfyingLeZ : nullSpace3 p (coordinateDepth ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonnegativeOffsetGap k s (i + 1) (g i) + errorThreshold2 k s))) ≤ Z₀ :=
    hZEqSup ▸ le_sup_right
  rw [← hZEqSup]
  obtain ⟨Z, hZSpec⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ copyIndex (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (copyIndex (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZSpec]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * errorThreshold2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, hInCone k s (a + 1) N := ⟨_, rfl⟩
  have hScaledLtB : 3 * errorThreshold2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have hBLeScaledAddOne : (b : ℝ) ≤ 3 * errorThreshold2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * errorThreshold2 k s * N by positivity)]
  have hCUpper : (c : ℝ) ≤ 1 + 2 * growthScale k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (sum_offsets_le_twice_last hk i.2.le) hNPos.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : growthScale k s (i + 1) * N < hInCone k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := twelve_mul_offset_le_succ hk i.2
  have s2 := mul_complex_equality_le_auxiliary_offset hk i.2
  have hMulOne := mul_le_mul_of_nonneg_right s1 hNPos.le
  have hScaledInequality := mul_le_mul_of_nonneg_right s2 hNPos.le
  obtain ⟨E, hE⟩ : ∃ E, hInCone k s (i + 1) N = E + b + c := by
    have : b + c ≤ hInCone k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ hInCone k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨hInCone k s (i + 1) N - (b + c), by omega⟩
  have hFloorCastEq : (hInCone k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hbNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hFloorCastEq, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ relationSpace p _ n k r ⊔ null p _ n k r τ γ U i) * weightAtMost
      p _ _ 1 k) ^
      hInCone k s (i + 1) N ≤ Z := by
    rw [hE]
    refine sup_three_mul_weight_at_most_pow_le (y := k * k) ?_ hI ((null_le_weightAtMost2 i).trans (weightAtMost_mono5 hkLeSq)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact weightAtMost_mono5 (mul_le_mul_of_nonneg_right hCastGiLeK (by linarith))
          (pow_mem_weight_le (copy_index_mem_weight_at_most_iff2.1 (hRhoCondition i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZSpec _).2 ?_)
      have hg : nonnegativeOffsetGap k s (i + 1) (g i) = g i *
          (growthScale k s (i + 1) - 2 * growthScale k s i - 4 * errorThreshold2 k s) - 4 * errorThreshold2 k s := by
        rw [nonnegativeOffsetGap, hShiftEq3, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            growthScale k s (i + 1) - 2 * growthScale k s i - 4 * errorThreshold2 k s by linarith) hOneLeCastGi
        linarith
      have := mem_null_space_iff3.2 (hπ i (nonnegativeOffsetGap k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (growthScale k s (i + 1) - 2 * growthScale k s i - 4 * errorThreshold2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (mul_mem_weightAtMost (copy_index_mem_weight_at_most_iff2.2 hC) hR2) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastGiLeK hENonneg)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [null_space_inf_eq_sup] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hISatisfyingLeZ hAtomSatisfyingLeZ this
    · rw [relationSpace, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine algHom_mem_of_support_monomials (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZSpec _).2 ?_
      have h1 := mem_weightAtLeast_iff.1 (pow_le_weightAtLeast_mul inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 (pow_le_weightAtMost_mul inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := mem_null_space_iff3.2 (hY i a _ _ (by linarith) (mul_mem_weightAtMost (copy_index_mem_weight_at_most_iff2.2 hC) hR2)
          (by push_cast; linarith))
      rw [null_space_inf_eq_sup] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hISatisfyingLeZ hDepthBound this
    · rw [hc]
      refine null_pow_mul_le_of_stages (fun a => hInCone k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine pow_le_of_prod_mem2 (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZSpec _).2 ?_) ha
      have hC' : C ∈ weightAtMost p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine weightAtMost_mono5 ?_ hC
        have := mul_le_mul_of_nonneg_left hkLeSq c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mul_mem_weightAtMost (hScaledFamily j P' hP') hR2)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (copyIndex p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJMem => ?_)).1 (hISatisfyingLeZ (mem_null_space_iff3.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine hXSatisfyingLeZ (stage_satisfying_le_later_prefix x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ (⟨j, hjs⟩ : Fin s))) (stageError k s (i + 1) * N) :=
            mem_weightAtMost_iff.2 fun a ha =>
          (indexWeight_mono (indicator_weight_cover_mono2 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_weightAtMost_iff.1 hR1 a ha)
        refine weightAtMost_mono5 ?_ (mul_mem_weightAtMost ((hS J hJMem).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (linear_bound_gap hk (show j + 1 < i + 1 by omega) i.2) hNPos.le
        show _ ≤ stageError k s (j + 1) * N
        linarith
      · refine weightAtMost_mono5 ?_ (mul_mem_weightAtMost (hS J hJMem).2.1 hR2)
        have := mul_le_mul_of_nonneg_right (tail_bound_antitone hk (show j + 1 ≤ i from hj) i.2.le) hNPos.le
        show _ ≤ tailOffsetBound k s (j + 1) * N
        linarith
  exact hle (prod_fin_mem_submodule_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
