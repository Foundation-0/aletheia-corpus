/- Reading edition
Studies the logarithmic height normalized by field degree, proving nonnegativity,
invariance under embeddings, power and product bounds, and comparisons between heights of
theta ratios and chart coordinates.
-/

import P.MixedShimura.T.ThetaFactorizationAndQuadraticDeformations
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem prod_div_const_zpow_eq {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def boundedNormalizedHeight {k : ComplexSubfield} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : ComplexSubfield} [NumberField k]
theorem normHeight_nonneg (x : k) : 0 ≤ boundedNormalizedHeight x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem normHeight_eq_of_cast_eq (h0 : GlobalSections2) {k' : ComplexSubfield} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : boundedNormalizedHeight x = boundedNormalizedHeight x' := by
  have a := projectiveHeight_pair_eq h0 k x 1 one_ne_zero
  have b := projectiveHeight_pair_eq h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg projectiveHeight c).trans b)
theorem ht_eq {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, boundedNormalizedHeight (y i) := Finset.sum_div _ _ _
theorem normHeight_le_tupleHeight {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : boundedNormalizedHeight (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => normHeight_nonneg (y i)) (Finset.mem_univ i)).trans (ht_eq y).ge
theorem normHeight_zpow (x : k) (n : ℤ) : boundedNormalizedHeight (x ^ n) = n.natAbs * boundedNormalizedHeight x := by rw [boundedNormalizedHeight, logHeight₁_zpow, mul_div_assoc, boundedNormalizedHeight]
theorem normalized_height_prod_pow_le {ι : Type} [Fintype ι] (x : ι → k) : boundedNormalizedHeight (∏ i, x i) ≤ ∑ i, boundedNormalizedHeight (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem normHeight_ratio_le (a b c d : k) : boundedNormalizedHeight (a * b / (c * d)) ≤ boundedNormalizedHeight a + boundedNormalizedHeight b + (boundedNormalizedHeight c + boundedNormalizedHeight d) := by
  simp only [boundedNormalizedHeight, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem chartCoords_height_comparison (h0 : GlobalSections2) {X : Type} [Fintype X] {T : CoordinateFamily (g + r)} {c₀ : UpperIndex r → LayeredIndex g M} {e : X → UpperIndex r → ℤ} {k' : ComplexSubfield}
    [NumberField k'] {y : PreservesUpper g r M × PreservesUpper g r M → k'} (hy : ∀ i, (y i : ℂ) = coordinateRatio (MixedShimura2.co M T) i)
    (ne : ∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : PreservesUpper g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = hNormSmul c₀ e T j) :
    (∀ j, boundedNormalizedHeight (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, MixedShimura2.co M T (o, c₀ o) = MixedShimura2.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ MixedShimura2.co M T (o', c₀ o') = MixedShimura2.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (PreservesUpper g r M × PreservesUpper g r M) * (4 * ht z)) := by
  have a1 : ∀ p, boundedNormalizedHeight (z (.inl p)) = boundedNormalizedHeight (y (p, p.1, c₀ p.1)) := fun p => normHeight_eq_of_cast_eq h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, boundedNormalizedHeight (z (.inr χ)) = boundedNormalizedHeight (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => normHeight_eq_of_cast_eq h0 (by
    rw [hz]
    change ∏ o, MixedShimura2.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← prod_div_const_zpow_eq (fun o => MixedShimura2.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have hHtNonneg : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => normHeight_nonneg (y i)).trans (ht_eq y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (normHeight_le_tupleHeight y _)).trans
        (le_mul_of_one_le_left hHtNonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((normalized_height_prod_pow_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) hHtNonneg)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (normHeight_zpow _ _).le.trans (mul_le_mul_of_nonneg_left (normHeight_le_tupleHeight y _) (Nat.cast_nonneg _))
  have one : ∀ o, MixedShimura2.co M T (o, c₀ o) = MixedShimura2.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change MixedShimura2.co M T (o, c₀ o) / MixedShimura2.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, boundedNormalizedHeight (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, boundedNormalizedHeight, logHeight₁_one, zero_div]
      exact (normHeight_nonneg _).trans (normHeight_le_tupleHeight z (.inl (o, c₀ o)))
    · refine le_trans ?_ (normHeight_le_tupleHeight z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), normHeight_zpow]
      · exact le_mul_of_one_le_left (normHeight_nonneg _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [ht_eq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, coordinateRatio, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (normHeight_ratio_le _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, normHeight_le_tupleHeight z (.inl p), normHeight_le_tupleHeight z (.inl q)]
end

theorem chartCoords_mem_of_balanced_products {𝔲 : Sub r} {T : CoordinateFamily (g + r)} {k : ComplexSubfield} (h : ∀ e : PreservesUpper g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (pairIndicatorQuadraticValue S) = 0) → ∏ j, MixedShimura2.co M T j ^ e j ∈ k) {X : Type} (c₀ : UpperIndex r → LayeredIndex g M)
    {e : X → UpperIndex r → ℤ} (he : ∀ χ, IsBalancedRelation 𝔲 (e χ)) (j) : hNormSmul c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change MixedShimura2.co M T p / MixedShimura2.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : MixedShimura2.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, hNormSmul] using this

theorem tendsto_div_zero_of_linear_domination {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure isChartPlace {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (E : ComplexSubfield) (V : Set (CoordinateFamily (g + r)))
    (θ : Finset (weights5 r) × (UpperIndex r → LayeredIndex g M) × Set (PreservesUpper g r M)) where
  T : CoordinateFamily (g + r)
  (k k₁ : ComplexSubfield)
  binaryEquiv : NumberField k
  instNumberField3 : NumberField k₁
  y : PreservesUpper g r M × PreservesUpper g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : seq2 M ∈ k
  rat : ∀ i, coordinateRatio (D.θ T) i ∈ k
  periodPoints2 : specializationData4 M T k₁ y
  arithmetic_action_preserves_curve : analyticCurvesStayInSpecial 𝔲 V T
  wt : LaurentPoly k (DiagonalTorsion M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => pairIndicatorQuadraticValue S.1 m.1
  ne : ∀ o, MixedShimura2.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, MixedShimura2.co M T (some μ, θ.2.1 (some μ)) = MixedShimura2.co M T (none, θ.2.1 none)
  hPrimeCase : ∀ j, MixedShimura2.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] isChartPlace.binaryEquiv isChartPlace.instNumberField3
theorem valuation_bound_nonneg_and_finrank_pos (k : ComplexSubfield) [NumberField k] {P t} (h : LaurentPoly k P t) : 0 ≤ logRootDiscriminant2 k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end MixedShimura2.Special2.ResidueBox
