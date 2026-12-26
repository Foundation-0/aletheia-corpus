/- Reading edition
Studies a theta derivative data system, proving nonvanishing of theta values, ratio
formulas for coordinates, linear expressions of theta differences, and cardinality bounds,
then assembling these into normalized height bounds.
-/

import P.SpecialSubvarieties.D.DerivationDescentStatements
import P.MixedShimura.B.BoundedDyadicTransferPolynomials
import P.MixedShimura.D.DerivationCompatibilityInBoundedData
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Matrix Complex Siegel2 MixedShimura2
open MvPolynomial (aeval)
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
open MixedShimura2.Special2 (ComplexSubfield ht thetaCharAtLevel thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv)
open MixedShimura2.Special2.ResidueBox
open ZilberPink3.H (BoundedDyadicPoly)
variable {g r M N : ℕ} {k : ComplexSubfield} {X α : Type} [Fintype X] [Fintype α] {D : KernelTestBounds g r M k X α}

theorem coe_aeval_coordVector {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (thetaPolynomialInputs ζ u p q) P : k) : ℂ) = aeval (thetaPolynomialInputs (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (map_aeval_rat2 (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (map_embedding_eq (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem normalized_height_inv_two_le_one [NumberField k] : boundedNormalizedHeight (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [boundedNormalizedHeight, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace KernelTestBounds.withinBounds
variable (h : D.withinBounds N)
include h
theorem thetaValue_ne_zero2 (c : NonvanishingCoordinateChoice M D.T) (o : UpperIndex r) : thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o) ≠ 0 :=
  left_ne_zero_of_mul (co_eq_theta_mul_exp h.mem.1 o (c.1 o) ▸ c.2 o)
theorem chart_coordinate_eq_theta_ratio (c : NonvanishingCoordinateChoice M D.T) (o : UpperIndex r) (b : LayeredIndex g M) :
    (D.x (c, .inl (o, b)) : ℂ) = thetaCharAtLevel M (tau2 D.T) b (localLift D.T o) / thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o) :=
  (h.x c _).trans (by rw [hNormSmul, Sum.elim_inl, co_eq_theta_mul_exp h.mem.1, co_eq_theta_mul_exp h.mem.1, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)])
theorem x_inr_ne_zero (c : NonvanishingCoordinateChoice M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem coe_linearForm_eq_thetaDeriv2 {v : D.tailIndices → k} {Δ} (t : D.IsCompatibleTangentLift v Δ) (o : UpperIndex r) (b : LayeredIndex g M) :
    (D.SampleDomain v (o, b) : ℂ) = thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 none) 0 (localLift Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem ratio_scalar_descends {c : NonvanishingCoordinateChoice M D.T} {o : UpperIndex r} {A : LayeredIndex g M → k} {b : LayeredIndex g M} (e : ∀ w, thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * thetaRatioDirectionalDeriv M (tau2 D.T) (c.1 o) (localLift D.T o) w a) {v : D.tailIndices → k} (t : ∃ Δ, D.IsCompatibleTangentLift v Δ) :
    D.SampleDomain v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.coe_linearForm_eq_thetaDeriv2 t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem hFirstCond (c : NonvanishingCoordinateChoice M D.T) (o : UpperIndex r) (a : LayeredIndex g M) : ∃ J : LayeredIndex g M → k, ∀ v : D.tailIndices → k, (∃ Δ, D.IsCompatibleTangentLift v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.SampleDomain v (o, b) :=
  ⟨fun b => aeval (thetaPolynomialInputs D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.aevalTower_aeval_scaled _ _ (localLift Δ o) (h.thetaValue_ne_zero2 c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((coe_aeval_coordVector ..).trans (by
        simp only [h.ζ, h.u, h.chart_coordinate_eq_theta_ratio]; rfl)) (h.coe_linearForm_eq_thetaDeriv2 t o b)))).symm))⟩
theorem exists_linear_combination_theta_diff (c : NonvanishingCoordinateChoice M D.T) (χ : X) : ∃ J : PreservesUpper g r M → k, ∀ v : D.tailIndices → k, (∃ Δ, D.IsCompatibleTangentLift v Δ) →
    D.logarithmicCoordinate v (c, χ) - D.logarithmicCoordinate v (D.c₀, χ) = ∑ p, J p * D.SampleDomain v p := by
  choose J hIndexJ using fun o => h.hFirstCond D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← hIndexJ _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := ratio_inv_mul_deriv_eq_sub h.mem.2 (localLift D.T o) (localLift Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.thetaValue_ne_zero2 D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.thetaValue_ne_zero2 c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, correctedThetaLogDeriv, correctedThetaLogDeriv, add_sub_add_right_eq_sub, h.chart_coordinate_eq_theta_ratio, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem thetaDiff_zero_of_linearForm_zero {δ : D.tailIndices → k} (z : D.SampleDomain δ = 0) : D.correctedLogDerivative δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((coe_aeval_coordVector ..).trans ?_))).symm
  have := (h.aevalTower_aeval_scaled _ _ 0 (h.thetaValue_ne_zero2 D.c₀ o)).2
  rw [show thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [thetaRatioDirectionalDeriv]] at this
  simp only [h.ζ, h.u, h.chart_coordinate_eq_theta_ratio, z]
  exact this.symm.trans (by simp [thetaDirectionalDerivLogDeriv])
theorem exists_bounded_chart (v : AbsoluteValue k ℝ) : ∃ c, D.IsBoundedChart v c := by
  have : Nonempty (LayeredIndex g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, MixedShimura2.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem card_bounds : Fintype.card (D.tailIndices ⊕ D.Φ) ≤ N ∧ Fintype.card (PreservesUpper g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (UpperIndex r × Option (Fin 4 × LayeredIndex g M)) ≤ N ∧ Fintype.card (UpperIndex r) ≤ N ∧ Fintype.card (LayeredIndex g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.tailIndices := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.tailIndices)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.tailIndices := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.tailIndices) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : UpperIndex r × Option (Fin 4 × LayeredIndex g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ FlowVariable g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (PreservesUpper g r M) := Fintype.card_le_of_injective (fun o : UpperIndex r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (PreservesUpper g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end KernelTestBounds.withinBounds

def IsAdmissibleDerivativeRow {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.tailIndices → ν) (x : ν → k) (size2 : ν → Bool) (d : Fin ρ → ν → k)
    (c : NonvanishingCoordinateChoice M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.SampleDomain (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.logarithmicCoordinate (d i ∘ ι) (c, χ)) ∨ ∃ j, size2 j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.withinBounds N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.extendedParameters2 ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : heightBound12 W x D.isGood Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.tailIndices → ν) (hx : ∀ j, x (ι j) = D.x j) (size2 : ν → Bool)
    (l1 : ∀ j, size2 (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ slotDegree 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.IsCompatibleTangentLift (d i ∘ ι) Δ) {y y' : k} (hyPos : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.IsBoundedChart v c → QuasiUltrametricBound v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, IsAdmissibleDerivativeRow v ι x size2 d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : boundedNormalizedHeight (y / y') ≤ slotDegree 8 N * Y := by
  classical
  have : Nonempty (LayeredIndex g M) := ⟨D.c₀.1 none⟩
  have hRhoLeN : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → LayeredIndex g M) + N * ρ) * a) d size2 (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) hyPos fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.exists_bounded_chart v
    refine ⟨{j | size2 j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.x_inr_ne_zero c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have hOneLePow : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have hFalseIdx : ∀ j, size2 j = false → (size2 j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (normalizedDerivativeEntry size2 x d j = fun i => d i j) ∧
        wtPrime v size2 x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [normalizedDerivativeEntry, e], by simp [wtPrime, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → LayeredIndex g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have b1 : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) hOneLePow
      have hNonneg : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (b1 j)
      refine (det_le_of_spanned_rows (C := LayeredIndex g M) hE hR (fun j => (weight_pos3 _ _ _ _).le) hM hNonneg fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, hSpec63⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.ratio_scalar_descends (hSpec63 · e) (hd i).2).trans ?_),
            fun c' => ⟨(hFalseIdx _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (weight_pos3 _ _ _ _).le (zero_le_one.trans hOneLePow)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (hFalseIdx _ (l1 _)).2.1 i).symm
          · exact ((hFalseIdx _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact SubFamily.one' (hNonneg j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [normalizedDerivativeEntry, l1, hx, KernelTestBounds.logarithmicCoordinate]),
            le_trans (by simp [wtPrime, l1]) (a1.trans (b1 j))⟩
        · exact SubFamily.one' (hNonneg j) ⟨f, (hFalseIdx f a0).1, a2.trans (hFalseIdx f a0).2.1.symm, (hFalseIdx f a0).2.2.trans_le (a3.trans (b1 j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have hK6 : 0 ≤ ht κ := (Special2.ResidueBox.ht_eq κ).symm ▸ Finset.sum_nonneg fun _ _ => normHeight_nonneg _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → LayeredIndex g M) + N * ρ) * a) ≤ slotDegree 8 N :=
    ((Le.of_nat2 (by omega)).add (Le.mul Le.discriminant_estimates_le_bound (Le.add (fun _ => hn) ((((Le.pairSub hRhoLeN).card_fin2.card_fun3 (Le.pairSub h.card_bounds.2.2.2.2.2)).add
      ((Le.pairSub le_rfl).mul (Le.pairSub hRhoLeN))).mul (Le.of_nat2 (by omega))))) : Le 8 N _) h.hundred_le_lam
  generalize n + (Fintype.card (Fin ρ → LayeredIndex g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Special2.ResidueBox.ht_eq, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := normalized_height_inv_two_le_one (k := k)
  change boundedNormalizedHeight (2⁻¹ : k) + ∑ i, boundedNormalizedHeight (κ i) + 1 ≤ _
  rw [← Special2.ResidueBox.ht_eq, Nat.cast_ofNat]
  linarith
theorem ht_le_of_coordinate_height_le [NumberField k] (hN : ScaleAtLeast65536 N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (hYNonneg9 : 0 ≤ Y) {y : β → k}
    (h : ∀ i, boundedNormalizedHeight (y i) ≤ slotDegree 8 N * Y) : ht y ≤ slotDegree 9 N * Y := by
  rw [Special2.ResidueBox.ht_eq]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.pairSub c).mul (fun _ => le_rfl) : Le 9 N _) hN)) hYNonneg9

theorem degree_closure_realization : BoundedProjectorRealization := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, hIndexJ⟩ hOmegaEq11 hc fr hY
  obtain ⟨c1, -, hBranch, hHeight, hCong, -⟩ := h.card_bounds
  have hK6 : 0 ≤ ht κ := (Special2.ResidueBox.ht_eq κ).symm ▸ Finset.sum_nonneg fun _ _ => normHeight_nonneg _
  refine ht_le_of_coordinate_height_le h.hundred_le_lam hBranch (by linarith) fun χ => ?_
  rw [← div_one (D.correctedLogDerivative _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := slotDegree 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.discriminant_estimates_le_bound : Le 5 N _) h.hundred_le_lam)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, IsAdmissibleDerivativeRow v .inl (Sum.elim D.x (D.logarithmicCoordinate (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun hIndexJ j) i).symm⟩⟩
  have a1 := entry_bound_of_det_bound v H h1 0 (h1 0)
  have a2 := entry_bound_of_det_bound v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := entry_bound_of_det_bound v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : BoundedDyadicPoly (slotDegree 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (ZilberPink3.H.BoundedDyadicPoly.sum2 fun o _ => (ZilberPink3.H.BoundedDyadicPoly.int ((h.e χ).2 o)).mul ((h.sq _).1.rename3 _)).neg2.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.discriminant_estimates_le_bound (Le.pairSub le_rfl) : Le 1 N _) h.hundred_le_lam))
  have hSpec63 := ZilberPink3.H.aeval_le_pow_bound _ k v E _ (fun p : UpperIndex r × _ => thetaPolynomialInputs D.ζ D.u (fun b => D.SampleDomain (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.hundred_le_lam.slotDegree 1) (hHeight.trans (GrowthBounds.exponent_le_slotDegree 1 N)) s hE h2 fun p =>
      embedding_forall_of_components (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (hOmegaEq11 ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨b1, hTagCapacity, hFirstCardLe⟩ := bounds_by_pow_mul_cube hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 hSpec63
    (GrowthBounds.tower_comp 3 1 N).le
  refine ⟨?_, (map_one v).le.trans hFirstCardLe⟩
  rw [← hc c, pow_succ', mul_assoc, KernelTestBounds.correctedLogDerivative, sub_eq_add_neg]
  refine hE.add b1 (le_trans (le_of_eq (congrArg v ?_)) hTagCapacity)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem height_bound_of_tangent_estimate : ZetaTheory := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y hWSub hBound fr hY
  obtain ⟨c1, c2, -⟩ := h.card_bounds
  rw [Fintype.card_sum] at c1
  have hK6 : 0 ≤ ht κ := (Special2.ResidueBox.ht_eq κ).symm ▸ Finset.sum_nonneg fun _ _ => normHeight_nonneg _
  have hYNonneg9 : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 hWSub)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, hOmegaEq11⟩ : ∃ Ω : PreservesUpper g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.SampleDomain (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : NonvanishingCoordinateChoice M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.logarithmicCoordinate (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨coordMap, m, inj, hcb⟩ : ∃ coordMap : (Fin (ρ + 1) → k) → D.tailIndices → k, (∀ x, coordMap x ∈ W) ∧ (∀ x, coordMap x = 0 → x = 0) ∧
      ∀ x j, coordMap x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have hPointEval : ∀ x p, D.SampleDomain (coordMap x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [KernelTestBounds.SampleDomain, hcb, dotProduct, hOmegaEq11, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hTagEval : ∀ x c χ, D.logarithmicCoordinate (coordMap x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [KernelTestBounds.logarithmicCoordinate, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have hTagConst : ∀ δ ∈ W, D.SampleDomain δ = 0 → ∀ c χ, D.logarithmicCoordinate δ (c, χ) = D.logarithmicCoordinate δ (D.c₀, χ) := fun δ a z c χ =>
    (h.exists_linear_combination_theta_diff c χ).elim fun J e => sub_eq_zero.1 ((e δ (hBound δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.SampleDomain (coordMap x) = 0 := funext fun p => (hPointEval x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.hFirstCond c o a).elim fun J e => (e _ (hBound _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((hTagConst _ (m x) z c χ).trans ((hTagEval x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.x_inr_ne_zero c χ))
  have key : ∀ I : Fin (ρ + 1) → PreservesUpper g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI hIDet c => by
    refine det_eq_of_rows_mod_subspace ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) hIDet
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.exists_linear_combination_theta_diff c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, hOmegaEq11, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (hBound _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : boundedNormalizedHeight (0 : k) ≤ slotDegree 8 N * Y := le_trans (by simp [boundedNormalizedHeight]) (mul_nonneg (Nat.cast_nonneg _) hYNonneg9)
  obtain ⟨x, x0, x1, hxSpec⟩ | ⟨Z, J, hYProp7, y2⟩ := growthMultiplier.gauss_lemma k {z | boundedNormalizedHeight z ≤ slotDegree 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases hSecondPos2 : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [hSecondPos2, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, hBound _ (B i).2⟩) hSecondPos2 fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → PreservesUpper g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, hOmegaEq11 p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) hSecondPos2 c]
      exact ⟨fin I, fin I'⟩
  · have z : D.SampleDomain (coordMap x) = 0 := funext fun p => (hPointEval x p).trans (x1 p)
    exact .inl ⟨coordMap x, m x, fun e => x0 (inj x e), z, h.thetaDiff_zero_of_linearForm_zero z, ht_le_of_coordinate_height_le h.hundred_le_lam ((Nat.le_add_left _ _).trans c1) hYNonneg9
      fun ⟨c, χ⟩ => by rw [hTagConst _ (m x) z, hTagEval]; exact hxSpec χ⟩
  · exact .inr ⟨ρ, fun i => coordMap fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (hPointEval _ _).trans (congrFun (congrFun hYProp7 j) i)⟩, ht_le_of_coordinate_height_le h.hundred_le_lam c2 hYNonneg9 fun p => by rw [hPointEval]; exact y2 p 0⟩
end ZilberPink3.matrixTracedHeight
