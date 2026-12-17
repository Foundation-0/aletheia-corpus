/- Reading edition
Shows rigid coordinates of specializations satisfy bounded integer relations, then bounds
degree and height of such algebraic numbers and the degree of fields they generate.
-/

import P.SpecialSubvarieties.V.ValuationCompatibleSpecializationLift
import P.SpecialSubvarieties.H.HeightEstimatesForAlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.K
open MvPolynomial Finset Siegel2.FrobeniusProjectiveFiltration
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le)
open CyclicIsogenyBounds (affineHeight2)
open MixedShimura2.Special2 (ComplexSubfield ht)

theorem exists_relation_of_rigid_coordinate {α β : Type} [Fintype α] [Fintype β] {R : ℕ} (hR : ScaleAtLeast65536 R) (hα : Fintype.card α ≤ R)
    (hβ : Fintype.card β ≤ R) {a : α → ℂ} {b : β → ℂ} {j : β} (h : ∀ (L : Type) [Field L] [Algebra ℂ L] (y : β → L),
      thetaChar R (Sum.elim a b) (Sum.elim (fun i => algebraMap ℂ L (a i)) y) → y j = algebraMap ℂ L (b j)) :
    ∃ f : MvPolynomial (Option α) ℤ, HasPermutationExpansion f (E 2 R) (2 ^ E 2 R) ∧ aeval (fun o => o.elim (b j) a) f = 0 ∧
      ∃ k, aeval a ((optionEquivLeft ℤ α f).coeff k) ≠ 0 := by
  by_contra! c
  have hrZeroCond : 65536 ≤ R := hR
  obtain ⟨L, _, _, x, y, h1, h2⟩ := exists_extension_realizing_ideal hR (a := fun o : Option α => o.elim (b j) a) (by simp; omega) hβ b
    (q' := RingHom.ker (aeval fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i)))
    ⟨RingHom.ker_isPrime _, fun P u => by
      have := comp_aeval_apply (fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i))
        (Polynomial.aeval (b j)) P
      rw [RingHom.mem_ker.1 u, map_zero] at this
      exact (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> simp)).trans this.symm, fun f u v => by
      refine (aeval_map_algebraMap ℂ _ f).trans ?_
      rw [aeval_rename_option_elim, Polynomial.eval₂_eq_sum_range]
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left ((comp_aeval_apply a (Polynomial.C : ℂ →+* _).toIntAlgHom _).symm.trans
        (by rw [c f u v k, map_zero])) _⟩
  have x1 : ∀ o v, x o = algebraMap ℂ L v ↔ o.elim Polynomial.X (fun i => Polynomial.C (a i)) = Polynomial.C v :=
    fun o v => by
      have := h2 (X o - C v)
      rwa [RingHom.mem_ker, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, sub_eq_zero, sub_eq_zero] at this
  have hDiff := h1.2 (X (.inl none) - X (.inr j)) (((HasPermutationExpansion.X _).sub2 (HasPermutationExpansion.X _)).mono (by omega) (by
    rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp)
  rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at hDiff
  refine Polynomial.X_ne_C _ ((x1 none _).1 (hDiff.trans (h L y ?_)))
  convert h1.comp le_rfl (Sum.map some id) using 1
  · exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · exact _root_.funext (Sum.rec (fun i => ((x1 (some i) _).2 rfl).symm) fun _ => rfl)

open IntermediateField in
theorem finrank_adjoin_le {k : Type} [Field k] [Algebra k ℂ] {D : ℕ} (s : Finset ℂ) (h : ∀ x ∈ s, IsIntegral k x ∧
    (minpoly k x).natDegree ≤ D) : Module.finrank k (adjoin k (s : Set ℂ)) ≤ D ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot, card_empty, pow_zero]
  | insert x s hx ih =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem hx, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h x (mem_insert_self _ _)).1).trans_le
      (h x (mem_insert_self _ _)).2) (ih fun y v => h y (mem_insert_of_mem v)))

theorem ht_eq_sum_affine_height {k : ComplexSubfield} [NumberField k] {ι : Type} [Fintype ι] (y : ι → k) : ht y = ∑ i, affineHeight2 (y i) := by
  simp only [ht, CyclicIsogenyBounds.G.affine_height_normalization k, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

theorem integral_degree_and_height_bound_of_aeval_zero {k : ComplexSubfield} [NumberField k] {α : Type} [Fintype α] {Y T : ℕ} (y : α → k) {u : ℂ}
    {f : MvPolynomial (Option α) ℤ} (hα : Fintype.card α ≤ Y) (h1 : HasPermutationExpansion f Y (2 ^ Y))
    (h2 : aeval (fun o : Option α => o.elim u fun i => (y i : ℂ)) f = 0)
    (h3 : ∃ n, aeval (fun i => (y i : ℂ)) ((optionEquivLeft ℤ α f).coeff n) ≠ 0)
    (hT : ((Y + 1) ^ 2 + 1) ^ Y * 2 ^ (Y + 1) ^ 2 ≤ T) :
    (IsIntegral k u ∧ (minpoly k u).natDegree ≤ Y) ∧ affineHeight2 u ≤ T * (T * (ht y + 1) + 1) := by
  obtain ⟨m1, hm1⟩ := option_equiv_left_degree_and_coeff_bounds h1 hα
  rw [aeval_rename_option_elim] at h2
  have hLeSq : Y + 1 ≤ (Y + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  generalize optionEquivLeft ℤ α f = m, (Y + 1) ^ 2 = W at *
  have hWLeT : W ≤ T := (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans hT
  have e : ∀ c : MvPolynomial α ℤ, algebraMap k ℂ (aeval y c) = aeval (fun i => (y i : ℂ)) c := fun c =>
    comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom c
  obtain ⟨p, p1, p2, hpAeval⟩ : ∃ p : Polynomial k, p.natDegree ≤ Y ∧ (∀ n, p.coeff n = aeval y (m.coeff n)) ∧
      Polynomial.aeval u p = 0 := ⟨m.map (aeval y : _ →ₐ[ℤ] k).toRingHom, Polynomial.natDegree_map_le.trans m1,
    fun n => Polynomial.coeff_map _ n, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h2]
      exact congrArg (Polynomial.eval₂ · u m) (RingHom.ext e)⟩
  have p0 : p ≠ 0 := fun v => h3.elim fun n w => w (by rw [← e, ← p2, v, Polynomial.coeff_zero, map_zero])
  refine ⟨⟨IsAlgebraic.isIntegral ⟨p, p0, hpAeval⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd k u hpAeval) p0).trans p1⟩, ?_⟩
  obtain ⟨g1, g2, -⟩ := TorusUnlikelyIntersections.AlgebraicNumberHeights.height_estimates_hold k
  have h0 : 0 ≤ ht y := by rw [ht_eq_sum_affine_height]; exact sum_nonneg fun _ _ => (g1 _ 0).1
  have f2 : (p.map (algebraMap k ℂ)).natDegree + 1 ≤ T := by rw [Polynomial.natDegree_map]; omega
  have hCoeffBound : ∀ n, affineHeight2 ((p.map (algebraMap k ℂ)).coeff n) ≤ T * (ht y + 1) := fun n => by
    obtain ⟨c1, c2⟩ := PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ (hm1 n)
    rw [Polynomial.coeff_map, CyclicIsogenyBounds.G.affine_height_embedding_invariance _ _ (algebraMap k ℂ), p2, mul_add_one]
    refine (g2 _ y _).trans (add_le_add (mul_le_mul (Nat.cast_le.2 (c1.trans hWLeT)) (ht_eq_sum_affine_height y).ge (h0.trans_eq (ht_eq_sum_affine_height y))
      (Nat.cast_nonneg _)) (Nat.cast_le.2 ((sum_le_card_nsmul _ _ (2 ^ W) fun μ _ => ?_).trans ((Nat.mul_le_mul_right _
        ((support_card_le_of_total_degree_le2 c1).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hα))).trans hT))))
    have := c2 μ
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  rw [mul_add_one]
  refine (ModularFiniteness.ZilberPinkReductionInterfaces.root_height_bound_holds _ (Polynomial.map_ne_zero p0) (fun n => by
    rw [Polynomial.coeff_map]; exact (Algebra.IsAlgebraic.isAlgebraic _).algebraMap) u
    ((Polynomial.eval_map_algebraMap _ _).trans hpAeval)).trans (add_le_add ((sum_le_card_nsmul _ _ _ fun n _ => hCoeffBound n).trans ?_)
      ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (by omega))))
  rw [card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 f2) (by positivity)

theorem first_joint_of_inputs : LinearDescentOfTrivialTorsionFiber := by
  rintro α β γ _ _ _ R hR hα hβ hγ a b e d H ⟨k, _, y, hOneLeY, y2, hYRest⟩ h
  classical
  obtain rfl : (fun i => (y i : ℂ)) = a := _root_.funext y2
  have r2 := GrowthBounds.le_E 2 R
  have hTowerThree := GrowthBounds.le_E 3 R
  have a2 := fun j => Le.pairSub (j := j) (le_refl (E 2 R))
  have a3 := fun j => Le.pairSub (j := j) (le_refl (E 3 R))
  have w : Le 3 (E 2 R) ((E 2 R + 1) ^ 2) := ((a2 0).add Le.discriminant_estimates_le_bound).pow Le.discriminant_estimates_le_bound
  have n1 := GrowthBounds.le_E_succ_of_Le hR (((w.add (b := 1) Le.discriminant_estimates_le_bound).pow (a2 _)).mul (Le.pow (a := 2) Le.discriminant_estimates_le_bound (w.mono (k := 4)))).mono
  have hE2PowLe : E 2 R ^ R ≤ E 4 R := GrowthBounds.up (GrowthBounds.le_E_succ_of_Le hR ((a2 0).pow (Le.pairSub r2)).mono)
  have hE3CubeLe : 3 * E 3 R ^ 3 ≤ E 4 R := GrowthBounds.le_E_succ_of_Le hR (Le.mul Le.discriminant_estimates_le_bound ((a3 0).pow Le.discriminant_estimates_le_bound)).mono
  have hrZeroCond : 65536 ≤ R := hR
  have key := fun j => (exists_relation_of_rigid_coordinate hR hα hβ (j := e j) fun L _ _ z v => by
    have := h _ ((ideal_condition_iff_point_condition (RingHom.ker_isPrime _) fun _ => Iff.rfl).2 v) (fun i => by simp [RingHom.mem_ker]) j
    rwa [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at this).elim fun f v =>
      integral_degree_and_height_bound_of_aeval_zero y (hα.trans r2) v.1 v.2.1 v.2.2 n1
  clear a2 a3 w n1 h
  change ∀ j, _ ∧ _ ≤ (E 3 R : ℝ) * (E 3 R * _ + 1) at key
  generalize E 2 R = Y, E 3 R = T, E 4 R = Z at *
  have hIntDeg : ∀ x ∈ univ.image fun j => b (e j), IsIntegral k x ∧ (minpoly k x).natDegree ≤ Y := fun x v => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 v
    exact (key j).1
  have hAdjoin := finrank_adjoin_le _ hIntDeg
  have := IntermediateField.finiteDimensional_adjoin fun x v => (hIntDeg x (mem_coe.1 v)).1
  have hMemAdjoin := fun j => IntermediateField.subset_adjoin k _ (mem_coe.2 (mem_image_of_mem (fun j => b (e j)) (mem_univ j)))
  replace hAdjoin := hAdjoin.trans ((Nat.pow_le_pow_right (by omega) (card_image_le.trans hγ)).trans hE2PowLe)
  generalize IntermediateField.adjoin k ((univ.image fun j => b (e j) : Finset ℂ) : Set ℂ) = K at this hAdjoin hMemAdjoin
  have hNumField : NumberField K := NumberField.of_module_finite k K
  have hNumFieldQ : NumberField (K.restrictScalars ℚ) := hNumField
  have hFinrankLe : Module.finrank ℚ K ≤ Z * d :=
    (Module.finrank_mul_finrank ℚ k K).ge.trans ((Nat.mul_le_mul hOneLeY hAdjoin).trans_eq (mul_comm _ _))
  refine ⟨K.restrictScalars ℚ, hNumFieldQ, Sum.elim (fun i => ⟨y i, K.algebraMap_mem (y i)⟩) fun j => ⟨_, hMemAdjoin j⟩, hFinrankLe,
    Sum.rec (fun _ => rfl) fun _ => rfl, ?_⟩
  have hb := CyclicIsogenyBounds.G.affine_height_embedding_invariance _ _ (algebraMap (K.restrictScalars ℚ) ℂ)
  have h0 : 0 ≤ ht y := by rw [ht_eq_sum_affine_height]; exact sum_nonneg fun _ _ => ((TorusUnlikelyIntersections.AlgebraicNumberHeights.height_estimates_hold k).1 _ 0).1
  rw [ht_eq_sum_affine_height, Fintype.sum_sum_type]
  refine (add_le_add ((sum_congr rfl fun i _ => (hb _).symm.trans (CyclicIsogenyBounds.G.affine_height_embedding_invariance _ _ (algebraMap k ℂ) (y i))).trans
    (ht_eq_sum_affine_height y).symm).le (sum_le_card_nsmul _ _ _ fun j _ => (hb _).ge.trans (key j).2)).trans ?_
  have t1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 (by omega)
  have t2 : ((univ : Finset γ).card : ℝ) ≤ T := Nat.cast_le.2 (hγ.trans hTowerThree)
  have hTCubeLe : 3 * (T : ℝ) ^ 3 ≤ Z := by exact_mod_cast hE3CubeLe
  have hOneLeTCube : 1 ≤ (T : ℝ) ^ 3 := one_le_pow₀ t1
  have hOneLeTH : 1 ≤ T * (H + 1) := one_le_mul_of_one_le_of_one_le t1 (by linarith)
  rw [nsmul_eq_mul]
  calc _ ≤ T ^ 3 * (H + 1) + T * (T * (T * (H + 1) + T * (H + 1))) := by
        gcongr
        nlinarith
    _ = 3 * T ^ 3 * (H + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hTCubeLe (by linarith)

end ZilberPink3.K
