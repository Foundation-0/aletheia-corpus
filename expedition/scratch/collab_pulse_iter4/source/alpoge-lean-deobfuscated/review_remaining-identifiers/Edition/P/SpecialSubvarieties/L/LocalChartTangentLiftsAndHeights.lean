/- Reading edition
Develops local algebraic charts, showing derivations act through coordinate weights,
tangent vectors are determined by free coordinates via implicit coefficients, tangent
vectors lift, and normalized heights behave under restriction and sums.
-/

import P.SpecialSubvarieties.P.PolynomialHomogenizationBounds
import P.MixedShimura.N.NormalizedHeightSubfields

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Height
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
open MixedShimura2.Special2 (ComplexSubfield ht)
open MixedShimura2.Special2.ResidueBox (boundedNormalizedHeight normHeight_nonneg normHeight_le_tupleHeight ht_eq)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem LocalAlgebraicChart.mono (h : LocalAlgebraicChart X Z z I P) (l : X ≤ Y) : LocalAlgebraicChart Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem LocalAlgebraicChart.map {K : Type} [Field K] (h : LocalAlgebraicChart X Z z I P) (φ : F →+* K) : LocalAlgebraicChart X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((ring_hom_aeval_derivative (v := 0) φ f).1.trans e)), h.sz,
    fun j => (ring_hom_aeval_derivative (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((ring_hom_aeval_derivative (v := 0) φ _).1.trans e)), h.free⟩
theorem derivation_aeval_eq_coordWeight (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = coordWeight z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [coordWeight_C]; simp
  | add p q hp hq => rw [map_add, map_add, directional_deriv_add2, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, directional_deriv_mul2, hp, aeval_X, coeff_deriv_X]; rfl
theorem tangent_eq_sum_free_coords (sep : ∀ j, aeval (z ∘ extendIndex I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, coordWeight z v (rename (extendIndex I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * realPeriodCoords z I P s j := by
  simp only [realPeriodCoords, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((derivative_rename_option v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem implicitCoeff_free_eq_ite [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    realPeriodCoords z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [realPeriodCoords, h, e, Pi.single_apply, eq_comm]

theorem prime_to_p_torsion_generation2 : PrimeToPTorsionGeneration := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m hDataZ
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := exists_generic_point_of_local_chart (h.map φ) hY m hDataZ
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (ring_hom_aeval_derivative (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ extendIndex I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * realPeriodCoords ζ I P s j) → ∀ f, aeval ζ f = 0 → coordWeight ζ v f = 0 := fun v hvExpand f e => by
    obtain ⟨δ, hδ⟩ := BoxAuxIndex.exists_derivation_of_transcendence_basis3 _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := tangent_eq_sum_free_coords sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← derivation_aeval_eq_coordWeight, b _ (rename6 (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [hvExpand j, this]
    rw [this, ← derivation_aeval_eq_coordWeight, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 hDetermining f e => (aeval_derivation_poly _ _).trans
    (key _ (tangent_eq_sum_free_coords sep fun j => (aeval_derivation_poly _ _).symm.trans (hDetermining j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ extendIndex I j) (pderiv none (P j)) ≠ 0) →
      aeval y (coordWeight MvPolynomial.X (fun l => -rename (extendIndex I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (extendIndex I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ extendIndex I j) (pderiv none (P j))) * coordWeight y (realPeriodCoords y I P s) f := fun K _ y hy => by
    rw [aeval_derivation_poly, coordWeight, coordWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, realPeriodCoords, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [implicitCoeff_free_eq_ite h.free]) f e)), ev⟩

variable [CharZero F]

theorem LocalAlgebraicChart.implicitCoeff_mem_tangent (h : LocalAlgebraicChart Y Z z I P) (hY : ScaleAtLeast65536 Y) (m : Fintype.card ι ≤ Y) (hDataZ : slotDegree 20 Y ≤ Z) (s : σ) :
    realPeriodCoords z I P s ∈ tangentSpace3 Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := prime_to_p_torsion_generation2 _ _ _ _ _ _ _ _ h hY m hDataZ
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem HasLocalProductExpansion.exists_compatible_local_charts [Fintype γ] (h : HasLocalProductExpansion X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    LocalAlgebraicChart (slotDegree 4 X) (slotDegree 40 Y) z (Sum.elim J (c ∘ I)) P ∧ LocalAlgebraicChart (slotDegree 4 X) (slotDegree 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ tangentSpace3 Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (GrowthBounds.exponent_le_slotDegree 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := matrixTracedHeight.exists_compatible_local_charts h.diagonal_equalizer_stable (le_trans (by norm_num) h.hundred_le_lam) (l.trans (GrowthBounds.exponent_le_slotDegree 40 Y)) c
  have e : X + X * X ≤ slotDegree 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .pairSub le_rfl | exact .pairSub ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.hundred_le_lam
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • realPeriodCoords z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).implicitCoeff_mem_tangent (h.hundred_le_lam.mono l) (h.card.trans l)
      (GrowthBounds.tower_mono_height (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, implicitCoeff_free_eq_ite a.free]
  simp

theorem HasLocalProductExpansion.lift [Fintype γ] (h : HasLocalProductExpansion X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ tangentSpace3 (slotDegree 4 X) (z ∘ e)) :
    ∃ v ∈ tangentSpace3 Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.exists_compatible_local_charts e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.model_hom_ext_of_projection (sub_mem (tangent_space_comp (tangent_space_antitone h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem HasLocalProductExpansion.exists_extension_mem_relTangent {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : HasLocalProductExpansion X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ relativeTangent (slotDegree 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ relativeTangent Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, mem_relative_tangent_iff.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : ComplexSubfield} [NumberField k]
theorem one_le_field_finrank : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem hPos12 (x : ι → k) : 0 ≤ ht x := (ht_eq x).symm ▸ Finset.sum_nonneg fun i _ => normHeight_nonneg _
theorem ht_comp_injective_le (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [ht_eq, ht_eq]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => boundedNormalizedHeight (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => normHeight_nonneg _)
theorem ht_sum_elim (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [ht_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem affine_height_sum_le {α : Type} (s : Finset α) (x : α → k) : boundedNormalizedHeight (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, boundedNormalizedHeight (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [boundedNormalizedHeight, ← Finset.sum_div]
  rw [div_le_iff₀ one_le_field_finrank, add_mul, div_mul_cancel₀ _ one_le_field_finrank.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) one_le_field_finrank.le) _)
theorem affine_height_mul_le2 (x y : k) : boundedNormalizedHeight (x * y) ≤ boundedNormalizedHeight x + boundedNormalizedHeight y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) one_le_field_finrank.le).trans_eq (add_div _ _ _)
theorem affine_height_int_cast_le_abs (n : ℤ) : boundedNormalizedHeight (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, boundedNormalizedHeight (n : k) ≤ n := fun n => by simpa [boundedNormalizedHeight] using affine_height_sum_le (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [boundedNormalizedHeight, logHeight₁_neg] using this n
theorem affine_height_aeval_le (t : σ → k) {f : MvPolynomial σ ℤ} (h : Condition X f) :
    boundedNormalizedHeight (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ h
  have t0 := hPos12 t
  rw [f.as_sum, map_sum]
  refine (affine_height_sum_le _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [aeval_monomial_eq, eq_intCast]
    refine (affine_height_mul_le2 _ _).trans (add_le_add ((affine_height_int_cast_le_abs _).trans (h2 μ)) ((MixedShimura2.Special2.ResidueBox.normalized_height_prod_pow_le _).trans ?_))
    rw [ht_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [boundedNormalizedHeight, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (normHeight_nonneg _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (support_card_le_of_total_degree_le3 h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem LocalAlgebraicChart.ht {z : ι → k} (h : LocalAlgebraicChart X Z z I P) (hX : ScaleAtLeast65536 X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ slotDegree 12 X * (MixedShimura2.Special2.ht (z ∘ I) + 1) := by
  have t0 := hPos12 (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ slotDegree 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .pairSub le_rfl | exact .pairSub ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .of_nat2 (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [ht_eq, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, boundedNormalizedHeight (((U (P j)).map (intPolyEval (z ∘ I))).coeff i) ≤ K * (MixedShimura2.Special2.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact affine_height_aeval_le _ (coeff_bound_option (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((aeval_eq_eval_option (z ∘ extendIndex I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [aeval_eq_eval_option, pderiv_none_eq_derivative2, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := intPolyEval (z ∘ I))).trans (pi_mul_U (h.sz j))
  change ((U (P j)).map (intPolyEval (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (intPolyEval (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (intPolyEval (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have hCoeffNeZero : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (MixedShimura2.Special2.K.logHeight_monic_root_le (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ hCoeffNeZero, neg_add_cancel])) (one_le_field_finrank (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ one_le_field_finrank.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (affine_height_mul_le2 (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (MixedShimura2.Special2.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * MixedShimura2.Special2.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem HasLocalProductExpansion.ht [Fintype γ] {z : ι → k} (h : HasLocalProductExpansion X Y z) (c : γ → ι) (h0 : ∀ v ∈ tangentSpace3 Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ slotDegree 16 X * (MixedShimura2.Special2.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.exists_compatible_local_charts c
  have one : 1 ≤ slotDegree 40 Y := le_trans (by norm_num) (((h.hundred_le_lam.slotDegree 4).mono h.le).slotDegree 40)
  have m := h.card.trans (GrowthBounds.exponent_le_slotDegree 4 X)
  have := a.ht (h.hundred_le_lam.slotDegree 4) m ((Fintype.card_le_of_injective _ (injective_of_indep a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.model_hom_ext_of_projection (tangent_space_comp (tangent_space_antitone h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [GrowthBounds.tower_comp, Sum.comp_elim, ht_sum_elim, ht_eq (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (ht_comp_injective_le (z ∘ c) (injective_of_indep b.ind one)) 1) (Nat.cast_nonneg _))
end

end ZilberPink3.matrixTracedHeight
