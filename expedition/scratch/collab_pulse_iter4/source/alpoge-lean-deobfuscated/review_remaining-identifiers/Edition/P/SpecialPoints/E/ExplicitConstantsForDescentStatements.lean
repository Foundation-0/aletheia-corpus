/- Reading edition
Supplies explicit constants witnessing several existential height statements, polynomial
degree bounds for sums and bracket words, and a bounded-height kernel projector matrix
over a number field.
-/

import P.SpecialPoints.P.PolynomialValueDescentLemmas
import P.SpecialPoints.E.ExplicitInequalityBundle
import P.PureShimura.P.ProofsOfAuxiliaryAnalyticStatements
import P.PureShimura.R.RootWordProductsAndBoundedSolutions
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.PolynomialValueDescent
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def witnessRelation {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence PureShimura2.TangentSymplecticCorrespondence.PowerSeriesSolutionHeights PureShimura2.TangentSymplecticCorrespondence.WordAction PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords AlgebraicHeight Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem number_field_height_bound (r : ℕ) : rowSchedule (fun h : GeometricPointStabilizers.DenominatorHeightBound => h r) (r + 2) := fun k x B f hF h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact height_bound3 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg hFinrankNonneg hF]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_le_mulHeight (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem height_constant_witness (n : ℕ) : rowSchedule (fun h : BoundedBadPrimeProduct => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := number_field_height_bound n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, hRSpec, hRBound, r1, r2, hImageEq⟩ := isUniformizerFor.exists_bounded_denominator_and_padic_approx (fun L _ _ => exists_complex_auto_extending) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, hRSpec, hRBound, r1, r2, fun p v => hImageEq p v.ν v.σ v.add7 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem series_coeff_constant_witness (d J : ℕ) : rowSchedule (fun h : AlgebraicSeriesCoeffHeightBound => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → HasBoundedDenominator3 (X ^ k).exp x → HasBoundedDenominator3 (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → HasBoundedDenominator3 (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, hIsometryCongr, hFBound, hFSpec⟩ := exists_poly_eval_coeff_eq_zero (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((PowerSeriesSolutionHeights.lead _ F _ hIsometryCongr hFBound hFSpec).mono (mul_exp_pow_le_exp_pow a e (support_card_and_exponent_bounds le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem polynomial_bound_add2 (h : productCoeff (scale2^[a] R) P) (k : productCoeff (scale2^[a] R) Q) : productCoeff (scale2^[4 + a] R) (P + Q) := by
  have := poly_bound_sum_monomials (s := univ) (f := ![P, Q]) ((K.P.eq_zero_of_zsmul_eq_zero b (k := 2)).trans (ground_le_iterated_scale a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem polynomial_bound_mul2 (h : productCoeff (scale2^[a] R) P) (k : productCoeff (scale2^[a] R) Q) : productCoeff (scale2^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact boundedPoly_mul (c.trans (ground_le_iterated_scale a R)) h k ((K.P.eq_zero_of_zsmul_eq_zero b).trans (ground_le_iterated_scale a R))
theorem sum_mul_coeff_bound {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, productCoeff (scale2^[a] R) (f i))
    (k : ∀ i, productCoeff (scale2^[a] R) (g i)) : productCoeff (scale2^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact poly_bound_sum_monomials (l.trans (ground_le_iterated_scale _ R)) fun i _ => polynomial_bound_mul2 b c (h i) (k i)
theorem bracket_word_poly_bound {l r : ℕ} (H : Transfer4.WeightedLieData n l) (s : Small2 H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    productCoeff (scale2^[12 * w.length + 28] R) (dyadicScale H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.eq_zero_of_zsmul_eq_zero b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, productCoeff (scale2^[k] R) P → k ≤ l → productCoeff (scale2^[l] R) P := fun _ _ h l => permutation_expansion_mono h (iterated_scale_mono l R)
  have e : ∀ i j, productCoeff R ((1 : SquareMatrix n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [boundedPoly_C (of_int_cast_abs_le (c := 1) (by simpa using o) o), by simpa using boundedPoly_C (σ := σ) (bounded_zero3 (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, productCoeff R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [TriBits.ad_apply_eq_sum, Pi.single_apply] using boundedPoly_C (σ := σ) (of_int_cast_abs_le (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (sum_mul_coeff_bound (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := poly_bound_X (K := ℚ) o (z p.2)
    show productCoeff _ (PureShimura2.FiniteGrowthAlgebra.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [PureShimura2.FiniteGrowthAlgebra.x, t, sq, sq]
    exact polynomial_bound_add2 (a := 24) b (u _ (polynomial_bound_add2 (a := 8) b (u 0 (e i j) (by omega)) (polynomial_bound_mul2 (a := 0) b c x (E i j))) (by omega)) (polynomial_bound_mul2 (a := 16) b c
      (polynomial_bound_mul2 (a := 8) b c (u 0 (boundedPoly_C (bounded_inv (of_int_cast_abs_le (by simpa using K.P.eq_zero_of_zsmul_eq_zero b (k := 2)) o))) (by omega)) (polynomial_bound_mul2 (a := 0) b c x x))
      (u _ (sum_mul_coeff_bound (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem exists_bounded_kernel_projector (sl : BoundedSolutions) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : ScaleAtLeast65536 R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, HasBoundedDenominator3 E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ HasBoundedDenominator3 (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.eq_zero_of_zsmul_eq_zero b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := le_ack_iterate2 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (bounded_A_level b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact permutation_expansion_mono (sum_mul_coeff_bound (a := 0) b c (by omega) (fun _ => poly_bound_X o _) fun _ => poly_bound_X o _) (iterate_le_A_one_of_large (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact permutation_expansion_mono (polynomial_bound_add2 (a := 0) b (poly_bound_X o _) (boundedPoly_C (of_int_cast_abs_le (by simpa using o) o))) (iterate_le_A_one_of_large (k := 4 + 0) b)
      · rw [sub_zero]; exact poly_bound_X (o.trans l) _)
  obtain ⟨I, hISub, hISpec⟩ := exists_normalized_annihilator_matrix (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at hISub hISpec
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (hISub _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, HasBoundedDenominator3 (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, hTraceBounds, hTopGram⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).curve_valuation_ratio_cases)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((hISpec _).imp fun v => (q v).2)
    exact ⟨z, fun i => (hTraceBounds i).2, (q z).1 hTopGram⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨mem_of_fixed_by_automorphisms3 (fun L _ _ => exists_complex_auto_extending) k (v1 j i).curve_valuation_ratio_cases fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem embedding_constants_bound (sl : BoundedSolutions) (s : TaggedSlotIndex) {R₀ : ℕ} (b₀ : ScaleAtLeast65536 R₀) (scaleChain : Small2 s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, witnessRelation (fun h : CartanConjugacy => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, hC0Bound⟩ := (FiniteGrowthAlgebra.of_groundRelation ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).rank_four_ingredient_bound _ _ s.H s.hH.1 R₀ b₀ scaleChain
  obtain ⟨c₁, -, hC1Bound⟩ := PureShimura2.FiniteGrowthAlgebra.kernel_generators _ _ s.H s.hH.1
  have ok : ∀ c, PureShimura2.FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (hC1Bound ⊤ ℂ ⊤ (ok _)).2
  have hBoundStep := bounded_A_level b₀ 9
  have indexGridBound := bounded_A_level hBoundStep 1
  have hBoundAck := scaleChain.1.trans (le_ack_iterate2 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (val_prod_le_add (val_prod_le_add le_rfl le_rfl) (val_prod_le_add le_rfl le_rfl)).trans (iterate_le_A_one_of_large (k := 2) hBoundStep)
  have hPolyBound : Small2 s.H.L (A 1 (A 9 R₀)) := ⟨hBoundAck.trans (le_ack_iterate2 _ _), fun i j k => (scaleChain.2 i j k).trans (Nat.cast_le.2 ((le_ack_iterate2 9 _).trans (le_ack_iterate2 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((val_prod_le_add le_rfl le_rfl).trans (iterate_le_A_one_of_large (k := 1) (bounded_A_level (bounded_A_level indexGridBound 1) 3))).trans_eq (by simp only [A_comp_eq_add])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold ScaleAtLeast65536 at hBoundStep
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul hBoundAck hBoundAck, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have hLeAck := le_ack_iterate2 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.eq_zero_of_zsmul_eq_zero (bounded_A_level (bounded_A_level indexGridBound 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (UniformPowerComparison s.H s.μ w J) (bounded_A_level indexGridBound 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact permutation_expansion_mono (bracket_word_poly_bound indexGridBound cd s.H hPolyBound Sum.inr w i j) (iterate_le_A_one_of_four_mul_le (by omega))
    · exact permutation_expansion_mono (sum_mul_coeff_bound indexGridBound cd (by simp; omega) (bracket_word_poly_bound indexGridBound cd s.H hPolyBound Sum.inr w i) fun i => poly_bound_X ((K.P.eq_zero_of_zsmul_eq_zero indexGridBound).trans (ground_le_iterated_scale _ _)) _) (iterate_le_A_one_of_four_mul_le (by omega)))
  obtain ⟨M, m1, hMSpec, hMBound⟩ := exists_bounded_kernel_projector sl (Fin 2) (Fin s.s.N) indexGridBound (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, hLeMul, t, hTripleDiffZero, u4⟩ := hC0Bound ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [PureShimura2.FiniteGrowthAlgebra.tensorPow_one, PureShimura2.FiniteGrowthAlgebra.tensorPow_one, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) hTripleDiffZero
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (hLeMul p k).1
  obtain ⟨w, z, rfl⟩ := stepIndex u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have hWtNeZero : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have hMemIff : ∀ a, a ∈ perm2 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', hAdjointPairs, hKAddTwo, hLower, hFirstTerm, hMulLe⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (aeval_eq_zero_iff_weightTriangular _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * dyadicScale s.H w z = q from u4.symm]
          exact (hMemIff _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (hMSpec l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [aeval_eq_zero_iff_weightTriangular] at hMulLe
  have hMulVecMem : ∀ v, (∀ l, L l *ᵥ v = 0) → dyadicScale s.H w b *ᵥ v ∈ perm2 s Λ := fun v h => (hMemIff _).2 fun i a => by
    rw [← hMBound v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (hMulLe.2 i a j) (v j))
  refine ⟨k', b, hAdjointPairs, hKAddTwo, hLower.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(hFirstTerm i).1, HasBoundedDenominator3.mono (hFirstTerm i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, word_product_mem_group_of_subring _ w hWtNeZero _ b fun i => Subring.subset_closure ⟨i, rfl⟩, hMulLe.1, fun v => ⟨fun h => (e v).1 ((hMemIff _).2 (mul_vec_mem_of_reverse_inclusion (R.1 q m).1.1
      (R.1 _ (word_product_mem_group_of_subring _ w hWtNeZero ⊤ b fun _ => trivial)).1.1 _ (fun v a => (hMemIff _).1 (hMulVecMem v ((e v).1 ((hMemIff _).2 a)))) v ((hMemIff _).1 h))), hMulVecMem v⟩⟩
end PureShimuraBounds2.QuantitativeReduction.PolynomialValueDescent
