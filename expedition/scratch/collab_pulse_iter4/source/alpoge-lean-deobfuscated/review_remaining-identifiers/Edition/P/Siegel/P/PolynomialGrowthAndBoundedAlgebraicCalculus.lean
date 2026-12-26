/- Reading edition
Develops a calculus of polynomially growing functions and dyadic boundedness for integer
polynomials and algebraic elements, covering monotonicity, sums, products, substitution,
shearing evaluation and finite spanning rank.
-/

import P.Siegel.A.AlgebraicHeightBoundHypotheses
set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration.Height3
open MvPolynomial

def encodedChartWitness (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace encodedChartWitness
variable {f f' : ℕ → ℕ}
theorem const (a : ℕ) : encodedChartWitness fun _ => a :=
  ⟨a, fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)⟩
theorem id2 : encodedChartWitness fun X => X := ⟨1, fun X _ => by simp⟩
theorem mul (h : encodedChartWitness f) (h' : encodedChartWitness f') : encodedChartWitness fun X => f X * f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun X hX => by rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)⟩
theorem add (h : encodedChartWitness f) (h' : encodedChartWitness f') : encodedChartWitness fun X => f X + f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun X hX => ?_⟩
  have a : f X ≤ X ^ (c + c') := (h X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : f' X ≤ X ^ (c + c') := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := Nat.mul_le_mul_left (X ^ (c + c')) hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
end encodedChartWitness

abbrev productCoeff {τ : Type} (f : MvPolynomial τ ℤ) (Y : ℕ) : Prop := HasPermutationExpansion f Y (2 ^ Y)
abbrev IsBoundedAlgebraic {σ L : Type} [Field L] (T : σ → L) (a : L) (Y : ℕ) : Prop := diagonalEqualizer T a Y (2 ^ Y)
theorem twice_last_radius_le_twice_total {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h
theorem one_le_two_pow_real (a : ℕ) : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
theorem natCast_le_two_pow_real {n a : ℕ} (h : n ≤ 2 ^ a) : (n : ℝ) ≤ 2 ^ a := by exact_mod_cast h

section
variable {τ : Type} {f f' : MvPolynomial τ ℤ} {Y Y' : ℕ}
theorem permutation_expansion_mono (h : productCoeff f Y) (hY : Y ≤ Y') : productCoeff f Y' := h.mono hY (twice_last_radius_le_twice_total hY)
theorem boundedPoly_mul (h : productCoeff f Y) (h' : productCoeff f' Y') : productCoeff (f * f') (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem coeffBound_sub (h : productCoeff f Y) (h' : productCoeff f' Y) : productCoeff (f - f') (Y + 1) :=
  (h.sub2 h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem natConst_polyBounded {n : ℕ} (h : n ≤ 2 ^ Y) : productCoeff (C (n : ℤ) : MvPolynomial τ ℤ) Y :=
  (HasPermutationExpansion.C (n : ℤ)).mono (Nat.zero_le Y) (by simpa using natCast_le_two_pow_real h)
theorem poly_bound_X (i : τ) : productCoeff (X i : MvPolynomial τ ℤ) 1 := (HasPermutationExpansion.X i).mono le_rfl (by norm_num)
theorem coeffBound_pow (h : productCoeff f Y) (n : ℕ) : productCoeff (f ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem polyBounded_aeval_comp {τ' : Type} {x : τ → MvPolynomial τ' ℤ} (h : productCoeff f Y) (hx : ∀ i, productCoeff (x i) Y') :
    productCoeff (aeval x f) (Y + Y' * Y) :=
  (h.comp (one_le_two_pow_real Y') hx).mono (Nat.le_add_left _ _) (by rw [← pow_mul, ← pow_add])
theorem natAbs_le_of_const_polyBounded {n : ℤ} (h : productCoeff (C n : MvPolynomial τ ℤ) Y) : n.natAbs ≤ 2 ^ Y := by
  have := h 0 1 le_rfl (by simp)
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, one_pow, mul_one] at this
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this
theorem coeffBound_linear_combo {a b : ℕ} (ha : a ≤ 2 ^ Y) (hb : b ≤ 2 ^ Y) (i j : τ) :
    productCoeff (C (a : ℤ) * X i - C (b : ℤ) * X j : MvPolynomial τ ℤ) (Y + 1 + 1) :=
  coeffBound_sub (boundedPoly_mul (natConst_polyBounded ha) (poly_bound_X i)) (boundedPoly_mul (natConst_polyBounded hb) (poly_bound_X j))
theorem indep_mono3 {F : Type} [Field F] {t : τ → F} (h : Indep t Y') (hY : Y ≤ Y') : Indep t Y :=
  fun f hf => h f (permutation_expansion_mono hf hY)
end

section
variable {σ L : Type} [Field L] {T : σ → L} {a b : L} {Y Y' : ℕ}
theorem boundedAlgebraic_mono (h : IsBoundedAlgebraic T a Y) (hY : Y ≤ Y') : IsBoundedAlgebraic T a Y' := h.mono hY (twice_last_radius_le_twice_total hY)
theorem isBoundedAlgebraic_mul2 (h : IsBoundedAlgebraic T a Y) (h' : IsBoundedAlgebraic T b Y') : IsBoundedAlgebraic T (a * b) (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem isBoundedAlgebraic_add2 (h : IsBoundedAlgebraic T a Y) (h' : IsBoundedAlgebraic T b Y) : IsBoundedAlgebraic T (a + b) (Y + 1) :=
  (h.add h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem natCast_boundedAlgebraic {n : ℕ} (h : n ≤ 2 ^ Y) : IsBoundedAlgebraic T (n : L) Y := (diagonalEqualizer.natCast n).mono (Nat.zero_le Y) (natCast_le_two_pow_real h)
theorem isBoundedAlgebraic_pow2 (h : IsBoundedAlgebraic T a Y) (n : ℕ) : IsBoundedAlgebraic T (a ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem zero_boundedAlgebraic : IsBoundedAlgebraic T 0 Y := by simpa using natCast_boundedAlgebraic (T := T) (Nat.zero_le (2 ^ Y))
theorem coeff_map_mem_of_forall_mem {τ S : Type} [SetLike S L] [SubringClass S L] (A : S) {w : τ → L} (hw : ∀ i, w i ∈ A)
    (q : Polynomial (MvPolynomial τ ℤ)) (k : ℕ) : (q.map (intPolyEval w)).coeff k ∈ A := by
  rw [Polynomial.coeff_map]; exact aeval_mem A hw _
theorem shear_map_eval_eq_aeval {τ : Type} (w : τ → L) (c : τ → ℕ) (t : L) (f : MvPolynomial τ ℤ) :
    ((aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) f :
      Polynomial (MvPolynomial τ ℤ)).map (intPolyEval w)).eval t = aeval (fun i => w i + c i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; simp
variable [CharZero L]
theorem mem_of_natCast_mul_mem2 {n : ℕ} (n0 : 0 < n) (h : (n : L) * a ∈ integralClosureSubring T) : a ∈ integralClosureSubring T := by
  have := mul_mem (rat_mem_rational_hull T (n : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0.ne')] at this

theorem scaled_aeval_boundedAlgebraic (h1 : hMulBound6) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {w : τ → L} {ν : ℕ} (hf : productCoeff f Y)
    (hPos35 : 0 < ν) (hν : ν ≤ 2 ^ Y) (hw : ∀ i, IsBoundedAlgebraic T (ν * w i) Y) : IsBoundedAlgebraic T (ν ^ Y * aeval w f) (2 * Y * Y + Y) := by
  have hWMem : ∀ i, w i ∈ integralClosureSubring T := fun i => mem_of_natCast_mul_mem2 hPos35 (hw i).mem_adjoin
  refine ⟨?_, fun φ ρ hρ hT => ?_⟩
  · rw [f.as_sum, map_sum, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    have hd : ∑ i, μ i ≤ Y := by
      have := (le_totalDegree hμ).trans (h1 τ f _ _ hf).1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
    have e : (ν : L) ^ Y * aeval w (monomial μ (f.coeff μ)) =
        ((f.coeff μ : ℤ) : L) * ν ^ r * ∏ i, (ν * w i) ^ μ i := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hr]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, algebraMap_int_eq, eq_intCast]
      ring
    rw [e]
    exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (prod_mem fun i _ => pow_mem (hw i).1 _)
  · have b : ∀ i, ‖val φ (w i)‖ ≤ 2 ^ Y * ρ ^ Y := fun i => by
      have := (hw i).2 φ ρ hρ hT
      rw [val_mul52 φ (natCast_mem _ _) (hWMem i), val_natCast2, norm_mul, Complex.norm_natCast] at this
      exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 hPos35)).trans this
    have c := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_two_pow_real Y) (one_le_pow₀ hρ)) b
    rw [val_mul52 φ (pow_mem (natCast_mem _ _) _) (aeval_mem _ hWMem f), valuation_pow2 φ (natCast_mem _ _), val_natCast2,
      val_aeval6 φ hWMem, norm_mul, norm_pow, Complex.norm_natCast]
    have d := natCast_le_two_pow_real hν
    calc _ ≤ ((2 : ℝ) ^ Y) ^ Y * (2 ^ Y * (2 ^ Y * ρ ^ Y) ^ Y) := by gcongr
      _ = 2 ^ (2 * Y * Y + Y) * ρ ^ (Y * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by nlinarith)) (by positivity)

def scaledRootBound (Y : ℕ) : ℕ := 2 * Y * Y + Y + 1 + Y * (Y * Y + Y) + Y

theorem isBoundedAlgebraic_scaled_root2 (h1 : hMulBound6) (h4 : HeightBoundStatement4) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {τ : Type} [Fintype τ]
    {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d ν : ℕ} {w : τ → L} {s t : L} (hd : q.natDegree = d) (hDegLe23 : d ≤ Y)
    (lc : q.coeff d = C N) (hPos13 : N ≠ 0) (hq : ∀ k, productCoeff (q.coeff k) Y) (hPos35 : 0 < ν) (hν : ν ≤ 2 ^ Y)
    (hw : ∀ i, IsBoundedAlgebraic T (ν * w i) Y) (hs : IsBoundedAlgebraic T s Y) (s0 : (Polynomial.C s).coeff d = 0)
    (e : (q.map (intPolyEval w)).eval t = s) : IsBoundedAlgebraic T ((ν ^ Y * N.natAbs : ℕ) * t) (scaledRootBound Y) := by
  have hN : IsBoundedAlgebraic T (N : L) Y := (diagonalEqualizer.diagonalEqualizer_intCast N).mono (Nat.zero_le Y) (by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast natAbs_le_of_const_polyBounded (lc ▸ hq d))
  have hp := isBoundedAlgebraic_pow2 (natCast_boundedAlgebraic (T := T) hν) Y
  obtain ⟨p, hp'⟩ : ∃ p, p = Polynomial.C ((ν : L) ^ Y) * (q.map (intPolyEval w) - Polynomial.C s) := ⟨_, rfl⟩
  have co : ∀ k, p.coeff k = ν ^ Y * aeval w (q.coeff k) + -(ν ^ Y * (Polynomial.C s).coeff k) := fun k => by
    rw [hp', Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, eval_hom_apply]; ring
  have cd : p.coeff d = ν ^ Y * N := by rw [co, s0, lc]; simp
  have c0 : p.coeff d ≠ 0 := by
    rw [cd]; exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hPos35.ne')) (Int.cast_ne_zero.2 hPos13)
  have nd : p.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    rw [hp']
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le) c0
  have ld : p.leadingCoeff = ν ^ Y * N := by rw [Polynomial.leadingCoeff, nd, cd]
  have hc : ∀ k, IsBoundedAlgebraic T (p.coeff k) (2 * Y * Y + Y + 1) := fun k => by
    rw [co]
    refine isBoundedAlgebraic_add2 (scaled_aeval_boundedAlgebraic h1 (hq k) hPos35 hν hw) (boundedAlgebraic_mono (isBoundedAlgebraic_mul2 hp (?_ : IsBoundedAlgebraic T _ Y)).neg2 (by nlinarith))
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hs, zero_boundedAlgebraic]
  have coordinate_height_transfer : p.eval₂ (RingHom.id L) t = 0 := by
    rw [Polynomial.eval₂_id, hp', Polynomial.eval_mul, Polynomial.eval_sub, e, Polynomial.eval_C (a := s), sub_self,
      mul_zero]
  have key := (h4 σ L T hT (ν ^ Y * N * t) (2 * Y * Y + Y + 1 + Y * (Y * Y + Y)) _ (one_le_two_pow_real _)).2.1
    p.integralNormalization (Polynomial.monic_integralNormalization (by rintro rfl; exact c0 rfl))
    (ld ▸ Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) coordinate_height_transfer fun _ h => h) fun k hk => by
      rw [Polynomial.natDegree_integralNormalization] at hk ⊢
      rw [Polynomial.integralNormalization_coeff_ne_natDegree hk.ne, ld]
      exact (boundedAlgebraic_mono (isBoundedAlgebraic_mul2 (hc k) (isBoundedAlgebraic_pow2 (isBoundedAlgebraic_mul2 hp hN) _)) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)).mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  have hScaledBound : IsBoundedAlgebraic T (ν ^ Y * N * t) (scaledRootBound Y) := key.mono (Nat.le_add_right _ _) (by
    rw [Polynomial.natDegree_integralNormalization, nd, scaledRootBound, pow_add _ _ Y, mul_comm]
    exact mul_le_mul_of_nonneg_left (natCast_le_two_pow_real (hDegLe23.trans Nat.lt_two_pow_self.le)) (by positivity))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · simpa using hScaledBound
  · simpa using hScaledBound.neg2
end

def IsSpannedByAtMost {L : Type} [Field L] (K E : Set L) (n : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  Fintype.card ι ≤ n ∧ ∀ x ∈ E, ∃ c : ι → L, (∀ i, c i ∈ K) ∧ x = ∑ i, c i * b i
section
variable {L : Type} [Field L]
theorem IsSpannedByAtMost.mono {K K' E E' : Set L} {n n' : ℕ} (h : IsSpannedByAtMost K E n) (hK : K ⊆ K') (hE : E' ⊆ E) (hn : n ≤ n') :
    IsSpannedByAtMost K' E' n' := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  exact ⟨ι, _, b, h1.trans hn, fun x hx => (h2 x (hE hx)).imp fun c hc => ⟨fun i => hK (hc.1 i), hc.2⟩⟩
theorem IsSpannedByAtMost.trans {K E E' : Set L} {n n' : ℕ} (h : IsSpannedByAtMost K E n) (h' : IsSpannedByAtMost E E' n') : IsSpannedByAtMost K E' (n' * n) := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  obtain ⟨ι', _, b', hCardBound, h2'⟩ := h'
  refine ⟨ι' × ι, inferInstance, fun p => b p.2 * b' p.1, by rw [Fintype.card_prod]; exact Nat.mul_le_mul hCardBound h1,
    fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h2' x hx
  choose d hd e using fun j => h2 (c j) (hc j)
  refine ⟨fun p => d p.1 p.2, fun p => hd _ _, ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [e j, Finset.sum_mul]; simp only [mul_assoc]
variable {K : Type} [Field K] [Algebra K L]
theorem taggedMatrixRank_finrank (E : IntermediateField K L) [FiniteDimensional K E] :
    IsSpannedByAtMost (Set.range (algebraMap K L)) (E : Set L) (Module.finrank K E) := by
  refine ⟨Fin (Module.finrank K E), inferInstance, fun i => Module.finBasis K E i, by simp, fun x hx =>
    ⟨fun i => algebraMap K L ((Module.finBasis K E).repr ⟨x, hx⟩ i), fun i => ⟨_, rfl⟩, ?_⟩⟩
  have := congrArg E.val ((Module.finBasis K E).sum_repr ⟨x, hx⟩)
  rw [map_sum] at this
  simp only [map_smul] at this
  simp only [Algebra.smul_def] at this
  exact this.symm
theorem finrank_le_of_bound (E : IntermediateField K L) {n : ℕ} (h : IsSpannedByAtMost (Set.range (algebraMap K L)) (E : Set L) n) :
    FiniteDimensional K E ∧ Module.finrank K E ≤ n := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  have le : Subalgebra.toSubmodule E.toSubalgebra ≤ Submodule.span K (Set.range b) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := h2 x hx
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hc i
    rw [← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := FiniteDimensional.span_of_finite K (Set.finite_range b)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card b).trans h1)⟩
theorem spannedByAtMost_adjoin_root {p : Polynomial L} (p0 : p ≠ 0) (hc : ∀ k, p.coeff k ∈ Set.range (algebraMap K L)) {t : L}
    (ht : p.eval t = 0) :
    IsSpannedByAtMost (Set.range (algebraMap K L)) (IntermediateField.adjoin K {t} : Set L) p.natDegree := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 hc)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [Polynomial.eval_map_algebraMap] at ht
  have hi : IsIntegral K t := IsAlgebraic.isIntegral ⟨q, q0, ht⟩
  have := IntermediateField.adjoin.finiteDimensional hi
  refine (taggedMatrixRank_finrank _).mono subset_rfl subset_rfl ?_
  rw [IntermediateField.adjoin.finrank hi, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t q0 ht)
theorem range_algebraMap_eq (E : IntermediateField K L) : Set.range (algebraMap E L) = (E : Set L) := Subtype.range_coe
theorem adjoin_subset_of_subfield {E : Subfield L} {s : Set L} (hK : ∀ a, algebraMap K L a ∈ E) (hs : s ⊆ E) :
    (IntermediateField.adjoin K s : Set L) ⊆ E :=
  IntermediateField.adjoin_le_iff (T := E.toIntermediateField hK).2 hs
theorem finiteDimensional_adjoin_range [Algebra.IsAlgebraic K L] {ι : Type} [Finite ι] (x : ι → L) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
end
end Siegel2.FrobeniusProjectiveFiltration.Height3
