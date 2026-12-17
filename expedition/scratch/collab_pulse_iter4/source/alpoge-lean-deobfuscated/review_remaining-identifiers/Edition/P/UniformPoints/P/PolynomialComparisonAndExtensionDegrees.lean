/- Reading edition
Bounds field extension degrees and polynomial coefficient degrees, then develops valuation
comparisons for powers of linear forms attached to related parameter points.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
namespace UniformPoints2.PolynomialValuationComparison
section Transcendence3
open MvPolynomial IntermediateField Set Module
variable {k K ι τ ν : Type} [Field k] [Field K] [Algebra k K]

theorem is_transcendence_basis_of_integral_generators {x : ν → K} {y : ι → K} (hAlgIndep18 : AlgebraicIndependent k y) (top : adjoin k (range x) = ⊤)
    (h : ∀ l, IsIntegral (Algebra.adjoin k (range y)) (x l)) : IsTranscendenceBasis k y := by
  rw [hAlgIndep18.isTranscendenceBasis_iff_isAlgebraic, ← isAlgebraic_adjoin_iff_top]
  have : adjoin k (range x) ≤ (algebraicClosure (adjoin k (range y)) K).restrictScalars k :=
    adjoin_le_iff.2 (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (h l).isAlgebraic))
  exact ⟨fun a => mem_algebraicClosure_iff.1 (this (top ▸ mem_top))⟩

theorem finrank_adjoin_finset_le_pow {x : ν → K} {s : ℕ} (h : ∀ l, finrank k k⟮x l⟯ ≤ s) (T : Finset ν) : finrank k (adjoin k (x '' T)) ≤ s ^ T.card := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, image_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | cons a T ha ih =>
    rw [Finset.coe_cons, image_insert_eq, insert_eq, adjoin_union, Finset.card_cons, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (h a) ih)

theorem finrank_le_pow_of_generators [Fintype ν] {x : ν → K} {s : ℕ} (top : adjoin k (range x) = ⊤) (F : Type) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (h : ∀ l, finrank F F⟮x l⟯ ≤ s) : finrank F K ≤ s ^ Fintype.card ν := by
  have := finrank_adjoin_finset_le_pow h Finset.univ
  have t : adjoin F (range x) = ⊤ := eq_top_iff.2 fun a _ =>
    (adjoin_le_iff (T := (adjoin F (range x)).restrictScalars k)).2 (subset_adjoin F _) (top ▸ mem_top)
  rwa [Finset.coe_univ, image_univ, t, finrank_top', Finset.card_univ] at this

theorem finrank_adjoin_le_total_degree_of_relation {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {n : ℕ} {y : Fin n → F} (hAlgIndep18 : AlgebraicIndependent k y)
    {a : K} {A : MvPolynomial (Fin (n + 1)) k} (hAPos10 : A ≠ 0) (z : aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) A = 0) :
    finrank F F⟮a⟯ ≤ A.totalDegree := by
  have e : ((Polynomial.aeval a : Polynomial F →ₐ[F] K).restrictScalars k).comp ((Polynomial.mapAlgHom (aeval y)).comp
      (MvPolynomial.finSuccEquiv k n : _ →ₐ[k] _)) = aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) := algHom_ext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have hMapNe : (MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff hAlgIndep18).2 ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv k n).injective).2 hAPos10)
  have hRoot : Polynomial.aeval a ((MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom) = 0 := (DFunLike.congr_fun e A).trans z
  rw [adjoin.finrank (IsAlgebraic.isIntegral ⟨_, hMapNe, hRoot⟩)]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hRoot) hMapNe).trans (Polynomial.natDegree_map_le.trans
    ((natDegree_finSuccEquiv A).trans_le (degreeOf_le_totalDegree A 0)))

theorem not_independent_of_transcendence_basis_fin {n : ℕ} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (z : Fin (n + 1) → K) : ¬ AlgebraicIndependent k z := fun h => by
  have := h.cardinalMk_le_trdeg
  rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)

theorem exists_primitive_factorization {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {Q : MvPolynomial τ R} (h : Q ≠ 0) :
    ∃ c ≠ (0 : R), ∃ P : MvPolynomial τ R, (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ Q = C c * P := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨P, hP⟩ : C (Q.support.gcd fun α => Q.coeff α) ∣ Q := (C_dvd_iff_dvd_coeff _ _).2 fun α => by
    by_cases m : α ∈ Q.support
    · exact Finset.gcd_dvd m
    · rw [notMem_support_iff.1 m]
      exact dvd_zero _
  have le : ∀ q, (∀ α, q ∣ Q.coeff α) → q ∣ Q.support.gcd fun α => Q.coeff α := fun q d => Finset.dvd_gcd fun α _ => d α
  generalize (Q.support.gcd fun α => Q.coeff α) = c at hP le
  have c0 : c ≠ 0 := fun z => h (by rw [hP, z, C_0, zero_mul])
  refine ⟨c, c0, P, fun q d => isUnit_of_dvd_one ((mul_dvd_mul_iff_left c0).1 ?_), hP⟩
  rw [mul_one]
  refine le _ fun α => ?_
  rw [hP, coeff_C_mul]
  exact mul_dvd_mul_left c (d α)

def Control (d : ℕ) (Q : MvPolynomial τ (MvPolynomial ι k)) : Prop := ∀ α, (Q.coeff α).totalDegree ≤ d
theorem coeff_degree_bound_constant {d : ℕ} {c : MvPolynomial ι k} (h : c.totalDegree ≤ d) : Control d (C c : MvPolynomial τ _) := fun α => by
  classical
  rw [coeff_C]
  split_ifs
  · exact h
  · simp
theorem coeff_degree_bound_variable (i : τ) : Control 1 (X i : MvPolynomial τ (MvPolynomial ι k)) := fun α => by
  classical
  rw [X, coeff_monomial]
  split_ifs <;> simp
theorem coeff_degree_bound_mul {d e : ℕ} {P Q : MvPolynomial τ (MvPolynomial ι k)} (p : Control d P) (q : Control e Q) : Control (d + e) (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans (add_le_add (p _) (q _))
theorem coeff_degree_bound_aeval {f : ν → MvPolynomial τ (MvPolynomial ι k)} (h : ∀ i, Control 1 (f i)) (N : MvPolynomial ν k) : Control N.totalDegree (aeval f N) := by
  have hPowBound : ∀ i m, Control m (f i ^ m) := fun i m => by
    induction m with
    | zero => exact coeff_degree_bound_constant (c := 1) (by simp)
    | succ m ih => exact pow_succ (f i) m ▸ coeff_degree_bound_mul ih (h i)
  have pr : ∀ (d : ν → ℕ) (T : Finset ν), Control (∑ i ∈ T, d i) (∏ i ∈ T, f i ^ d i) := fun d T => by
    induction T using Finset.cons_induction with
    | empty => exact coeff_degree_bound_constant (c := 1) (by simp)
    | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      exact coeff_degree_bound_mul (hPowBound _ _) ih
  intro α
  rw [aeval_def, eval₂_eq, coeff_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  have := coeff_degree_bound_mul (coeff_degree_bound_constant (τ := τ) (c := C (N.coeff d)) (totalDegree_C _).le) (pr d d.support) α
  rw [zero_add] at this
  exact this.trans (le_totalDegree hd)

theorem exists_fin_range_cover_of_encard_le2 {α : Type} [Zero α] {S : Set α} {B : ℕ} (h : S.encard ≤ B) : ∃ b : Fin B → α, S ⊆ range b := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨e⟩ : Nonempty (S ↪ Fin B) := Function.Embedding.nonempty_of_card_le (by
    rw [← coe_fintypeCard] at h
    rw [Fintype.card_fin]
    exact_mod_cast h)
  exact ⟨Function.extend e Subtype.val 0, fun a ha => ⟨e ⟨a, ha⟩, e.injective.extend_apply _ _ _⟩⟩

theorem cmFieldPropertiesProof [Fintype ν] {x : ν → K} {s : ℕ} {u : K} (h : u ∈ Submodule.span k (range x) ^ s) :
    ∃ c : (Fin s → ν) → k, ∑ w, c w • ∏ a, x (w a) = u := by
  rw [Submodule.span_pow] at h
  refine (Submodule.mem_span_range_iff_exists_fun k).1 (Submodule.span_mono (fun a ha => ?_) h)
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 ha
  choose w hw using fun i => (f i).2
  exact ⟨w, by simp [List.prod_ofFn, hw]⟩

theorem sum_smul_extend_zero {M : Type} [AddCommGroup M] [Module k M] [Fintype ν] [Fintype ι] (e : ν ↪ ι) (μ : ν → M) (t : ι → k) :
    ∑ j, t j • Function.extend e μ 0 j = ∑ j, (t ∘ e) j • μ j :=
  (Fintype.sum_of_injective e e.injective _ _ (fun i hi => by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero])
    fun i => by rw [e.injective.extend_apply]; rfl).symm

theorem sum_smul_const_mul_var_eq [Fintype ν] [Fintype ι] (z : ν → K) (c : ι → ν → k) :
    ∑ j : ν × ι, c j.2 j.1 • (C (z j.1) * X j.2 : MvPolynomial ι K) = ∑ l, C (∑ w, c l w • z w) * X l := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [C_mul', C_mul', smul_assoc]

theorem coeff_linear_form_single [Fintype ι] (u : ι → K) (l : ι) : (∑ l, C (u l) * X l : MvPolynomial ι K).coeff (Finsupp.single l 1) = u l := by
  classical
  rw [coeff_sum, Finset.sum_eq_single l (fun a _ h => ?_) (by simp)]
  · simp
  · rw [coeff_C_mul, X, coeff_monomial, if_neg, mul_zero]
    exact fun e => h (Finsupp.single_left_injective one_ne_zero e)

end Transcendence3

open MvPolynomial IntermediateField Set
open UniformBounds2 (ht)
open BoundContext (maxValuation2)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {O : ValuationSubring K}

theorem gauss_norm_le_of_coeff_le {F : MvPolynomial τ K} {γ : O.ValueGroup} (h : ∀ α, O.valuation (F.coeff α) ≤ γ) : hNormSmul O F ≤ γ := Finset.sup_le fun α _ => h α
theorem valuation_coeff_le_gauss_norm (F : MvPolynomial τ K) (α : τ →₀ ℕ) : O.valuation (F.coeff α) ≤ hNormSmul O F := by
  by_cases m : α ∈ F.support
  · exact Finset.le_sup (f := fun α => O.valuation (F.coeff α)) m
  · rw [notMem_support_iff.1 m, map_zero]
    exact bot_le
theorem valuation_coeff_scaled_monomial_le (a : K) (β α : τ →₀ ℕ) : O.valuation ((C a * monomial β 1 : MvPolynomial τ K).coeff α) ≤ O.valuation a := by
  classical
  rw [coeff_C_mul, coeff_monomial]
  split_ifs <;> simp
theorem gauss_norm_linear_form (u : ι → K) : hNormSmul O (∑ l, C (u l) * X l : MvPolynomial ι K) = maxValuation2 O u := by
  refine le_antisymm (gauss_norm_le_of_coeff_le fun α => ?_) (Finset.sup_le fun l _ => coeff_linear_form_single u l ▸ valuation_coeff_le_gauss_norm _ _)
  rw [coeff_sum]
  exact O.valuation.map_sum_le fun l _ => (valuation_coeff_scaled_monomial_le _ _ _).trans (UniformBounds2.valuation_le_maxValuation O u l)
theorem gauss_norm_pow (g : UniformPoints2.gaussLemmaStatement) (F : MvPolynomial τ K) (J : ℕ) : hNormSmul O (F ^ J) = hNormSmul O F ^ J := by
  induction J with
  | zero =>
    rw [pow_zero, pow_zero]
    refine le_antisymm (gauss_norm_le_of_coeff_le fun α => ?_) ?_
    · simpa using valuation_coeff_scaled_monomial_le (O := O) 1 0 α
    · simpa using valuation_coeff_le_gauss_norm (O := O) (1 : MvPolynomial τ K) 0
  | succ J ih => rw [pow_succ, pow_succ, g, ih]

variable (k) in
def UniformPowerComparison (y : ι → K) (F G : MvPolynomial τ K) : Prop := ∃ g, ∀ J, Le k y g (F ^ J) (G ^ J)
theorem UniformPowerComparison.refl2 (y : ι → K) (F : MvPolynomial τ K) : UniformPowerComparison k y F F := ⟨0, fun _ => ⟨1, one_ne_zero, fun _ _ => by simp⟩⟩
theorem UniformPowerComparison.trans {y : ι → K} {F G H : MvPolynomial τ K} (a : UniformPowerComparison k y F G) (b : UniformPowerComparison k y G H) : UniformPowerComparison k y F H := by
  obtain ⟨g, a⟩ := a
  obtain ⟨g', b⟩ := b
  refine ⟨g' + g, fun J => ?_⟩
  obtain ⟨φ, hPhiSpec24, a⟩ := a J
  obtain ⟨ψ, hPsiNe, b⟩ := b J
  refine ⟨ψ * φ, mul_ne_zero hPsiNe hPhiSpec24, fun O o => ?_⟩
  rw [map_mul, mul_assoc, pow_add, ← mul_assoc (hNormSmul O _)]
  exact (mul_le_mul' le_rfl (a O o)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul' (b O o) le_rfl))
theorem share_channel_symm {X : Set (τ → k)} {x x' : τ → k} (h : CurveConnected X x x') : CurveConnected X x' x := by
  obtain ⟨E, _, _, c, α, v, v', a, b, d⟩ := h
  exact ⟨E, _, _, c, α, v', v, b, a, d⟩

theorem finrank_le_pow_of_translation_bound {M n s : ℕ} {x : Fin M → K} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (top : adjoin k (range x) = ⊤)
    (hyMem32 : ∀ i, y i ∈ UniformBounds2.toFamily2 k x) (hn : n ≤ M) (rel : BoundedAlgebraicRelations2 k s x) : Module.finrank (adjoin k (range y)) K ≤ s ^ M := by
  obtain ⟨y', rfl⟩ : ∃ y' : Fin n → K, y' = y := ⟨y, rfl⟩
  have m : ∀ i, y' i ∈ adjoin k (range y') := fun i => subset_adjoin k _ ⟨i, rfl⟩
  generalize adjoin k (range y') = F at m
  refine (finrank_le_pow_of_generators top F fun l => ?_).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨A, hAPos10, hAProp, hASpec⟩ := rel (n + 1) (by rw [Fintype.card_fin]; omega) (Fin.cons (x l) y')
    (Fin.cases (Submodule.subset_span ⟨l, rfl⟩) hyMem32) (not_independent_of_transcendence_basis_fin tb _)
  have e : algebraMap F K ∘ (fun i => (⟨y' i, m i⟩ : F)) = y' := rfl
  have hAlgIndep18 : AlgebraicIndependent k fun i => (⟨y' i, m i⟩ : F) := AlgebraicIndependent.of_comp F.val tb.1
  exact (finrank_adjoin_le_total_degree_of_relation hAlgIndep18 hAPos10 (by rw [e]; exact hASpec)).trans hAProp

theorem exists_linear_form_expansion_of_mem_pow {ν : Type} [Fintype ν] {x : ν → K} {s : ℕ} {u : ι → K} (h : ∀ l, u l ∈ UniformBounds2.toFamily2 k x ^ s) : ∃ t : (Fin s → ν) × ι → k,
    ∑ j, t j • (fun j : (Fin s → ν) × ι => (C (∏ a, x (j.1 a)) * X j.2 : MvPolynomial ι K)) j = ∑ l, C (u l) * X l := by
  choose c hc using fun l => cmFieldPropertiesProof (h l)
  exact ⟨fun j => c j.2 j.1, (sum_smul_const_mul_var_eq (fun w : Fin s → ν => ∏ a, x (w a)) c).trans (by simp only [hc])⟩

theorem linear_form_ne_zero {u : ι → K} (h : u ≠ 0) : (∑ l, C (u l) * X l : MvPolynomial ι K) ≠ 0 := fun z =>
  h (_root_.funext fun l => by rw [← coeff_linear_form_single u l, z]; rfl)

section
variable {ν : Type} {y : ι → K} (hAlgIndep18 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y)) {N : MvPolynomial (τ ⊕ ι ⊕ ν) k}
include hAlgIndep18
omit [Fintype ι] in
theorem exists_factorization_of_extended_degree {t : ν → k} {F : MvPolynomial τ K} (hN : numeral k y F = hScale8 (algebraMap K _ ∘ y) (specializeParams4 t N)) {δ : ℕ} (dg : ScaledPrimitiveForm k y δ F) :
    ∃ δ' ≤ N.totalDegree, ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), PrimitiveOfCoeffDegree δ' P ∧ specializeParams4 t N = C c * P := by
  have hValNe : specializeParams4 t N ≠ 0 := fun z => by
    obtain ⟨a, a0, P, pr, q⟩ := dg
    rw [hN, z, hScale8, map_zero, eq_comm, mul_eq_zero, C_eq_zero, hScale8, map_eq_zero_iff _ (map_injective _ hAlgIndep18)] at q
    exact not_isUnit_zero (pr.1 0 fun α => by simp [q.resolve_left a0])
  obtain ⟨a, a0, P, pr, q⟩ := exists_primitive_factorization hValNe
  refine ⟨_, Finset.sup_le fun α hα => ?_, a, a0, P, ⟨pr, rfl⟩, q⟩
  have : Control N.totalDegree (specializeParams4 t N) := coeff_degree_bound_aeval (by
    rintro (l | l | l)
    · exact coeff_degree_bound_variable l
    · exact coeff_degree_bound_constant (totalDegree_X l).le
    · exact coeff_degree_bound_constant ((totalDegree_C _).trans_le zero_le_one)) N
  have := this α
  rw [q, coeff_C_mul] at this
  exact (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left _ _) (mul_ne_zero a0 (mem_support_iff.1 hα))).trans this

theorem mutual_power_comparison_of_share_channel [Fintype ν] {ν' : Type} [Fintype ν'] {μ : ν → MvPolynomial τ K} (hN : ∀ t, numeral k y (∑ j, t j • μ j) = hScale8 (algebraMap K _ ∘ y) (specializeParams4 t N))
    {e : ν ↪ ν'} {X : Set (ν' → k)} {δ : ℕ}
    (im : (· ∘ e) '' X ≤ {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), PrimitiveOfCoeffDegree δ P ∧ specializeParams4 t N = C c * P})
    (hChannel2 : ∀ x x', (∀ t ∈ X, ScaledPrimitiveForm k y δ (∑ j, t j • Function.extend e μ 0 j)) → CurveConnected X x x' →
      UniformPowerComparison k y (∑ j, x' j • Function.extend e μ 0 j) (∑ j, x j • Function.extend e μ 0 j)) {z z' : ν' → k} (h : z = z' ∨ CurveConnected X z z') :
    UniformPowerComparison k y (∑ j, (z ∘ e) j • μ j) (∑ j, (z' ∘ e) j • μ j) ∧ UniformPowerComparison k y (∑ j, (z' ∘ e) j • μ j) (∑ j, (z ∘ e) j • μ j) := by
  rcases h with rfl | h
  · exact ⟨UniformPowerComparison.refl2 _ _, UniformPowerComparison.refl2 _ _⟩
  have dg : ∀ t ∈ X, ScaledPrimitiveForm k y δ (∑ j, t j • Function.extend e μ 0 j) := fun t ht => by
    obtain ⟨c, c0, P, pr, q⟩ := im ⟨t, ht, rfl⟩
    refine ⟨aeval (algebraMap K _ ∘ y) c, (map_ne_zero_iff _ hAlgIndep18).2 c0, P, pr, ?_⟩
    rw [sum_smul_extend_zero e μ t, hN, show specializeParams4 (t ∘ e) N = C c * P from q, hScale8, map_mul, map_C]
    rfl
  rw [← sum_smul_extend_zero e μ z, ← sum_smul_extend_zero e μ z']
  exact ⟨hChannel2 _ _ dg (share_channel_symm h), hChannel2 _ _ dg h⟩
end

theorem vertexProduct (hGauss : UniformPoints2.gaussLemmaStatement) (hNormCoeffs : UniformPoints2.normCoeffsAndDegree) (hComputable15 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : UniformPoints2.vectorComparisonFromInputs := by
  rintro hPrem hExists ⟨c₁, k₁, hPrimitiveProjection⟩ ⟨c₂, k₂, con⟩ hChannel2 lie
  obtain ⟨f, kf, hf⟩ : ∃ f : ℕ → ℕ, Computable f ∧ ∀ s, f s = s + s + (s + 2) * s ^ s :=
    ⟨_, ((hComputable15 _ _).2 ((hComputable15 _ _).2 Computable.id Computable.id).1 ((hComputable15 _ _).2 ((hComputable15 _ _).2 Computable.id (Computable.const 2)).1
      ((hComputable15 _ _).2 Computable.id Computable.id).2.2.1).2.1).1, fun _ => rfl⟩
  have a1 : Computable fun s => f s + 1 := ((hComputable15 f fun _ => 1).2 kf (Computable.const 1)).1
  have a2 : Computable fun s => c₂ (c₁ (f s)) := k₂.comp (k₁.comp kf)
  have a3 := ((hComputable15 _ _).2 a1 a2).2.1
  have hComp := ((hComputable15 _ _).2 a3 (Computable.const 1)).1
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, hComp, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac M hM x x1 top rel U hU
  obtain ⟨n, hn, y, hAlgIndep18, hyMem32, hh, int⟩ := hPrem k K (Fin M) x
  have tb := is_transcendence_basis_of_integral_generators hAlgIndep18 top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (finrank_le_pow_of_translation_bound tb top hyMem32 hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, hNLe, hN⟩ := hExists k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => gauss_norm_le_of_coeff_le fun α => (valuation_coeff_scaled_monomial_le _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => UniformBounds2.valuation_le_inv_height x O _).trans_eq (by simp)
  replace hNLe : N.totalDegree ≤ f s := hNLe.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using hPrimitiveProjection (f s) k _ _ _ N cd hNLe
  choose S Sc hS using fun δ => con (c₁ (f s)) k (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => exists_fin_range_cover_of_encard_le2 (Sc δ)
  have hAlgIndep : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    hAlgIndep18.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), UniformPowerComparison k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      UniformPowerComparison k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, htEq⟩ := exists_linear_form_expansion_of_mem_pow (hU i).2
    rw [← hμ] at htEq
    obtain ⟨δ, dg⟩ := (hNormCoeffs k K fg _ ac ne _ y tb _).2.1 (linear_form_ne_zero (hU i).1)
    rw [← htEq] at dg ⊢
    obtain ⟨δ', le, h⟩ := exists_factorization_of_extended_degree hAlgIndep (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans hNLe)⟩, r), mutual_power_comparison_of_share_channel hAlgIndep hN (im δ').le
      (fun x x' => hChannel2 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, hijLt, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, hijLt, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact hijLt.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, hijLt, g, fun J => ?_⟩
  obtain ⟨φ, hPhiSpec24, h⟩ := hg J
  refine ⟨φ, hPhiSpec24, fun O b pd => ?_⟩
  have hLie := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O hLie
  rwa [gauss_norm_pow hGauss, gauss_norm_pow hGauss, gauss_norm_linear_form, gauss_norm_linear_form, ← hh O hLie.1] at this

end UniformPoints2.PolynomialValuationComparison
