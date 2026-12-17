/- Reading edition
Establishes logarithmic derivative identities, transcendence degree estimates, and
coefficient extraction for graded spans involving powers of a transcendental element.
-/

import P.AdditionalResults.L.LaurentMonomialsAndFilteredJacobians
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
set_option autoImplicit false

namespace UniformPoints2.DifferentialValuationBounds.C
open IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J
variable {k K M σ : Type} [Field k] [Field K] [Field M] [Algebra k M] (δ : Derivation k M M) {f g y : M}
theorem translateWitt {F : Type} [Field F] [CharZero F] [Algebra F M] (h : ∀ c, δ (algebraMap F M c) = 0) (n : δ f ≠ 0) : Transcendental F f := fun a => by
  have e : ∀ p : Polynomial F, δ (Polynomial.aeval f p) = Polynomial.aeval f p.derivative * δ f := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial, δ.leibniz, δ.leibniz_pow, h, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  exact mul_ne_zero ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F f)) n (by rw [← e, minpoly.aeval, map_zero])
theorem log_deriv_mul4 (a : f ≠ 0) (b : g ≠ 0) : δ (f * g) / (f * g) = δ f / f + δ g / g := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a b, add_comm, mul_comm g]
theorem hBox4 (a : f ≠ 0) (n : ℤ) : δ (f ^ n) / f ^ n = n * (δ f / f) := by
  rw [δ.leibniz_zpow, zpow_sub_one₀ a, smul_eq_mul, zsmul_eq_mul, div_eq_iff (zpow_ne_zero n a)]
  ring
theorem log_deriv_prod (s : Finset σ) {f : σ → M} (a : ∀ i, f i ≠ 0) : δ (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, δ (f i) / f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, log_deriv_mul4 δ (a i) (Finset.prod_ne_zero_iff.2 fun i _ => a i), ih]
theorem exists_valuation_le_pow_of_inv_uniformizer {I : ValuationSubring M} [IsDiscreteValuationRing I] (un : IsValuationUniformizer I y⁻¹) (f : M) : ∃ c : ℕ, I.valuation f ≤ I.valuation y ^ c := by
  by_cases m : f ∈ I
  · exact ⟨0, ((I.valuation_le_one_iff _).2 m).trans_eq (pow_zero _).symm⟩
  have hFNe : f ≠ 0 := fun e => m (e ▸ zero_mem I)
  obtain ⟨ϖ, p⟩ := IsDiscreteValuationRing.exists_irreducible I
  obtain ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (⟨f⁻¹, (I.mem_or_inv_mem f).resolve_left m⟩ : I)) (fun e => inv_ne_zero hFNe (congrArg Subtype.val e)) p
  obtain ⟨u, e⟩ := a.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (p.maximalIdeal_eq ▸
    (I.valuation_lt_one_iff ⟨y⁻¹, (I.valuation_le_one_iff _).1 un.2.1.le⟩).2 un.2.1)) n)
  replace e : y⁻¹ ^ n = f⁻¹ * u := congrArg Subtype.val e
  rw [eq_inv_mul_iff_mul_eq₀ hFNe, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero n (inv_eq_zero.not.1 un.1))] at e
  exact ⟨n, by rw [e, map_mul, map_pow]; exact mul_le_of_le_one_left' (I.valuation_le_one u)⟩
theorem two_le_trdeg_of_tower {A B : Type} [Field A] [Field B] [Algebra A M] [Algebra B M] [Algebra B K] [Algebra K M] [IsScalarTower B K M] (ty : Transcendental K y)
    (n : ¬ Algebra.IsAlgebraic B K) (f : A →+* B) (h : ∀ x, algebraMap A M x = algebraMap B M (f x)) : 2 ≤ Algebra.trdeg A M := by
  let _ := f.toAlgebra
  have : IsScalarTower A B M := .of_algebraMap_eq h
  have := Algebra.transcendental_iff_not_isAlgebraic.2 n
  have : Algebra.Transcendental K M := ⟨y, ty⟩
  rw [← trdeg_add_eq A B, ← trdeg_add_eq B K, ← one_add_one_eq_two]
  exact le_add_left (add_le_add (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)) (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)))
variable [CharZero k] [Fintype σ] [DecidableEq σ]
theorem exists_valuation_with_jacobian_bound (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasis5 : adaptedBasisProperties) {z ξ : σ → M} {E : σ → Derivation k M M} (hHomog37 : TranscendenceBasisWithDualDerivations z E) (n : map_log_jacobian_det E ξ ≠ 0) (x0 : ∀ i, ξ i ≠ 0) {a : σ → ℤ} (ha : ∀ i, δ (ξ i) / ξ i = a i)
    {j : σ} (hEntryNe4 : a j ≠ 0) (s : ℤ) : ∃ O π, IsDiscreteValuationRingOver k O ∧ IsValuationUniformizer O π ∧ (∀ f ≠ 0, ∀ r : ℤ, δ f / f = r → (r ≠ 0 → O.valuation f ≠ 1) ∧ (r = s → 1 ≤ O.valuation f)) ∧
      ∀ u, (∀ i, u i ∈ O) → O.valuation (map_log_jacobian_det E u) ≤ O.valuation π * O.valuation (map_log_jacobian_det E ξ / ∏ i, ξ i) := by
  have := charZero_of_algebra k M
  obtain ⟨N, b, hNDet, hbNe21, bs, hN⟩ : ∃ (N : Matrix σ σ ℤ) (b : ℤ), N.det ≠ 0 ∧ b ≠ 0 ∧ s * b ≤ 0 ∧ ∀ i, ∑ l, N l i * a l = if j = i then b else 0 := by
    obtain ⟨ε, e0, e⟩ : ∃ ε ≠ (0 : ℤ), s * (ε * a j) ≤ 0 := (le_total (s * a j) 0).elim (fun h => ⟨1, one_ne_zero, by linarith⟩) fun h => ⟨-1, by decide, by linarith⟩
    have d : (Matrix.updateRow 1 j a).det = a j := by rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]; rfl
    refine ⟨ε • (Matrix.updateRow 1 j a).adjugate, ε * a j, ?_, mul_ne_zero e0 hEntryNe4, e, fun i => ?_⟩
    · rw [Matrix.det_smul, Matrix.det_adjugate, d]
      exact mul_ne_zero (pow_ne_zero _ e0) (pow_ne_zero _ hEntryNe4)
    · have := congrFun₂ (Matrix.mul_adjugate (Matrix.updateRow 1 j a)) j i
      rw [Matrix.mul_apply, Matrix.updateRow_self, d] at this
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_comm (Matrix.adjugate _ _ _), this, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  obtain ⟨η, h0, hη⟩ : ∃ η : σ → M, (∀ i, η i ≠ 0) ∧ ∀ (d : Derivation k M M) i, d (η i) / η i = ∑ l, N l i * (d (ξ l) / ξ l) :=
    ⟨fun i => ∏ l, ξ l ^ N l i, fun i => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (x0 l), fun d i =>
      (log_deriv_prod d _ fun l => zpow_ne_zero _ (x0 l)).trans (Finset.sum_congr rfl fun l _ => hBox4 d (x0 l) _)⟩
  have he : ∀ i, δ (η i) / η i = (if j = i then b else 0 : ℤ) := fun i => by simp only [hη, ha, ← hN, Int.cast_sum, Int.cast_mul]
  have hj : δ (η j) / η j = b := by rw [he, ite_eq_left rfl]
  have hi : ∀ i ≠ j, δ (η i) = 0 := fun i q => (div_eq_zero_iff.1 (by rw [he, ite_eq_right q.symm, Int.cast_zero])).resolve_right (h0 i)
  have e : map_log_jacobian_det E η = (∏ i, η i) * (map_log_jacobian_det E ξ / (∏ i, ξ i) * N.det) := by
    rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, map_log_jacobian_det, map_log_jacobian_det, ← Matrix.det_mul_row, Int.cast_det, ← Matrix.det_mul, ← Matrix.det_mul_row]
    exact congrArg _ (Matrix.ext fun s i => ((div_eq_iff (h0 i)).1 (hη (E s) i)).trans ((mul_comm _ _).trans (congrArg _ (Finset.sum_congr rfl fun l _ =>
      (mul_comm _ _).trans (congrArg (· * _) (div_eq_inv_mul _ _))))))
  have tb := UniformBounds2.AdaptedBasisBounds.Descent6.transcendence_basis_of_jacobian_ne_zero hHomog37.tb (D := E) (h := η) (e ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
    (mul_ne_zero (div_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => x0 i)) (Int.cast_ne_zero.2 hNDet)))
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k M, ∀ f, f ∈ F ↔ δ f = 0 :=
    ⟨{ carrier := {f | δ f = 0}
       mul_mem' := fun {f g} (p : _ = _) (q : _ = _) => (δ.leibniz f g).trans (by rw [p, q, smul_zero, smul_zero, add_zero])
       add_mem' := fun {f g} (p : _ = _) (q : _ = _) => (map_add δ f g).trans (by rw [p, q, add_zero])
       algebraMap_mem' := δ.map_algebraMap
       inv_mem' := fun f (p : _ = _) => (δ.leibniz_inv f).trans (by rw [p, smul_zero]) }, fun _ => .rfl⟩
  obtain ⟨O, -, t1, un⟩ := exists_valuation_of_prime (f := (Polynomial.aeval (R := F) (η j)).toRingHom) (transcendental_iff_injective.1 (translateWitt δ (fun c => (hF _).1 c.2) fun z =>
    hbNe21 (Int.cast_eq_zero.1 (hj.symm.trans (by rw [z, zero_div]))))) Polynomial.prime_X
  replace t1 : O.valuation (η j) < 1 := by simpa using t1
  replace un : ∀ f ≠ 0, δ f = 0 → O.valuation f = 1 := fun f p q => by
    simpa using un (.C ⟨f, (hF f).2 q⟩) fun d => p (congrArg Subtype.val (Polynomial.coeff_C_zero.symm.trans (Polynomial.X_dvd_iff.1 d)))
  obtain ⟨hOMem10, -, ⟨π, hPi⟩, -, lt, -⟩ := hAdaptedBasis5 k M hHomog37.fg σ O η j ⟨tb, t1, fun P p q => un _ (mt (algebraicIndependent_iff.1 tb.1 P) p) ((hF _).1 (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d m => mul_mem (F.algebraMap_mem _) (prod_mem fun i w => pow_mem ((hF _).2 (hi i fun z => q ((MvPolynomial.mem_vars_iff_mem_support j).2 ⟨d, m, z ▸ w⟩))) _)))⟩
  obtain ⟨⟨Δ, hDeltaNe21, -⟩, ch⟩ := hDualDerivations k M hHomog37.fg σ η tb
  have hValPos : ∀ f ≠ 0, 0 < O.valuation f := fun f => (Valuation.pos_iff _).2
  refine ⟨O, π, hOMem10, hPi, fun f p r h => ?_, fun u m => ?_⟩
  · have w := mul_ne_zero (zpow_ne_zero b p) (zpow_ne_zero (-r) (h0 j))
    have := un _ w ((div_eq_zero_iff.1 (by rw [log_deriv_mul4 δ (left_ne_zero_of_mul w) (right_ne_zero_of_mul w), hBox4 δ p, hBox4 δ (h0 j), h, hj, Int.cast_neg]; ring)).resolve_right w)
    rw [map_mul, map_zpow₀, map_zpow₀, zpow_neg, mul_inv_eq_one₀ (zpow_pos (hValPos _ (h0 j)) r).ne'] at this
    refine ⟨fun q z => q ((zpow_eq_one_iff_right₀ zero_le t1.ne).1 (by rw [← this, z, one_zpow])), fun q => not_lt.1 fun z => ?_⟩
    refine (zpow_lt_one₀ (hValPos f p) z (mul_self_pos.2 hbNe21)).not_ge ?_
    rw [zpow_mul, this, ← zpow_mul, q]
    exact one_le_zpow_of_nonpos₀ (hValPos _ (h0 j)) t1.le bs
  · have := hPi.2.2 _ ((lt Δ hDeltaNe21 u).2 m)
    rw [(ch z E hHomog37).2 Δ hDeltaNe21 u, e, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_single j (fun i _ q => un _ (h0 i) (hi i q)) fun q => (q (Finset.mem_univ j)).elim,
      un _ (Int.cast_ne_zero.2 hNDet) (δ.map_intCast _), mul_one, mul_right_comm, ← map_mul, mul_comm (η j)]
    exact mul_le_mul' this le_rfl
variable [Algebra k K] [Algebra K M] [IsScalarTower k K M] {R : ℕ → Submodule k K} {c : ℕ}
omit [CharZero k] in
theorem mem_graded_piece_of_monomial_mem_span (ty : Transcendental K y) {n : ℕ} {g : K} (h : algebraMap K M g * y ^ n ∈ Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}) : g ∈ R n := by
  obtain ⟨p, e, m⟩ : ∃ p : Polynomial K, Polynomial.aeval y p = algebraMap K M g * y ^ n ∧ p.coeff n ∈ R n := by
    refine Submodule.span_induction (p := fun f _ => ∃ p : Polynomial K, Polynomial.aeval y p = f ∧ p.coeff n ∈ R n) ?_ ⟨0, map_zero _, zero_mem _⟩ ?_ ?_ h
    · rintro _ ⟨a, -, g, m, rfl⟩
      refine ⟨.monomial a g, Polynomial.aeval_monomial _, ?_⟩
      rw [Polynomial.coeff_monomial]
      split_ifs with q
      exacts [q ▸ m, zero_mem _]
    · rintro _ _ - - ⟨p, rfl, a⟩ ⟨q, rfl, b⟩
      exact ⟨p + q, map_add _ _ _, Polynomial.coeff_add p q n ▸ add_mem a b⟩
    · rintro t _ - ⟨p, rfl, a⟩
      exact ⟨algebraMap k K t • p, by rw [map_smul, algebraMap_smul], by rw [Polynomial.coeff_smul, algebraMap_smul]; exact Submodule.smul_mem _ t a⟩
  rwa [transcendental_iff_injective.1 ty (e.trans (Polynomial.aeval_monomial _).symm), Polynomial.coeff_monomial, ite_eq_left rfl] at m
omit [CharZero k] in
theorem eq_zero_of_zsmul_eq_zero (ty : Transcendental K y) {S : Set K} (n : ¬ Algebra.IsAlgebraic (adjoin k S) K) {T : Set M} (h : T ⊆ algebraMap K M '' S) : 2 ≤ Algebra.trdeg (adjoin k T) M := by
  have le : adjoin k T ≤ (adjoin k S).map (IsScalarTower.toAlgHom k K M) := adjoin_le_iff.2 (h.trans (image_mono (subset_adjoin k S)))
  let e := (adjoin k S).equivMap (IsScalarTower.toAlgHom k K M)
  exact two_le_trdeg_of_tower ty n (e.symm.toAlgHom.comp (IntermediateField.inclusion le)).toRingHom fun x => (congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion le x))).symm
variable {z : σ → K} {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (hHomog37 : TranscendenceBasisWithDualDerivations z D) (hHomogExt4 : TranscendenceBasisWithDualDerivations (Option.elim · y (algebraMap K M ∘ z)) E)
include hHomog37 hHomogExt4
theorem hRewrite7 (s : Option σ) (g : K) : E s (algebraMap K M g) = algebraMap K M (s.elim 0 fun b => D b g) := by
  have := hHomog37.sector_and_auxiliary_inputs
  refine (chain_of_normal hHomog37.dual (IsScalarTower.toAlgHom k K M) (E s) g).trans ((Finset.sum_congr rfl fun b _ => congrArg (· * _) (hHomogExt4.dual s (some b))).trans ?_)
  cases s <;> simp
theorem field_setup_consequence : Transcendental K y :=
  have := charZero_of_algebra k K
  translateWitt (E none) (fun g => (hRewrite7 hHomog37 hHomogExt4 none g).trans (map_zero _)) (((hHomogExt4.dual none none).trans (ite_eq_left rfl)).trans_ne one_ne_zero)
theorem commutator3 {f : Option σ → M} {a : Option σ → ℕ} (h : ∀ i, ∃ g, f i = algebraMap K M g * y ^ a i) : ∃ G, y ^ 2 * map_log_jacobian_det E f = algebraMap K M G * y ^ (1 + ∑ i, a i) := by
  have : ∀ (s : Option σ) i, ∃ x : K, s.elim y (fun _ => 1) * E s (f i) = y ^ a i * algebraMap K M x := fun s i => by
    obtain ⟨g, e⟩ := h i
    rw [e, Derivation.leibniz, Derivation.leibniz_pow, hRewrite7 hHomog37 hHomogExt4, show E s y = _ from hHomogExt4.dual s none]
    cases s with
    | none => exact ⟨a i * g, by cases a i <;> simp; ring⟩
    | some b => exact ⟨D b g, by simp⟩
  choose x hx using this
  have := (Matrix.det_mul_column _ (.of fun s i => E s (f i))).symm.trans ((congrArg _ (Matrix.ext hx)).trans
    (Matrix.det_mul_row (fun i => y ^ a i) ((algebraMap K M).mapMatrix (.of x))))
  rw [← RingHom.map_det, Finset.prod_pow_eq_pow_sum, Fintype.prod_option] at this
  simp only [Option.elim, Finset.prod_const_one, mul_one] at this
  exact ⟨_, by rw [sq, mul_assoc, map_log_jacobian_det, this, pow_add, pow_one, mul_comm (algebraMap K M _), mul_assoc]⟩
theorem graded_section_bound_of_valuation_bounds (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasis5 : adaptedBasisProperties) {𝒱 : Set (ValuationSubring M)} (hV : ∀ O ∈ 𝒱, ∀ g, HasLogJacobianValuationBound E O 1 g 1 → O.valuation g ≤ O.valuation (y ^ 2)⁻¹)
    (hU : ∀ a g, g ∈ R a ↔ ∀ O ∈ 𝒱, algebraMap K M g * y ^ a ∈ O)
    (hc : ∀ w > 0, ∀ g ∈ R w, ∀ O, IsDiscreteValuationRingOver k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, IsValuationUniformizer O π → HasLogJacobianValuationBound E O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w * π ^ (w - w ⌈/⌉ w)) 1)
    (exists_integer_log_deriv_relation : ∀ (ξ : Option σ → M) Δ, TranscendenceBasisWithDualDerivations (k := k) ξ Δ → ∀ J ≠ (0 : M), ∀ i₀, 2 ≤ Algebra.trdeg (adjoin k (range fun i => ξ i * Δ i J / J)) M →
      ∃ a ≠ (0 : Option σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : M) * (ξ i * Δ i J / J) = c)
    (al : Algebra.IsAlgebraic (adjoin k (Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a} : Set M)) M) :
    ∃ m ≤ 2 * (1 + (Fintype.card σ + 1) * c), 0 < m ∧ R m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ R m, ∃ g' ∈ R m, a = g / g'}) K := by
  have hYNe : y ≠ 0 := hHomogExt4.tb.1.ne_zero none
  rw [isAlgebraic_adjoin_iff_top, Algebra.adjoin_span] at al
  obtain ⟨ξ, tb, hξ⟩ : ∃ ξ : Option σ → M, IsTranscendenceBasis k ξ ∧ ∀ i, ∃ a ≤ c, ∃ g ∈ R a, ξ i = algebraMap K M g * y ^ a := by
    obtain ⟨t, s, h⟩ := exists_isTranscendenceBasis_subset (R := k) {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}
    obtain ⟨e⟩ := Cardinal.eq.1 (hHomogExt4.tb.cardinalMk_eq h)
    exact ⟨_, h.comp_equiv e, fun i => s (e i).2⟩
  choose a ac g hGenMem14 e using hξ
  obtain ⟨⟨Δ, hDeltaNe21, -⟩, ch⟩ := hDualDerivations k M hHomogExt4.fg _ ξ tb
  obtain ⟨n0, ch⟩ := ch _ E hHomogExt4
  have x0 := tb.1.ne_zero
  have hIntMem : ∀ f : Option σ → M, ∀ O ∈ 𝒱, (∀ i, f i ∈ O) → y ^ 2 * map_log_jacobian_det E f ∈ O := fun f O m h => (O.valuation_le_one_iff _).1 (by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (hV O m _ ⟨f, h, by simp⟩)).trans_eq (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hYNe), map_one]))
  have hXiMem : ∀ O ∈ 𝒱, ∀ i, ξ i ∈ O := fun O m i => e i ▸ (hU _ _).1 (hGenMem14 i) O m
  have hJacobianFormula := fun O m => hIntMem ξ O m (hXiMem O m)
  have hNe2 := mul_ne_zero (pow_ne_zero 2 hYNe) n0
  obtain ⟨G, hG⟩ := commutator3 hHomog37 hHomogExt4 fun i => ⟨g i, e i⟩
  generalize hIndexJ : y ^ 2 * map_log_jacobian_det E ξ = J at hJacobianFormula hNe2 hG
  generalize hA : 1 + ∑ i, a i = A at hG
  have hGSq : algebraMap K M (G * G) * y ^ (2 * A) = J * J := by rw [hG, map_mul]; ring
  have hGMem : G * G ∈ R (2 * A) := (hU _ _).2 fun O m => hGSq ▸ mul_mem (hJacobianFormula O m) (hJacobianFormula O m)
  have hNe := left_ne_zero_of_mul (hGSq.trans_ne (mul_ne_zero hNe2 hNe2))
  have γ : ∀ i, ξ i * Δ i J / J ∈ algebraMap K M '' {a | ∃ g ∈ R (2 * A), ∃ g' ∈ R (2 * A), a = g / g'} := fun i => by
    have u : y ^ 2 * map_log_jacobian_det E (Function.update ξ i J) = J * Δ i J := by
      rw [ch Δ hDeltaNe21, ← mul_assoc, hIndexJ]
      refine congrArg _ ((congrArg _ (Matrix.ext fun s l => ?_)).trans ((Matrix.cramer_apply 1 (fun s => Δ s J) i).symm.trans (by rw [Matrix.cramer_one]; rfl)))
      rcases eq_or_ne l i with rfl | q
      · simp
      · simp [q, hDeltaNe21.dual, Matrix.one_apply]
    obtain ⟨H, hH⟩ := commutator3 hHomog37 hHomogExt4 (f := Function.update ξ i J) (a := Function.update a i A) fun l => by
      rcases eq_or_ne l i with rfl | q
      · exact ⟨G, by simp [← hG]⟩
      · exact ⟨g l, by simp [q, ← e]⟩
    have s : a i + (1 + ∑ l, Function.update a i A l) = 2 * A := by
      have := Finset.add_sum_erase _ a (Finset.mem_univ i)
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      omega
    have w : ξ i * (J * Δ i J) = algebraMap K M (g i * H) * y ^ (2 * A) := by rw [← u, hH, e i, map_mul, ← s, pow_add]; ring
    refine ⟨_, ⟨g i * H, (hU _ _).2 fun O m => w ▸ mul_mem (hXiMem O m i) (u ▸ hIntMem _ O m ((Function.forall_update_iff ξ fun _ x => x ∈ O).2 ⟨hJacobianFormula O m, fun l _ => hXiMem O m l⟩)), _, hGMem, rfl⟩, ?_⟩
    rw [map_div₀, div_eq_div_iff hNe hNe2]
    refine mul_right_cancel₀ (pow_ne_zero (2 * A) hYNe) ?_
    linear_combination -(ξ i * Δ i J) * hGSq - J * w
  refine ⟨2 * A, Nat.mul_le_mul_left 2 (hA ▸ Nat.add_le_add_left (by simpa using Finset.sum_le_card_nsmul Finset.univ a c fun i _ => ac i) 1), by omega,
    (Submodule.ne_bot_iff _).2 ⟨_, hGMem, (map_ne_zero _).1 hNe⟩, by_contra fun hContra => ?_⟩
  obtain ⟨i, hAi⟩ : ∃ i, a i ≠ 0 := not_forall.1 fun q => n0 (Matrix.det_eq_zero_of_row_eq_zero none fun i => by
    rw [Matrix.of_apply, e i, q i, pow_zero, mul_one, hRewrite7 hHomog37 hHomogExt4]
    exact map_zero _)
  obtain ⟨b, hbNe21, s, bi, hs⟩ := exists_integer_log_deriv_relation ξ Δ hDeltaNe21 J hNe2 i (eq_zero_of_zsmul_eq_zero (field_setup_consequence hHomog37 hHomogExt4) hContra (range_subset_iff.2 γ))
  obtain ⟨j, hJ⟩ := Function.ne_iff.1 hbNe21
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation k M M, ∀ f, θ f = ∑ i, b i * ξ i * Δ i f :=
    ⟨∑ i, ((b i : M) * ξ i) • Δ i, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := M) (M := M)) _ _) f).trans (Finset.sum_apply _ _ _)⟩
  have t1 : ∀ i, θ (ξ i) / ξ i = b i := fun i => by simp [hθ, hDeltaNe21.dual, x0 i]
  have t2 : θ J / J = s := by simp only [hθ, Finset.sum_div, ← hs, mul_assoc, mul_div_assoc]
  have p0 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  have q0 := mul_ne_zero p0 (zpow_ne_zero (-1) hNe2)
  obtain ⟨O, π, hOMem10, un, hLe, hl⟩ := exists_valuation_with_jacobian_bound θ hDualDerivations hAdaptedBasis5 hHomogExt4 n0 x0 t1 hJ (b i + a i * (∑ i, b i - s))
  have one := (hLe _ (mul_ne_zero (x0 i) (zpow_ne_zero (a i) q0)) _ (by
    rw [log_deriv_mul4 θ (x0 i) (zpow_ne_zero _ q0), hBox4 θ q0, log_deriv_mul4 θ p0 (zpow_ne_zero _ hNe2), log_deriv_prod θ _ x0, hBox4 θ hNe2, t2]
    simp only [t1]
    push_cast
    ring)).2 rfl
  have hNeZero := mul_ne_zero (zpow_ne_zero (a i) (x0 j)) (zpow_ne_zero (-a j) (x0 i))
  have hKey := (hLe _ hNeZero (a i * b j) (by
    rw [log_deriv_mul4 θ (left_ne_zero_of_mul hNeZero) (right_ne_zero_of_mul hNeZero), hBox4 θ (x0 j), hBox4 θ (x0 i), t1, t1, bi]
    simp)).1 (mul_ne_zero (Int.natCast_ne_zero.2 hAi) hJ)
  rw [show ξ j ^ (a i : ℤ) * ξ i ^ (-a j : ℤ) = algebraMap K M (g j ^ a i / g i ^ a j) by
    rw [zpow_neg, zpow_natCast, zpow_natCast, e i, e j, mul_pow, mul_pow, ← pow_mul, ← pow_mul', ← div_eq_mul_inv, mul_div_mul_right _ _ (pow_ne_zero _ hYNe), map_div₀,
      map_pow, map_pow]] at hKey hNeZero
  obtain ⟨u, hU2, h⟩ := hc _ (Nat.pos_of_ne_zero hAi) (g i) (hGenMem14 i) O hOMem10 (not_forall.1 fun q => hKey (((O.valuation_le_one_iff _).2 (q _)).antisymm (by
    rw [← inv_le_one₀ ((Valuation.pos_iff _).2 hNeZero), ← map_inv₀, ← map_inv₀]
    exact (O.valuation_le_one_iff _).2 (q _)))) π un
  replace h := h.trans ((one_mul _).trans_le (pow_le_pow_left' (hl u hU2) _))
  rw [← e, show a i ⌈/⌉ a i = 1 by simpa using smul_ceilDiv (Nat.pos_of_ne_zero hAi) (1 : ℕ), show (y ^ 2)⁻¹ = (∏ i, ξ i) * J ^ (-1 : ℤ) * (map_log_jacobian_det E ξ / ∏ i, ξ i) by
    rw [← hIndexJ, zpow_neg_one]; field_simp, mul_pow, ← mul_assoc, map_mul, map_mul, ← zpow_natCast (_ * _), map_pow, map_pow, mul_pow, ← pow_sub_one_mul hAi (O.valuation π),
    mul_comm, mul_assoc, mul_le_mul_iff_right₀ (pow_pos ((Valuation.pos_iff _).2 un.1) _), mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 (div_ne_zero n0 p0)) _)] at h
  exact (h.trans_lt un.2.1).not_ge one
end UniformPoints2.DifferentialValuationBounds.C
