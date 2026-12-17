/- Reading edition
Develops homogeneous polynomial loci, algebraic coefficient fields and ultrafilter
specialization, then establishes conditional bounds on coordinate transcendence and
structural properties of Lie domains.
-/

import P.MixedShimura.H.HypothesisBundlesAndAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem EventuallyOnPositiveMultiples.conj2 {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (h' : EventuallyOnPositiveMultiples Q) : EventuallyOnPositiveMultiples fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem EventuallyOnPositiveMultiples.mono {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (h' : ∀ M, 0 < M → P M → Q M) : EventuallyOnPositiveMultiples Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem exists_choice_of_eventually_exists {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem toFiltration_smul2 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem eq_zero_iff_of_proportional {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.formsOver θ K) {a b : A}
    (h : NonzeroScalarProportional (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, toFiltration_smul2 hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem locus_eq_of_proportional {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : NonzeroScalarProportional (θ a) (θ b)) :
    F.pointClosureOver X θ K b = F.pointClosureOver X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [eq_zero_iff_of_proportional hf h]
theorem mem_own_locus {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.pointClosureOver X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem locus_closed {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.Closed2 X (F.formsOver θ K) (F.pointClosureOver X θ K a) :=
  ⟨{f ∈ F.formsOver θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem point_closure_subset_of_mem_closed {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.Closed2 X (F.formsOver θ K) V) (h : a ∈ V) : F.pointClosureOver X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem homogeneous_forms_mono {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.formsOver θ K ⊆ F.formsOver θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem closed_of_coeff_set_subset {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.Closed2 X (F.formsOver θ K) V) : F.Closed2 X (F.formsOver θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (homogeneous_forms_mono θ h), b⟩

theorem mem_algebraic_numbers_iff {x : ℂ} : x ∈ F.AlgNumbers ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.AlgNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem algebraic_numbers_countable : (F.AlgNumbers : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraic_numbers_iff.1 h
instance : Countable F.AlgNumbers := algebraic_numbers_countable.to_subtype
theorem mem_alg_closed_of_is_algebraic {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem is_algebraic_of_mem_algebraic_numbers (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.AlgNumbers) : IsAlgebraic E x := (mem_algebraic_numbers_iff.1 h).tower_top E
theorem algebraic_numbers_le_alg_closed (K : Subfield ℂ) [IsAlgClosed K] : F.AlgNumbers ≤ K := fun _ h => mem_alg_closed_of_is_algebraic (is_algebraic_of_mem_algebraic_numbers K h)
theorem automorphism_mem_algebraic_numbers (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.AlgNumbers) : σ x ∈ F.AlgNumbers :=
  mem_algebraic_numbers_iff.2 ((mem_algebraic_numbers_iff.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem exists_number_field_of_finite_subset {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.AlgNumbers) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.AlgNumbers := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (mem_algebraic_numbers_iff.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem exp_inv_two_sq_mem_algebraic_numbers {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.AlgNumbers := by
  refine mem_algebraic_numbers_iff.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem over_iff_exists_map {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem over_bind {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 h
  choose f' hf' using fun i => over_iff_exists_map.1 (hf i)
  exact over_iff_exists_map.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem over_X {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := over_iff_exists_map.2 ⟨X i, map_X _ _⟩
theorem over_C {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  over_iff_exists_map.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := over_iff_exists_map.1 h
  obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 h'
  exact over_iff_exists_map.2 ⟨P * Q, map_mul _ _ _⟩
theorem eval_bind {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem IsAlgebraicUltralimit.polynomial_eval {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : IsAlgebraicUltralimit K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    IsAlgebraicUltralimit K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [eval_bind] using h _ (over_bind hP f hf)
theorem IsAlgebraicUltralimit.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : IsAlgebraicUltralimit K 𝒰 x ξ)
    (e : σ → τ) : IsAlgebraicUltralimit K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.polynomial_eval (fun i => X (e i)) fun i => over_X K _
theorem exists_homogenization_over {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (over_iff_exists_map.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := toFiltration_smul2 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem ratio_rank_le_of_mem_locus (hR : hLambdaR) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.pointClosureOver X θ K b) : growthRate K (θ a) ≤ growthRate K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, over_X K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := exists_homogenization_over (over_iff_exists_map.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem ratio_rank_zero_iff_ratios_mem (hR : hLambdaR) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    growthRate K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ growthRate K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (mem_alg_closed_of_is_algebraic ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem ratio_rank_le_of_dependence (hR : hLambdaR) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : IsRatioAlgebraic K x y) : growthRate K y ≤ growthRate K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem complex_lie_span_mono {G : ℕ} {𝔩 liePrime : Lie G} (h : 𝔩 ≤ liePrime) : degreeBlock 𝔩 ≤ degreeBlock liePrime := Submodule.span_mono (Set.image_mono h)
theorem locus_dim_mono {G : ℕ} {𝔩 liePrime : Lie G} (h : 𝔩 ≤ liePrime) (T : CoordinateFamily G) : hFinMod 𝔩 T ≤ hFinMod liePrime T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem locus_mono {𝔩 liePrime : Lie (g + r)} (h : 𝔩 ≤ liePrime) (T : CoordinateFamily (g + r)) : lieLocus 𝔩 T ⊆ lieLocus liePrime T := fun _ a => ⟨a.1, complex_lie_span_mono h a.2⟩
theorem mem_own_lie_domain (𝔩 : Lie (g + r)) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : T ∈ lieLocus 𝔩 T := ⟨h, by simp⟩
theorem IsAdmissibleExtension.mem_lie_domain_iff_admissible {𝔥 : Lie (g + r)} {T₀ T : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔥 T₀) : T ∈ lieLocus 𝔥 T₀ ↔ IsAdmissibleExtension 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (degreeBlock 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (degreeBlock 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem IsAdmissibleExtension.lie_domain_eq_of_admissible {𝔥 : Lie (g + r)} {T₀ T : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔥 T₀) (h' : IsAdmissibleExtension 𝔥 T) : lieLocus 𝔥 T = lieLocus 𝔥 T₀ := by
  ext x; rw [h.mem_lie_domain_iff_admissible, h'.mem_lie_domain_iff_admissible]
theorem IsAdmissibleExtension.up {𝔥 hPrime7 : Lie (g + r)} {T : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔥 T) (hl : 𝔥 ≤ hPrime7) (hp : ∀ A ∈ hPrime7, IsParabolicInfinitesimal A) : IsAdmissibleExtension hPrime7 T :=
  ⟨h.1, hp, complex_lie_span_mono hl h.2.2⟩
theorem arithmeticAction_one_apply {G : ℕ} (T : CoordinateFamily G) : act2 (1 : SubFamily G).1 T = T := by
  have : ((1 : SubFamily G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [act2, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem mem_orbit_hull {G : ℕ} (Γ : Subgroup (SubFamily G)) {X : Set (CoordinateFamily G)} {T : CoordinateFamily G} (h : T ∈ X) : T ∈ orbitSet Γ X :=
  ⟨1, Γ.one_mem, T, h, (arithmeticAction_one_apply T).symm⟩
theorem orbit_hull_mono {G : ℕ} (Γ : Subgroup (SubFamily G)) {X Y : Set (CoordinateFamily G)} (h : X ⊆ Y) : orbitSet Γ X ⊆ orbitSet Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem budget_mono2 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : SizeAtMost2 𝔩 N) (hN : N ≤ N') : SizeAtMost2 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem rat_matrix_mul {G : ℕ} (γ δ : SubFamily G) : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem rat_matrix_inv {G : ℕ} (γ : SubFamily G) : intToRat γ⁻¹.1 = (intToRat γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← rat_matrix_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem lie_conjugacy_inv {G : ℕ} (γ : SubFamily G) {𝔩 liePrime : Lie G} (h : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) : HasBoundedDuplicationModel (intToRat γ⁻¹.1) liePrime 𝔩 := fun A => by
  have e : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := by
    rw [← rat_matrix_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← rat_matrix_inv, ← rat_matrix_inv, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem combine_lie_domain_and_growth_bounds (h5 : MumfordTateAlgebraStatement) (hDegBound19 : WeaklySpecialLatticeStatement) : OrbitDimensionAndIntersectionFormula := by
  intro g r 𝔮 𝔟 ambientLie 𝔲 uPrime a a' s hu ha hw ha'
  obtain ⟨⟨l1, hLieInclusion, hAmbientLeQ, hSpanLeInf⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, IsParabolicInfinitesimal A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, IsAdmissibleExtension 𝔮 T → TorsionMatrixCompatibility 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans hLieInclusion)
  have hOfAdmissible : ∀ 𝔥 T, IsAdmissibleExtension 𝔥 T → TorsionMatrixCompatibility 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have hAPrimeAdmissibleQ : IsAdmissibleExtension 𝔮 a' := ha'.up hAmbientLeQ ha.2.1
  obtain ⟨hGrowthAux, hGrowthBound, hGrowthSpec⟩ := (hDegBound19 g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (hDegBound19 g r ambientLie a'' (hOfAdmissible _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up hAmbientLeQ ha.2.1))
  have m' : hFinMod (ambientLie ⊓ 𝔟) a' = Module.finrank ℚ uPrime := by
    rw [← m'']
    refine ((hDegBound19 g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((hDegBound19 g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.mem_lie_domain_iff_admissible.2 ha', hw⟩
  have hUPrimeSymm : ∀ S ∈ uPrime, S.IsSymm := fun S hS => by
    have := (pb _ ((hSpanLeInf.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [IsInfinitesimallySymplectic, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' hAPrimeAdmissibleQ.1).2.2.2.2.2 uPrime hUPrimeSymm
  have hLieLeOfAdmissible : ∀ T 𝔥, IsAdmissibleExtension 𝔥 T → partner T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : specialHull 𝔲 a ≤ 𝔮 := sup_le (hLieLeOfAdmissible _ _ ha) (hu.trans l1)
  have hAPrimeLieLeAmbient : specialHull uPrime a' ≤ ambientLie := sup_le (hLieLeOfAdmissible _ _ ha') (hSpanLeInf.trans inf_le_left)
  have A1 : IsAdmissibleExtension (specialHull 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : IsAdmissibleExtension (specialHull uPrime a') a' := (f a' hAPrimeAdmissibleQ.1).1.up le_sup_left fun A h => ha'.2.1 A (hAPrimeLieLeAmbient h)
  have s1 := ((hDegBound19 g r 𝔟 a (nb a ha)).2.2.2.1 _ (hOfAdmissible _ _ A1)).2.2.2.2 (u1.trans hLieInclusion)
  have s2 := ((hDegBound19 g r 𝔟 a' hGrowthAux).2.2.2.1 _ (hOfAdmissible _ _ A2)).2.2.2.2 (hAPrimeLieLeAmbient.trans (hAmbientLeQ.trans hLieInclusion))
  have hAAdmissibleSup : IsAdmissibleExtension (𝔟 ⊔ specialHull 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have hAPrimeAdmissibleSup : IsAdmissibleExtension (𝔟 ⊔ specialHull uPrime a') a' := A2.up le_sup_right s2.1.2.1
  have hAPrimeAdmissibleLeftSup : IsAdmissibleExtension (𝔟 ⊔ specialHull 𝔲 a) a' := hAAdmissibleSup.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_left _ hw)
  have analyticIffConvergent : IsAdmissibleExtension (𝔟 ⊔ specialHull uPrime a') a := hAPrimeAdmissibleSup.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_left _ (hGrowthBound ▸ mem_own_lie_domain 𝔟 ha.1))
  have e : 𝔟 ⊔ specialHull uPrime a' = 𝔟 ⊔ specialHull 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (hLieLeOfAdmissible _ _ hAPrimeAdmissibleLeftSup) ((hSpanLeInf.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (hLieLeOfAdmissible _ _ analyticIffConvergent) (hu.trans le_sup_left)))
  have e1 := ((hDegBound19 g r _ a s1.1).2.1 a' (hAAdmissibleSup.mem_lie_domain_iff_admissible.2 hAPrimeAdmissibleLeftSup)).2.2
  have e2 : hFinMod (𝔟 ⊓ specialHull uPrime a') a' = Module.finrank ℚ uPrime :=
    le_antisymm (m' ▸ locus_dim_mono (le_inf (inf_le_right.trans hAPrimeLieLeAmbient) inf_le_left) _)
      (mu ▸ locus_dim_mono (le_inf (hSpanLeInf.trans inf_le_right) le_sup_right) _)
  have t := (hDegBound19 g r 𝔟 a' hGrowthAux).2.2.2.1 _ (hOfAdmissible _ _ ha')
  have hInclusionAux := t.2.2.2.2 (hAmbientLeQ.trans hLieInclusion)
  have hQLeSupAtAPrime : hFinMod 𝔮 a' ≤ hFinMod (𝔟 ⊔ ambientLie) a' := by
    refine le_trans (((hDegBound19 g r 𝔮 a' (hOfAdmissible _ _ hAPrimeAdmissibleQ)).2.2.2.1 _ hInclusionAux.1).2.2.2.1.1 fun T hT => ?_) (locus_dim_mono inf_le_right _)
    have hT' := hAPrimeAdmissibleQ.mem_lie_domain_iff_admissible.1 hT
    obtain ⟨T', hTPrimeSpec, hTPrimeRelation, -⟩ := ex T hT'
    refine (ha'.up le_sup_right hInclusionAux.1.2.1).mem_lie_domain_iff_admissible.2 ⟨hT.1, hInclusionAux.1.2.1, ?_⟩
    simpa using (degreeBlock (𝔟 ⊔ ambientLie)).sub_mem (complex_lie_span_mono le_sup_right hTPrimeRelation.2.2) (complex_lie_span_mono le_sup_left hTPrimeSpec.2)
  have hSupLeQAtAPrime := locus_dim_mono (sup_le l1 hAmbientLeQ) a'
  have hQGrowthSpec := ((hDegBound19 g r 𝔮 a (hOfAdmissible _ _ ha)).2.1 a' (ha.mem_lie_domain_iff_admissible.2 hAPrimeAdmissibleQ)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have hShiftAux := hInclusionAux.2
  rw [e] at s2'
  rw [inf_comm] at m' hSpanLeInf
  refine ⟨by omega, by omega, ?_⟩
  rw [← hGrowthBound, ← t.2.1]
  refine Set.Subset.antisymm (((hDegBound19 g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (locus_mono hSpanLeInf _)
  rw [m', ← mu]; exact locus_dim_mono (le_inf hSpanLeInf le_rfl) _
end MixedShimura2
