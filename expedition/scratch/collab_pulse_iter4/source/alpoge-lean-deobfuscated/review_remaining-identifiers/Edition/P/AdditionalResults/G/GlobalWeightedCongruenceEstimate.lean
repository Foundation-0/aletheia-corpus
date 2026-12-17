/- Reading edition
Combines finite valuation estimates, height bounds, conjugate products, modular lifts, and
local integrality to bound weighted congruence counts over number field places.
-/

module

public import P.AdditionalResults.M.ModularLiftConjugatesAndIntegrality

@[expose] public section

open ArithmeticResults StatementData UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace LargeGaloisImages.B
noncomputable section
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x z : L}

theorem order_mul19 (hx : x ≠ 0) (hz : z ≠ 0) : projectiveVanishingOrder w (x * z) = projectiveVanishingOrder w x + projectiveVanishingOrder w z := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hz), neg_add]

theorem order_pow21 (x : L) (n : ℕ) : projectiveVanishingOrder w (x ^ n) = n * projectiveVanishingOrder w x := by
  simp [projectiveVanishingOrder, WithZero.log_pow]

theorem order_inv12 (x : L) : projectiveVanishingOrder w x⁻¹ = -projectiveVanishingOrder w x := by simp [projectiveVanishingOrder]

theorem order_nonneg_iff2 : 0 ≤ projectiveVanishingOrder w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, projectiveVanishingOrder]
  · rw [← WithZero.log_le_log ((Valuation.ne_zero_iff _).2 h) one_ne_zero, projectiveVanishingOrder]; simp

theorem factorial_order_le (e1 : 1 ≤ hEvalSingle w) (μ : ℕ) : projectiveVanishingOrder w (μ.factorial : L) ≤ μ * hEvalSingle w := by
  have := w.isPrime
  have hResCharNeZero : ringChar (𝓞 L ⧸ w.asIdeal) ≠ 0 := fun h => by simp [hEvalSingle, h, projectiveVanishingOrder] at e1
  have : Fact (ringChar (𝓞 L ⧸ w.asIdeal)).Prime :=
    ⟨(CharP.char_is_prime_or_zero (𝓞 L ⧸ w.asIdeal) _).resolve_right hResCharNeZero⟩
  obtain ⟨v, t, hResCharNotDvd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd μ.factorial_ne_zero _ this.out.ne_one
  have v1 : v ≤ μ := ((padicValNat_dvd_iff_le μ.factorial_ne_zero).1 ⟨t, e⟩).trans (padicValNat_factorial_le _ μ)
  have t1 : w.valuation L (t : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact hResCharNotDvd
  rw [e, Nat.cast_mul, Nat.cast_pow, order_mul19 (pow_ne_zero _ (by exact_mod_cast hResCharNeZero)) (by
    rintro h; simp [h] at t1), order_pow21, projectiveVanishingOrder.eq_def w (t : L), t1, WithZero.log_one, neg_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v1) (zero_le_one.trans e1)

theorem exists_local_denominator (w : HeightOneSpectrum (𝓞 L)) (j : L) : ∃ s : L, s ≠ 0 ∧ w.valuation L s ≤ 1 ∧
    w.valuation L (s * j) ≤ 1 ∧ (projectiveVanishingOrder w s : ℝ) ≤ max 0 (-(projectiveVanishingOrder w j : ℝ)) := by
  by_cases h : 0 ≤ projectiveVanishingOrder w j
  · exact ⟨1, one_ne_zero, by simp, by simpa using order_nonneg_iff2.1 h, by simp [projectiveVanishingOrder]⟩
  · have : j ≠ 0 := fun e => h (by simp [e, projectiveVanishingOrder])
    exact ⟨j⁻¹, inv_ne_zero this, order_nonneg_iff2.1 (by rw [order_inv12]; omega), by simp [this], by simp [order_inv12]⟩

def WeightedSumBound (b : HeightOneSpectrum (𝓞 L) → ℝ) (x : ℝ) : Prop := b.support.Finite ∧ finiteHeightSum b ≤ x

variable {a b : HeightOneSpectrum (𝓞 L) → ℝ} {s t : ℝ}

theorem support_mul_log_finite (h : a.support.Finite) :
    (Function.support fun w => a w * log (Ideal.absNorm w.asIdeal)).Finite :=
  h.subset (Function.support_mul_subset_left _ _)

theorem WeightedSumBound.add (h : WeightedSumBound a s) (h' : WeightedSumBound b t) : WeightedSumBound (fun w => a w + b w) (s + t) :=
  ⟨(h.1.union h'.1).subset (Function.support_add _ _), by
    simp only [finiteHeightSum, add_mul]
    rw [finsum_add_distrib (support_mul_log_finite h.1) (support_mul_log_finite h'.1), add_div]
    exact add_le_add h.2 h'.2⟩

theorem weighted_sum_const_mul (c : ℝ) : finiteHeightSum (fun w => c * a w) = c * finiteHeightSum a := by
  simp only [finiteHeightSum, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem WeightedSumBound.mul (h : WeightedSumBound a s) {c : ℝ} (c0 : 0 ≤ c) : WeightedSumBound (fun w => c * a w) (c * s) :=
  ⟨h.1.subset (Function.support_mul_subset_right _ _), (weighted_sum_const_mul c).trans_le (mul_le_mul_of_nonneg_left h.2 c0)⟩

theorem WeightedSumBound.le (h : WeightedSumBound b s) (h0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, a w ≤ b w) : finiteHeightSum a ≤ s :=
  (div_le_div_of_nonneg_right (finsum_le_finsum (support_mul_log_finite (h.1.subset fun w e z =>
    e (le_antisymm (z ▸ h1 w) (h0 w)))) (support_mul_log_finite h.1) fun w =>
      mul_le_mul_of_nonneg_right (h1 w) (log_abs_norm_pos2 w).le) (Nat.cast_nonneg _)).trans h.2

theorem weighted_sum_nonneg (h0 : ∀ w, 0 ≤ a w) : 0 ≤ finiteHeightSum a :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h0 w) (log_abs_norm_pos2 w).le) (Nat.cast_nonneg _)

theorem finite_support_of_order_zero (x : L) (h : ∀ w, projectiveVanishingOrder w x = 0 → a w = 0) : a.support.Finite :=
  (finite_projective_vanishing_support x).subset fun w e z => e (h w z)

theorem height_component_bounds (j : L) : 0 ≤ ht j ∧ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ ≤ finrank ℚ L * ht j ∧
    WeightedSumBound (fun w => max 0 (-(projectiveVanishingOrder w j : ℝ))) (ht j) := by
  have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have e := degree_mul_height_eq_place_sum j
  have a : 0 ≤ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have b := finsum_nonneg fun w : HeightOneSpectrum (𝓞 L) =>
    mul_nonneg (le_max_left 0 (-(projectiveVanishingOrder w j : ℝ))) (log_abs_norm_pos2 w).le
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) d, by linarith, finite_support_of_order_zero j fun w h => by simp [h],
    (div_le_iff₀' d).2 (by linarith)⟩

theorem exists_product_of_conjugates (E : Ext) (ι : L →+* ℂ) {ξ : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) :
    ∃ (d : ℕ) (x : L), 0 < d ∧ ∀ φ : L →+* ℂ, ∃ t : Multiset ℂ, t.card = d ∧ φ x = t.prod ∧
      ∀ z ∈ t, ∃ σ : ℂ ≃+* ℂ, (∀ y, σ (ι y) = φ y) ∧ σ ξ = z := by
  obtain ⟨q, hQMonic, ir, e⟩ : ∃ q : Polynomial L, q.Monic ∧ Irreducible q ∧ q.eval₂ ι ξ = 0 := by
    let := ι.toAlgebra
    have a : ξ ∈ (integralClosure (Subring.closure ((integralClosure L ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => h V.1 fun x => V.2 ((integralClosure L ℂ).algebraMap_mem x)
    rw [Subring.closure_eq] at a
    have b : IsIntegral L ξ := isIntegral_trans (A := integralClosure L ℂ) ξ a
    exact ⟨_, minpoly.monic b, minpoly.irreducible b, minpoly.aeval L ξ⟩
  have := Fact.mk ir
  have := (AdjoinRoot.powerBasis ir.ne_zero).finite
  have := NumberField.of_module_finite L (AdjoinRoot q)
  refine ⟨q.natDegree, (-1) ^ q.natDegree * q.coeff 0, ir.natDegree_pos, fun φ => ⟨(q.map φ).roots,
    by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map], ?_, fun z hz => ?_⟩⟩
  · rw [map_mul, ← Polynomial.coeff_map, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (hQMonic.map φ),
      Polynomial.natDegree_map, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  · obtain ⟨σ, hσ⟩ := (E _ (AdjoinRoot.lift ι ξ e)).1 (AdjoinRoot.lift φ z
      ((Polynomial.eval_map φ z).symm.trans (Polynomial.isRoot_of_mem_roots hz)))
    exact ⟨σ, fun y => by simpa using hσ (AdjoinRoot.of q y), by simpa using hσ (AdjoinRoot.root q)⟩

def ExtendsPlace (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ) : Prop :=
  ∀ x, ι x ∈ O ↔ w.valuation L x ≤ 1

theorem exists_order_bound_of_conjugates (E : Ext) (W : FinitePlaceFacts2) (ι : L →+* ℂ) {ξ : ℂ} (hXi2 : ξ ≠ 0)
    (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) (F : (L →+* ℂ) → ℝ)
    (hF : ∀ φ (σ : ℂ ≃+* ℂ), (∀ y, σ (ι y) = φ y) → log ‖σ ξ‖ ≤ F φ) :
    ∃ o, WeightedSumBound o ((∑ φ, F φ) / finrank ℚ L) ∧
      ∀ w c, c ≠ 0 → (∀ O, ExtendsPlace ι w O → ι c * ξ ∈ O) → 0 ≤ projectiveVanishingOrder w c + o w := by
  obtain ⟨d, x, d0, H⟩ := exists_product_of_conjugates E ι h
  have d1 : (0 : ℝ) < d := by positivity
  obtain ⟨t, t1, t2, hTSpec23⟩ := H ι
  have x0 : x ≠ 0 := fun e => Multiset.prod_ne_zero (fun z => by
    obtain ⟨σ, -, z⟩ := hTSpec23 0 z
    exact (map_ne_zero σ).2 hXi2 z) (by rw [← t2, e, map_zero])
  refine ⟨fun w => (d : ℝ)⁻¹ * projectiveVanishingOrder w x, ⟨finite_support_of_order_zero x fun w e => by simp [e], ?_⟩, fun w c c0 hc => ?_⟩
  · rw [weighted_sum_const_mul, finiteHeightSum, finsum_order_log_norm_eq_sum_log_abs x0, ← mul_div_assoc, Finset.mul_sum]
    gcongr with φ
    obtain ⟨t, t1, t2, hTSpec23⟩ := H φ
    rw [inv_mul_le_iff₀ d1, log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero φ).2 x0)), exp_nat_mul, t2, ← t1]
    have : ∀ z ∈ t, ‖z‖ ≤ exp (F φ) := fun z hz => by
      obtain ⟨σ, a, rfl⟩ := hTSpec23 z hz
      exact (le_exp_log _).trans (exp_le_exp.2 (hF φ σ a))
    clear t1 t2 hTSpec23
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      exact mul_le_mul (this z (by simp)) (ih fun z hz => this z (by simp [hz])) (norm_nonneg _) (exp_nonneg _)
  · obtain ⟨O, hO⟩ := (W L).2.2.2 ι w
    have : ι (c ^ d * x) ∈ O := by
      rw [map_mul, map_pow, t2, ← t1, show ι c ^ t.card * t.prod = (t.map (ι c * ·)).prod by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']]
      refine multiset_prod_mem _ fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨σ, a, rfl⟩ := hTSpec23 u hu
      rw [← a, ← map_mul]
      exact hc (O.comap σ.toRingHom) fun y => (iff_of_eq (congrArg (· ∈ O) (a y))).trans (hO y).1
    rw [(hO _).1, ← order_nonneg_iff2, order_mul19 (pow_ne_zero _ c0) x0, order_pow21] at this
    refine nonneg_of_mul_nonneg_right ?_ d1
    rw [mul_add, mul_inv_cancel_left₀ d1.ne']
    exact_mod_cast this

variable {ι : L →+* ℂ} {O : ValuationSubring ℂ}

theorem congruence_nonunit_and_div_mem (h : ExtendsPlace ι w O) {k : ℕ} {u v : ℂ} (c : CongruentAtPlace ι w k u v) (hKPos13 : 1 ≤ k)
    (hx : w.valuation L x = WithZero.exp (-1)) : u - v ∈ O.nonunits ∧ (u - v) / ι x ^ k ∈ O := by
  obtain ⟨a, e, l⟩ := c
  rw [← e, ← map_pow, ← map_div₀, h, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_div₀, map_pow, hx,
    ← WithZero.exp_nsmul, map_inv₀, not_le]
  refine ⟨or_iff_not_imp_left.2 fun a0 => (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
    fun z => a0 (by simp [z])))).2 (l.trans_lt ?_), div_le_one_of_le₀ (by simpa using l) zero_le⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem c4_mem_of_j_mem (P : SixthRootPoint) (h : modularJ P.τ ∈ O) : P.c₄ ∈ O := by
  rw [← lattice_j_eq_modular_j, latticeJ, ← P.u_pow_six, show P.u ^ 6 = (P.u ^ 2) ^ 3 by ring, ← div_pow, ← SixthRootPoint.c₄] at h
  refine (O.mem_or_inv_mem _).elim id fun i => ?_
  by_cases z : P.c₄ = 0
  · exact z ▸ zero_mem O
  · convert mul_mem h (pow_mem i 2) using 1
    field_simp

theorem weighted_congruence_bound_of_lift (E : Ext) (W : FinitePlaceFacts2) (hL : LiftStatement) (localization : Loc) : ComputableBound := by
  intro p hp i y U hPGe37 hOneLeY y2 c L _ _ ι τ P j j' hj hj' c1 c2 s k hs
  obtain ⟨N, A, r, b, β, n, m, R, C⟩ := hL p i y hPGe37 hOneLeY y2
  have p0 := hp.out.pos
  choose μ hMuSpec15 hMuBound15 hOrder25 using fun t => C.order U τ t c
  have d := core_mdifferentiable C.toCore c τ
  have J := j_product_ne_zero_of_nonCM c2
  obtain ⟨ρ, hRhoCondition, hRhoBound, e⟩ := leading_j_limit_and_modular_deriv p0 d (hMuSpec15 _) J
  obtain ⟨-, -, -, -, -, z⟩ := factorization_and_derivs_of_order p d (hMuSpec15 P.τ)
  replace hOrder25 := hOrder25 P.τ
  generalize μ P.τ = ν at hRhoBound e z hOrder25
  have hXi2 : (-p : ℂ) ^ ν * (ρ * jFactor P.τ ^ ν) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using p0.ne')) (mul_ne_zero hRhoCondition (pow_ne_zero _ J))
  have ha : A ≤ 10 ^ 8 * N * p := C.pole.trans (le_of_eq (by ring))
  have hFactorialCastNeZero : (ν.factorial : L) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have hValuationSubringBound : ∀ (O : ValuationSubring ℂ) (s s' : L), ι s ∈ O → ι (s * j) ∈ O → ι s' ∈ O → ι (s' * j') ∈ O →
      ι (s' ^ (10 ^ 8 * N + ν) * (s ^ (10 ^ 8 * N) * ν.factorial)) * ((-p) ^ ν * (ρ * jFactor P.τ ^ ν)) ∈ O := by
    intro O s s' a1 a2 a3 hSPrimeJPrimeMem
    rw [map_mul, hj] at a2
    rw [map_mul, hj'] at hSPrimeJPrimeMem
    have := ((scaled_core_integral_cusp_expansions C.toCore c ha a1 a2).iterate6 p0 ν).val p0 (a := 10 ^ 8 * N + ν) (by rw [add_mul]; omega) a3 hSPrimeJPrimeMem
    rw [iterated_modular_deriv_const_mul _ d] at this
    simpa only [e, map_mul, map_pow, map_natCast, mul_assoc] using this
  obtain ⟨o, h1, h2⟩ := exists_order_bound_of_conjugates E W ι hXi2 (fun O h => by
      have := mul_mem (h (ν.factorial : L)⁻¹) (hValuationSubringBound O 1 1 (h _) (h _) (h _) (h _))
      rwa [← mul_assoc, ← map_mul, one_pow, one_pow, one_mul, one_mul, inv_mul_cancel₀ hFactorialCastNeZero, map_one,
        one_mul] at this)
    (fun φ => 2 * 10 ^ 35 * (ν + N) * (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) fun φ σ h => by
      simpa only [← hj, ← hj', h] using log_norm_le_of_first_nonzero_derivative C c hPGe37 J e hXi2 z σ
  obtain ⟨t0, t1, t2⟩ := height_component_bounds j
  obtain ⟨hJPrimeComponentBound, hJPrimeLower, hJPrimeUpper⟩ := height_component_bounds j'
  have e1 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ hEvalSingle w := fun w => by
    exact_mod_cast zero_le_one.trans ((W L).1 w).1
  have I : ∀ l : ℕ, l.Prime → WeightedSumBound (fun w : HeightOneSpectrum (𝓞 L) =>
      if projectiveVanishingOrder w (l : L) = 0 then 0 else hEvalSingle w) (log l) := fun l h =>
    ⟨finite_support_of_order_zero l fun w h => by simp [h], ((W L).2.1 l h).le⟩
  have q : ∀ j : L, WeightedSumBound (fun w => if projectiveVanishingOrder w j < 0 ∧ projectiveVanishingOrder w (6 * p : L) = 0 then hEvalSingle w else 0) (badReductionHeight p j) ∧
      0 ≤ badReductionHeight p j := fun j => ⟨⟨finite_support_of_order_zero j fun w h => by simp [h], le_rfl⟩,
        weighted_sum_nonneg fun w => by split_ifs; exacts [e1 w, le_rfl]⟩
  have hNPos : (0 : ℝ) < N := by exact_mod_cast C.pos.1
  have key := (h1.add ((hJPrimeUpper.mul (c := 10 ^ 8 * N + ν) (by positivity)).add ((t2.mul (c := 10 ^ 8 * N)
    (by positivity)).add (((((I 2 Nat.prime_two).add (I 3 Nat.prime_three)).add (I p hp.out)).add
      ((q j).1.add (q j').1)).mul ν.cast_nonneg)))).le
    (a := fun w => N / 100 * ∑ Q ∈ s w, (lo y U τ Q.τ * k w Q : ℝ)) (fun w => by positivity) fun w => by
      have e2 := e1 w
      obtain ⟨s1, s2, hLocalSpec⟩ := hs w
      by_cases g : projectiveVanishingOrder w (6 * p : L) = 0 ∧ 0 ≤ projectiveVanishingOrder w j ∧ 0 ≤ projectiveVanishingOrder w j'
      · obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
        have x0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ WithZero.exp_ne_zero)
        have := h2 w (x ^ ∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ)⁻¹
          (inv_ne_zero (pow_ne_zero _ x0)) fun O hO => by
            have lv := scaled_core_integral_cusp_expansions (O := O) (τ := τ) C.toCore c ha (one_mem O) (by
              rw [one_mul, ← hj, hO]; exact order_nonneg_iff2.1 g.2.1)
            simp only [one_pow, one_mul] at lv
            have := localization O p A (R U τ) hPGe37 (by
                simpa only [map_inv₀, map_mul, map_ofNat, map_natCast] using
                  (hO _).2 (order_nonneg_iff2.1 (show 0 ≤ projectiveVanishingOrder w (6 * p : L)⁻¹ by rw [order_inv12]; omega)))
              lv P {Q ∈ s w | lo y U τ Q.τ ≠ 0} (fun Q => μ Q.τ) (fun Q => ι x ^ k w Q) ν ρ
              (c4_mem_of_j_mem P (hj' ▸ (hO _).2 (order_nonneg_iff2.1 g.2.2))) (fun h => s1 (Finset.mem_filter.1 h).1)
              (Finset.forall_mem_insert _ _ _ |>.2 ⟨c2, fun Q h => (Set.nonempty_of_ncard_ne_zero
                (Finset.mem_filter.1 h).2).elim fun X a => nonCM_of_compatible c1 a.1⟩)
              (s2.mono (Finset.coe_subset.2 (Finset.insert_subset_insert _ (Finset.filter_subset _ _))))
              (fun Q h => by
                obtain ⟨-, -, -, hKPos13, a, b, c⟩ := hLocalSpec Q (Finset.mem_filter.1 h).1
                exact ⟨⟨(congruence_nonunit_and_div_mem hO a hKPos13 hx).1, (congruence_nonunit_and_div_mem hO b hKPos13 hx).1, fun v v0 => (congruence_nonunit_and_div_mem hO (c v v0) le_rfl hx).1⟩,
                  (hMuSpec15 _).ge, pow_ne_zero _ ((map_ne_zero ι).2 x0), (congruence_nonunit_and_div_mem hO a hKPos13 hx).2, (congruence_nonunit_and_div_mem hO b hKPos13 hx).2⟩) hRhoBound
            simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at this
            rw [map_inv₀, map_pow, mul_left_comm, ← div_eq_inv_mul]
            exact mul_mem (pow_mem (neg_mem (natCast_mem O p)) ν) this
        rw [order_inv12, order_pow21, projectiveVanishingOrder.eq_def w x, hx, WithZero.log_exp, neg_neg, mul_one] at this
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_neg_add_iff_le.1 (by exact_mod_cast this) :
          ((∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ : ℕ) : ℝ) ≤ o w)) (by positivity)
        rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        split_ifs with l
        · have : (N : ℝ) * lo y U τ Q.τ ≤ 100 * μ Q.τ := by exact_mod_cast hMuBound15 Q.τ
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right this (k w Q).cast_nonneg]
        · simp [not_not.1 l]
      · obtain ⟨u, u0, u1, hULocalBound, hUDenominatorSpec⟩ := exists_local_denominator w j
        obtain ⟨v, v0, v1, v2, v3⟩ := exists_local_denominator w j'
        have := h2 w _ (mul_ne_zero (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) hFactorialCastNeZero)) fun O hO =>
          hValuationSubringBound O u v ((hO _).2 u1) ((hO _).2 hULocalBound) ((hO _).2 v1) ((hO _).2 v2)
        rw [order_mul19 (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) hFactorialCastNeZero), order_mul19 (pow_ne_zero _ u0) hFactorialCastNeZero,
          order_pow21, order_pow21, add_comm] at this
        rw [Finset.sum_eq_zero fun Q h => (g ⟨(hLocalSpec Q h).1, (hLocalSpec Q h).2.1, (hLocalSpec Q h).2.2.1⟩).elim, mul_zero]
        refine this.trans ?_
        have f1 : (projectiveVanishingOrder w (ν.factorial : L) : ℝ) ≤ ν * hEvalSingle w := by exact_mod_cast factorial_order_le ((W L).1 w).1 ν
        have f2 : projectiveVanishingOrder w (6 * p : L) = projectiveVanishingOrder w (2 : L) + projectiveVanishingOrder w (3 : L) + projectiveVanishingOrder w (p : L) := by
          rw [← order_mul19 two_ne_zero three_ne_zero, ← order_mul19 (by norm_num) (by exact_mod_cast p0.ne')]
          norm_num
        push_cast
        refine add_le_add le_rfl (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left v3 (by positivity))
          (by ring)) (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left hUDenominatorSpec (by positivity)) (by ring))
            (f1.trans (mul_le_mul_of_nonneg_left ?_ ν.cast_nonneg))))
        split_ifs <;> first | linarith | omega
  have D : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have hPGe3 : (37 : ℝ) ≤ p := by exact_mod_cast hPGe37
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have hLogPLeCube := le_self_pow₀ l1 three_ne_zero
  have hLogTwoLeLogP : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have hLogThreeLeLogP : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have hJBound := (q j).2
  have hJPrimeBound := (q j').2
  have hNuCastNonneg := ν.cast_nonneg (α := ℝ)
  rw [weighted_sum_const_mul, ← Finset.mul_sum, mul_div_assoc] at key
  generalize hT : ht j + ht j' + log p ^ 3 + badReductionHeight p j + badReductionHeight p j' = T
  have a1 : (∑ φ : L →+* ℂ, (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) / finrank ℚ L ≤ T := by
    rw [div_le_iff₀' D, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card L ℂ, nsmul_eq_mul, ← hT]
    nlinarith [mul_nonneg D.le hJBound, mul_nonneg D.le hJPrimeBound]
  have hTNonneg : 0 ≤ T := by linarith
  have a2 := key.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left (show ht j' ≤ T by linarith) (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left (show ht j ≤ T by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (show _ ≤ 3 * T by linarith) hNuCastNonneg))))
  refine le_of_mul_le_mul_left ?_ hNPos
  linarith [mul_le_mul_of_nonneg_right hOrder25 hTNonneg, mul_nonneg hNPos.le hTNonneg, mul_nonneg hNuCastNonneg hTNonneg]

end
end LargeGaloisImages.B
