/- Reading edition
Combines level-eight height comparisons, computable integer polynomial enumeration and
discriminant estimates to derive effective bounds from fixed-period transfer hypotheses.
-/

import P.Periods.E.EffectiveThetaConstantBounds
import P.Periods.C.ComputableUniformHeightBounds
import P.Periods.T.ThetaHeightAtDivisionPoints
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace PeriodLatticeRealization

open NumberField Height Matrix Module AbelianVarietyGalois Transcendence.K Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

theorem AlgebraicThetaPoint.exists_level_eight_log_height_le (z : AlgebraicThetaPoint g M K) (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) :
    ∃ (y : _ → K) (κ : ℂ), thetaConstantsLevelEight z.Ω = κ • (z.i ∘ y) ∧ logHeight y ≤ logHeight z.y := by
  obtain ⟨x, ⟨κ, -, hκ⟩, hx⟩ := theta_height_at_division_points g 8 M K z M₀ hNormOne10 0
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨j, rfl⟩ := hNormOne10
  have j₀ : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have e : z.i (ζ ^ j ^ 2) = Complex.exp (π * Complex.I / 64) := by
    rw [map_pow, hζ, ex, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  generalize ζ ^ j ^ 2 = η at e
  have one : η ^ 128 = 1 := z.i.injective (by
    rw [map_pow, e, map_one, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  refine ⟨fun c => η ^ (∑ i, (c.1 i * c.2 i : ℕ)) * x c, κ, funext fun c => ?_,
    (log_height_eq_of_abs_eq fun v c => ?_).trans_le hx⟩
  · have t : scaledShiftPoint (ν := Fin g) (8 * j) 0 = 0 := by ext <;> simp [scaledShiftPoint, localShiftPoint]
    rw [Pi.smul_apply, Function.comp_apply, map_mul, map_pow, e, smul_eq_mul, mul_left_comm,
      show κ * z.i (x c) = _ from (congrFun hκ c).symm, t, ← Complex.exp_nat_mul]
    simp only [trivialAbelianVariety, jetMatrix, of_apply, jets, sym, zero_add, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ex, Option.elim, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← tsum_mul_left, thetaConstantsLevelEight]
    refine tsum_congr fun l => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [point2, dotProduct_add]
    push_cast
    rw [mul_add, mul_add, add_left_comm]
    congr 1
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hcLe2]; push_cast; ring
  · have : v η = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 128) (by decide)).1 (by
      rw [← v.map_pow, one, v.map_one])
    simp [this]

theorem norm_embedding_le_mul_height4 (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ mulHeight₁ z := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace K, max (v z) 1 := one_le_finprod fun v => le_max_right _ _
  have h2 : ‖φ z‖ ≤ ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult := by
    calc ‖φ z‖ = InfinitePlace.mk φ z := (InfinitePlace.apply φ z).symm
      _ ≤ max (InfinitePlace.mk φ z) 1 := le_max_left _ _
      _ ≤ max (InfinitePlace.mk φ z) 1 ^ (InfinitePlace.mk φ).mult :=
          le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_ne_zero)
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact Finset.prod_induction _ (fun a => (1 : ℝ) ≤ a)
          (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun v _ => one_le_pow₀ (le_max_right _ _)
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

def boundedIntLists (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (AbelianVarietyArithmetic.ThetaCompatible.symmetricIntRange b).map (· :: l))^[k] [[]]

theorem mem_bounded_integer_lists {b : ℕ} {l : List ℤ} (h : ∀ a ∈ l, a.natAbs ≤ b) : l ∈ boundedIntLists b l.length := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [boundedIntLists, List.length_cons, Function.iterate_succ_apply']
    have := h a (.head _)
    exact List.mem_flatMap.2 ⟨l, ih fun c m => h c (.tail _ m), List.mem_map.2 ⟨a, List.mem_map.2
      ⟨(a + b).toNat, List.mem_range.2 (by omega), by omega⟩, rfl⟩⟩

theorem computable_height_coefficient_lists : Computable fun H => boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1) := by
  have step : Computable fun x : (ℕ × ℕ) × List (List ℤ) =>
      x.2.flatMap fun l => (AbelianVarietyArithmetic.ThetaCompatible.symmetricIntRange x.1.1).map (· :: l) := by fun_prop
  have two : Computable₂ boundedIntLists := AbelianVarietyArithmetic.tailComplementSum.iterate step .snd (.const _)
  exact two.comp (by fun_prop) .succ

theorem le_sum_map_range (f : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : f i ≤ ((List.range (k + 1)).map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)))

theorem foldr_eq_sum_mul_pow {k : ℕ} (a : Fin k → ℤ) (x : ℂ) :
    (List.ofFn a).foldr (fun (a : ℤ) s => a + x * s) 0 = ∑ i, a i * x ^ i.1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_succ, ih, Finset.mul_sum, pow_succ', mul_left_comm]

theorem exists_bounded_annihilating_list (i : K →+* ℂ) {x : K} (hd : finrank ℚ K ≤ H) (hx : mulHeight₁ x ≤ H) :
    ∃ l ∈ boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1), (∃ a ∈ l, a ≠ 0) ∧
      l.foldr (fun (a : ℤ) s => a + i x * s) 0 = 0 := by
  obtain ⟨d, d₀, hdLe, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨List.ofFn fun j : Fin (H + 1) => (minpoly ℤ (d * x)).coeff j * d ^ j.1, ?_, ⟨_, List.mem_ofFn.2
    ⟨⟨_, Nat.lt_succ_of_le deg⟩, rfl⟩, by simp [(minpoly.monic int).coeff_natDegree, d₀]⟩, ?_⟩
  · refine (List.length_ofFn ▸ mem_bounded_integer_lists (List.forall_mem_ofFn_iff.2 fun j => ?_) :)
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (hdLe.trans hx) ((norm_embedding_le_mul_height4 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (hdLe.trans hx) _).trans (pow_le_pow_right₀ H₁ j.is_le)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have e := congrArg i (minpoly.aeval ℤ (d * x))
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range, map_sum, map_zero] at e
    rw [foldr_eq_sum_mul_pow, ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, mul_assoc]

theorem mul_height_ratio_le {ι : Type} [Finite ι] (y : ι → K) (c c' : ι) : mulHeight₁ (y c / y c') ≤ mulHeight y := by
  refine (mulHeight₁_div_eq_mulHeight _ _).trans_le (le_of_eq_of_le (congrArg _ ?_) (mulHeight_comp_le ![c, c'] y))
  ext j
  fin_cases j <;> rfl

theorem HasBoundedThetaHeight.hasThetaRatioPolynomials_of_bounded_height {Ω : Matrix (Fin g) (Fin g) ℂ} (h : HasBoundedThetaHeight H Ω) :
    HasThetaRatioPolynomials (boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)) Ω := fun c c' => by
  obtain ⟨L, _, i, y, κ, e, hd, hy⟩ := h
  rcases eq_or_ne κ 0 with rfl | hKappaNe6
  · simpa [e] using exists_bounded_annihilating_list i (x := 0) hd (mulHeight₁_zero.trans_le ((one_le_mulHeight y).trans hy))
  have := exists_bounded_annihilating_list i hd ((mul_height_ratio_le y c c').trans hy)
  simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hKappaNe6, Function.comp_apply] using this

theorem exists_effective_form (K : ComplexSubfield) [NumberField K] (n : ℕ) : ∃ S : Finset (FinitePlace6 K),
    (∀ w ∉ S, ∀ E : CoordinateRankEmbedding w, n < E.p) ∧ ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * n.factorial := by
  have ne : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine ⟨(Ideal.finite_factors ne).toFinset, fun w hw E => not_le.1 fun c => hw ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 (w.asIdeal.mem_of_dvd
      (Nat.cast_dvd_cast (E.prime.out.dvd_factorial.2 c)) ((E.above _).2 ?_)))
    have : E.e (((E.p : 𝓞 K) : K) : AlgNumbers) = algebraMap ℚ_[E.p] _ E.p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hNormNe (w : FinitePlace6 K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd := _root_.map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime (t := (Ideal.finite_factors ne).toFinset)
    (fun v _ w _ c => v.isCoprime_of_ne w c) fun w => (Ideal.finite_factors ne).mem_toFinset.1)
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (hNormNe w), ← Nat.cast_prod]
  refine (log_le_log (Nat.cast_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => hNormNe w).bot_lt)
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) hd))).trans ?_
  rw [Nat.cast_pow, log_pow]
  gcongr
  exact log_le_self (Nat.cast_nonneg _)

theorem degree_bound_le_aux {D : ℕ} {s : ℝ} (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (hs : s ≤ finrank ℚ K * n.factorial) : D ≤ D * (n * n.factorial + n + 1) ∧
      D * (s + log |(discr K : ℝ)| + 1) ≤ (D * (n * n.factorial + n + 1) : ℕ) := by
  refine ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), ?_⟩
  push_cast
  gcongr
  · exact hs.trans (by gcongr; exact hK.1)
  · rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hK.2)

theorem mul_height_le_three_pow_of_log_height {ι : Type} [Finite ι] {y : ι → K} (h : logHeight y ≤ H) : mulHeight y ≤ (3 ^ H : ℕ) := by
  rw [← exp_log (mulHeight_pos y), ← logHeight_eq_log_mulHeight, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _)
  rwa [exp_one_pow, exp_le_exp]

theorem AlgebraicThetaPoint.bounded_theta_height_of_log_height {L : ComplexSubfield} [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M)
    (hL : finrank ℚ L ≤ H) (h : logHeight z.y ≤ H) : HasBoundedThetaHeight (3 ^ H) z.Ω :=
  have ⟨y, κ, e, hy⟩ := z.exists_level_eight_log_height_le M₀ hNormOne10
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (Nat.lt_pow_self (by decide)).le, mul_height_le_three_pow_of_log_height (hy.trans h)⟩

theorem of_computable_uniform_level_bounds {P : ℕ → ℕ → Prop} {D : ℕ → ℕ} (hD : Computable D)
    (h : ∀ g d n, P g d → g ≤ n → d ≤ n → ∃ M ≠ 0, 8 ∣ M ∧ ∃ d', d ≤ d' ∧ EnlargedPeriodHeightBound g M d' (D n) (D n)) :
    ComputableEnlargedThetaBounds P := by
  have hH : Computable fun n => 3 ^ (D n * (n * n.factorial + n + 1)) := by fun_prop
  refine ⟨_, _, hH, computable_height_coefficient_lists.comp hH, fun n K _ A σ U t u p hK hA good x => ?_⟩
  obtain ⟨M, M₀, hNormOne10, d, hd, k⟩ := h _ _ n p hA hK.1
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  obtain ⟨L, _, z, N, Q, deg, q, q', localShiftPoint, ht⟩ := k K A S σ U t u hd rfl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x
  have low := z.bounded_theta_height_of_log_height M₀ hNormOne10 (deg.trans (degree_bound_le_aux hK size).1) (ht.trans (degree_bound_le_aux hK size).2)
  exact ⟨_, N, Q, z.siegelProof, q, q', localShiftPoint, low, low.hasThetaRatioPolynomials_of_bounded_height⟩

theorem exists_computable_period_data_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : EffectiveFixedPeriodTransfer) (hM : Computable M)
    (hC : Computable₂ C) (h : UniformThetaHeightBound M C) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (n : ℕ) (K : ComplexSubfield) [NumberField K]
      (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ CoordinateFamily A σ)
      (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
      (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) → IsNormalizedExponential (U := U) t u → CellAssignment Ω → N.det ≠ 0 →
      (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
      (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
      ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint (dim A) (M (dim A)) L), z.Ω = Ω ∧ finrank ℚ L ≤ H n ∧
        logHeight z.y ≤ H n := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (g + M g + n + n.factorial) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.2 + M x.2 + x.1 + x.1.factorial)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => le_sum_map_range _⟩
  obtain ⟨T, hT, a⟩ : ∃ T : ℕ → ℕ, Computable T ∧ ∀ n, ∀ g ≤ n, E (n, g) * B (n, g) + E (n, g) ≤ T n :=
    ⟨fun n => ((List.range (n + 1)).map fun g => E (n, g) * B (n, g) + E (n, g)).sum, by fun_prop,
      fun n _ => le_sum_map_range fun g => E (n, g) * B (n, g) + E (n, g)⟩
  refine ⟨fun n => T n * (n * n.factorial + n + 1), by fun_prop, fun n K _ A σ U t u Ω N hK hA good x s d k k' => ?_⟩
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  obtain ⟨M₀, hNormOne10, θ⟩ := h (dim A)
  obtain ⟨L, _, z, rfl, deg, ht⟩ := p _ _ n _ _ _ M₀ hNormOne10 n.factorial_ne_zero θ (e n _ ▸ b (n, dim A)) K A S σ U t u Ω N
    hK.1 rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x s d k k'
  rw [← e] at deg ht
  have : 0 ≤ log |(discr K : ℝ)| := (log_intCast_nonneg _).trans_eq (log_abs _).symm
  exact ⟨L, ‹_›, z, rfl, (deg.trans (le_add_self.trans (a n _ hA))).trans (degree_bound_le_aux hK size).1,
    (ht.trans (by gcongr; exact le_self_add.trans (a n _ hA))).trans (degree_bound_le_aux hK size).2⟩

theorem effective_bound_of_period_transfer {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : EffectiveFixedPeriodTransfer) (hM : Computable M)
    (hC : Computable₂ C) (h : UniformThetaHeightBound M C) : ComputableFixedThetaBounds := by
  obtain ⟨H, hH, k⟩ := exists_computable_period_data_bound p hM hC h
  replace hH : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, hH, computable_height_coefficient_lists.comp hH, fun n K _ A σ U t u Ω N a b c d e f g i => ?_⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N a b c d e f g i
  have low := z.bounded_theta_height_of_log_height (h _).1 (h _).2.1 deg ht
  exact ⟨low, low.hasThetaRatioPolynomials_of_bounded_height⟩

theorem theta_height_transfer_implications : ThetaBoundTransferStatements := by
  refine ⟨fun h g d => ?_, fun ⟨M, D, _, hD, h⟩ => ?_, fun _ _ => effective_bound_of_period_transfer⟩
  · obtain ⟨M, M₀, hNormOne10, k⟩ := h g
    obtain ⟨D, A, k⟩ := k d
    exact of_computable_uniform_level_bounds (.const (D + A)) fun _ _ _ p _ _ =>
      ⟨M, M₀, hNormOne10, d, p.2, p.1 ▸ k.mono le_self_add le_add_self⟩
  refine of_computable_uniform_level_bounds (D := fun n => ((List.range (n + 1)).map (D · n)).sum) (AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map
    (by fun_prop) (hD.comp .snd .fst))) fun g d n _ hg hd => ⟨_, (h g).1, (h g).2.1, n, hd, ?_⟩
  exact ((h g).2.2 n).mono (le_sum_map_range (D · n) hg) (le_sum_map_range (D · n) hg)

end PeriodLatticeRealization
