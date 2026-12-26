/- Reading edition
Gathers p-adic norm, divisibility and level monotonicity lemmas and combines reduction,
component, height, orbit counting and conjugation inputs to prove the lifted cell
existence statement.
-/

import P.PureShimura.E.ExponentialArithmeticLevelBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.LiftedCellExistence
open Matrix NumberField Finset LevelBoundAlgebraic
open Transfer4 (Lower2)
open E (ComplexSubfield)

theorem norm2 (l : pairConsistencyIndicator) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem one_le_prime (l : pairConsistencyIndicator) : (1 : ℝ) < l.1 := Nat.one_lt_cast.2 l.2.one_lt
theorem isLinearApproach_mono2 {n : ℕ} {K : Type} [Field K] {v : Val K} {r s : ℝ} {g : GL (Fin n) K} (h : Control v r g) (l : r ≤ s) : Control v s g :=
  ⟨fun i j => (h.1 i j).trans l, fun i j => (h.2 i j).trans l⟩
theorem mem_centralizer_iff8 {n : ℕ} {K : Type} [Field K] {S : Set (SquareMatrix n K)} {g : GL (Fin n) K} : g ∈ genericFiberMap S ↔ ∀ a ∈ S, a * g.1 = g.1 * a :=
  ⟨fun h => h.1, fun h => ⟨h, fun a m => (Commute.units_inv_right (h a m)).eq⟩⟩
theorem lower_mono_of_dvd {n N N' : ℕ} {α : SquareMatrix n ℚ} (h : Lower2 N α) (d : N ∣ N') (p : 0 < N') : Lower2 N' α := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨-, a, A, B, hA, hB⟩ := h
  have : ∀ (A : SquareMatrix n ℤ) (β : SquareMatrix n ℚ), Transfer4.queryKey A = (N : ℚ) • β → Transfer4.queryKey (k • A) = ((N * k : ℕ) : ℚ) • β := fun A β e => by
    rw [Nat.cast_mul, mul_comm, mul_smul, ← e]; ext; simp only [Transfer4.queryKey, map_apply, Matrix.smul_apply]; simp
  exact ⟨p, a, _, _, this A _ hA, this B _ hB⟩
theorem of_dvd7 {a b : Type} {q q' : ℕ} {A : Matrix a b ℂ} (h : IsIntegralWithDenom q A) (d : q ∣ q') : IsIntegralWithDenom q' A := by
  obtain ⟨k, rfl⟩ := d
  intro i j
  have := (h i j).nsmul k
  simpa [mul_comm, mul_left_comm, mul_assoc] using this
theorem exists_dvd_with_factorization (m : pairConsistencyIndicator → ℕ) {N : ℕ} (p : 0 < N) (h : ∀ l, l.1 ^ m l ∣ N) : ∃ M, M ∣ N ∧ ∀ l : pairConsistencyIndicator, M.factorization l = m l := by
  have k : ∀ a, (if h : a.Prime then m ⟨a, h⟩ else 0) ≤ N.factorization a := fun a => by
    split_ifs with e
    exacts [(e.pow_dvd_iff_le_factorization p.ne').1 (h ⟨a, e⟩), zero_le]
  let f : ℕ →₀ ℕ := Finsupp.onFinset N.factorization.support _ fun a e =>
    Finsupp.mem_support_iff.2 fun z => e (Nat.le_zero.1 (z ▸ k a))
  exact ⟨_, Nat.prod_pow_dvd_of_le_factorization (f := f) k, fun l => by
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (f := f) k]; exact dif_pos l.2⟩
def mono {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q q' : ℕ} (b : GaloisTransferData D D₁ F ε q) (d : q ∣ q') (p : 0 < q') : GaloisTransferData D D₁ F ε q' :=
  { b with
    quarterMin := let ⟨a, _, ⟨c₁, c₂, c₃, c₄, hBoundLe10, c₆⟩, e, f⟩ := b.quarterMin
      ⟨a, p, ⟨c₁, c₂, c₃, c₄, hBoundLe10.trans (Nat.cast_le.2 (Nat.le_of_dvd p d)), c₆⟩, e.trans (Int.natCast_dvd_natCast.2 d), f⟩
    rat := ⟨b.rat.1, b.rat.2.1, of_dvd7 b.rat.2.2.1 d, of_dvd7 b.rat.2.2.2.1 d, b.rat.2.2.2.2⟩ }
theorem conj_mem_degreeBlock {n : ℕ} {U : RationalSubspace n} (σ : ℂ ≃+* ℂ) {a : Vec2 n ℂ} (h : a ∈ degreeBlock U) : σ ∘ a ∈ degreeBlock U :=
  L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
variable {D D' : Datum2} {i : Support2 D D'} {c q : ℕ} {s : BoundedReductionData i c q}
theorem main_statement_of_component_inputs (τ : SeparationBoundData s) : ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).IsProductDecomp ρ → IsRelated2 i.F ρ (.refl ℂ) → IsRelated2 s.L ρ (.refl ℂ) := by
  intro l m ρ hRho hRhoAux z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ hRho) (ext fun x y => hRhoAux _ (s.fl.2.2.1 x y).2) (ext fun x y => hRhoAux _ (s.fl.2.2.2.2.1 x y).2)
    fun x => ⟨fun h => by simpa [Function.comp_def] using conj_mem_degreeBlock ρ.symm h, conj_mem_degreeBlock ρ⟩
  obtain ⟨j, hjNe⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.mem_roots_map_of_eval_eq_zero.1.inducedMap c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have hStarMem : star z ∈ s.L := (s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.2.2 starRingAut z hz).1
  have h1 : ρ (z + star z) = z + star z := hRhoAux _ (s.fl.2.1 _ (add_mem hz hStarMem) (by rw [star_add, star_star, add_comm]))
  have h2 : ρ ((z - star z) * a j) = (z - star z) * a j := hRhoAux _ (s.fl.2.1 _ (mul_mem (sub_mem hz hStarMem) (mem j)) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' hjNe, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

set_option maxHeartbeats 800000 in
theorem liftedCellExists_of_inputs (reduction_exists_of_domain_props : reductionExistsStatement) (component_bounds_assembly : ComponentBoundsAssembly) (heightsStatement_of_uniform : heightsStatementFromUniform) (la : WeightOneCaseOrbitCount) (lb : Sl2CaseOrbitCount) (hAuxInput17 : uniformApprox) (hProjection2 : Sl2CaseConjugateInverse) (auxiliary_bound_of_function_estimate : LocalIntegrality2) (arithmetic_group_properties_hold : arithmeticGroupFacts) : liftedCellExistsStatement := by
  intro D D' c f
  by_cases hNoSol : W.isIrreducibleDatum D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (hNoSol s.hy.1).elim⟩⟩
  obtain ⟨baseConst, reduction_exists_of_domain_props⟩ := reduction_exists_of_domain_props D hNoSol f
  obtain ⟨c₁, hc⟩ : ∃ x, x = baseConst + c + f + 2 := ⟨_, rfl⟩
  obtain ⟨boundConst, component_bounds_assembly⟩ := component_bounds_assembly c₁
  obtain ⟨Cb, heightsStatement_of_uniform⟩ := heightsStatement_of_uniform c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, hProjection2⟩ := hProjection2 c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, hProjection2⟩ := hProjection2 C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + baseConst := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (boundConst + Cb + 1) := ⟨_, rfl⟩
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨hFlBound, _, hFlLast⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, hDOne, n1, hqb, ⟨b₀⟩⟩ := reduction_exists_of_domain_props i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.proj2.1.fa.1 (fun z =>
    s.proj2.1.mu.2.2.2.1 (by rw [← s.proj2.1.fa.2.1, z, zero_mul, zero_mulVec])) s.proj2.1.fa.2.2.1 s.proj2.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * hDOne := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.mem_roots_map_of_eval_eq_zero.1.pt.2.1 (Nat.factorial_pos _)) b₀.quarterMin.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, hDeltaBound, torusReflectionPair, hRhoInv, co, m0, hm, existsIntDerivation, boundMulOfSpan, tb⟩ := heightsStatement_of_uniform D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (main_statement_of_component_inputs τ)
  replace component_bounds_assembly := component_bounds_assembly D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.quarterMin.2.2.2.1)) (by omega)
    torusReflectionPair hRhoInv co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (boundConst + Cb + 1) := ⟨_, rfl⟩
  have hQOnePos : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ boundConst + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : pairConsistencyIndicator, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, norm2 l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (one_le_prime l).le ((Nat.factorization_le_iff_dvd (by positivity) hQOnePos.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : pairConsistencyIndicator) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, hPos, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_prime l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) hPos.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (one_le_prime l)) r1)
  classical
  let τ' : SeparationBoundData s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have hLocalMem : ∀ l : pairConsistencyIndicator, shiftedCoordEval l t ∈ G D₁.L ℚ_[l] ⊓ genericFiberMap {(shiftedCoordEval l δ).1, (shiftedCoordEval l w).1} := fun l => ⟨((arithmetic_group_properties_hold D₁).1 t boundMulOfSpan.1.1).1 l, mem_centralizer_iff8.2 (by
    have k : ∀ a : FiniteGrowthAlgebra D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (shiftedCoordEval l a).1 * (shiftedCoordEval l t).1 = (shiftedCoordEval l t).1 * (shiftedCoordEval l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (mem_centralizer_iff8.1 boundMulOfSpan.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : pairConsistencyIndicator, ∃ (hTLeL : padicGL D₁.n l) (K' P : _) (e : _) (x I J : ℕ), Lower D₁.L K' P (shiftedCoordEval l δ) (shiftedCoordEval l w) hTLeL e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → hTLeL = shiftedCoordEval l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : SameWeightHeightLe D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) hTLeL, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.shareChannel (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → hTLeL = 1) ∧ K' = ProductExpansionNormBounds D₁.L l ∧
        P = congruenceSubgroup3 D₁.L (padicVal l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases zero_add_shift_eq_mixed_add_zero : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 zero_add_shift_eq_mixed_add_zero).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, hTZero⟩ := component_bounds_assembly l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) hQOnePos.ne').2 (dq boundConst (by omega)) l)
      have hPowDvd : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ zero_add_shift_eq_mixed_add_zero) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, height_bound_of_offdiag⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, hPowDvd _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, height_bound_of_offdiag.trans (up _ _ (by omega)), hTZero⟩, fun h => (h zero_add_shift_eq_mixed_add_zero).elim⟩
      · let d' : SameWeightHeightLe D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) (shiftedCoordEval l t) := { d with
          rowSchedule := ⟨d.rowSchedule.1, d.rowSchedule.2.1, d.rowSchedule.2.2.1, isLinearApproach_mono2 (((tb l).2.2 m').2 _ _ d hTZero) (nb l)⟩
          tt := ⟨hLocalMem l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, height_bound_of_offdiag⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, hPowDvd _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (height_bound_of_offdiag.trans (up _ _ (by omega))), hTZero⟩, fun h => (h zero_add_shift_eq_mixed_add_zero).elim⟩
    obtain ⟨x, x1, hXZeroOfDvd, hXPosOfThree, hXRest⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        Control (padicVal l) (l.1 ^ x) (shiftedCoordEval l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd hQOnePos.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => zero_add_shift_eq_mixed_add_zero (mem_filter.2 ⟨m', h⟩)
        refine isLinearApproach_mono2 ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (one_le_prime l).le (by linarith)
      · exact isLinearApproach_mono2 ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (one_le_prime l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, hAuxInput17 _ _ _ _ _ _ _ _ (one_mem _) (isLinearApproach_mono2 ⟨entryBound_one, entryBound_one⟩ (one_le_pow₀ (one_le_prime l).le)) hXPosOfThree,
        (pd l _ _ x1).mul_right _, hXZeroOfDvd, hXPosOfThree, fun h => (h hB).elim, fun h => (zero_add_shift_eq_mixed_add_zero h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, hAuxInput17 _ _ _ _ _ _ _ _ (hLocalMem l) hXRest hXPosOfThree, (pd l _ _ x1).mul_right _, hXZeroOfDvd, hXPosOfThree, fun _ => rfl,
        fun h => (zero_add_shift_eq_mixed_add_zero h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose hTLeL K' P e x I J k1_2 k2 hLower8 hPowEq19 hMulLe18 hDSpec12 hLocalSpec19 using key
  choose d hDSpec12 using hDSpec12
  have hProdPos : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos hQOnePos _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, hMDvd, M2⟩ := exists_dvd_with_factorization x hProdPos k2
  have M0 := Nat.pos_of_dvd_of_pos hMDvd hProdPos
  have hDvdIff : ∀ l : pairConsistencyIndicator, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have hMemFactors : ∀ l : pairConsistencyIndicator, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 hQOnePos, M, δ, w, ⟨K', P, hTLeL, e, I, J, _, ⟨b.quarterMin.1, M0, (hDvdIff ⟨3, Nat.prime_three⟩).2 (hPowEq19 _ rfl), hMemFactors⟩,
    fun l => (M2 l).symm ▸ k1_2 l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k hKPrime a b =>
      ((hDvdIff ⟨k, hKPrime⟩).1 a).ne' (hLower8 _ b), hMDvd⟩, ⟨hDeltaBound, torusReflectionPair, fun a h => ⟨(existsIntDerivation a h).1, lower_mono_of_dvd (existsIntDerivation a h).2.1 (dq _ (by omega)) hQOnePos, (existsIntDerivation a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := hDSpec12 l m; ⟨(hMemFactors l).2 ((hDvdIff l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (hLocalSpec19 l m).2⟩⟩⟩
  · have hTwoLe : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (abs_le_bound hTwoLe _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (pow_le_pow_mul3 (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (pow_le_pow_mul3 (add_le_pow_succ3 hTwoLe h0 (hTwoLe.trans_eq (pow_one _).symm)) _))
  · rw [SeparationBoundData.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos hQOnePos _) (prod_pow_dvd _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := auxiliary_bound_of_function_estimate D₁ b.quarterMin.1 τ'.𝓛 hTLeL M M0 (fun l m => (hProjection2 _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (hLocalSpec19 l m).1 hB
      exact ⟨a, a1, fun l => (k1_2 l).level2.2.2.1 (by rw [← M2, ← norm2 l M0]; exact a2 l)⟩
    · exact ⟨t, boundMulOfSpan.1, fun l => by rw [hMulLe18 l hB, inv_mul_cancel]; exact one_mem _⟩

end PureShimura2.PadicLevelBounds.LiftedCellExistence
