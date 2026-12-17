/- Reading edition
Collects elementary natural-number power inequalities and product divisibility facts,
including a bound of log m by a power of V(log2N+1) whenever m ≤ 2Nᵃ with a < k.
-/

import P.PureShimura.A.ArithmeticMonodromyReductionSteps
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.LevelBoundAlgebraic
open Matrix NumberField Finset
open W (reindexRat AdmissibleExtension)
open GeometricPointStabilizers (absoluteConstsBounded)

theorem add_le_pow_succ3 {W a b x y : ℕ} (h : 2 ≤ W) (p : x ≤ W ^ a) (q : y ≤ W ^ b) : x + y ≤ W ^ (a + b + 1) := by
  have := Nat.pow_le_pow_right (by omega : 0 < W) (Nat.le_add_right a b)
  have := Nat.pow_le_pow_right (by omega : 0 < W) (Nat.le_add_left b a)
  rw [pow_succ]; nlinarith
theorem pow_le_pow_mul3 {W a x : ℕ} (p : x ≤ W ^ a) (k : ℕ) : x ^ k ≤ W ^ (a * k) := pow_mul W a k ▸ Nat.pow_le_pow_left p k
theorem abs_le_bound {W : ℕ} (h : 2 ≤ W) (c : ℕ) : c ≤ W ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h c)
theorem log_le_pow_log_of_le_two_mul_pow {V N a k m : ℕ} (v : 2 ≤ V) (l : a < k) (h : m ≤ 2 * N ^ a) : Real.log m ≤ ((V * (Nat.log 2 N + 1)) ^ k : ℕ) := by
  have h1 : m ≤ 2 ^ ((V * (Nat.log 2 N + 1)) ^ k) := by
    refine (h.trans (Nat.mul_le_mul_left 2 (pow_le_pow_mul3 (Nat.lt_pow_succ_log_self one_lt_two N).le _))).trans ?_
    rw [← pow_succ']
    refine Nat.pow_le_pow_right two_pos ?_
    have := Nat.mul_le_mul ((Nat.succ_le_of_lt l).trans (abs_le_bound v k)) (Nat.le_self_pow (by omega : k ≠ 0) (Nat.log 2 N + 1))
    rw [← mul_pow] at this
    refine le_trans ?_ this
    simp only [Nat.succ_eq_add_one]
    nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · simp only [Nat.cast_zero, Real.log_zero, Nat.cast_nonneg]
  refine (Real.log_le_log (Nat.cast_pos.2 m0) (Nat.cast_le.2 h1)).trans ?_
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
theorem succ_le_mul {u x : ℕ} (h : 2 ≤ u) (p : 0 < x) : x.succ ≤ u * x := by rw [Nat.succ_eq_add_one]; nlinarith
theorem prod_pow_dvd (s : Finset pairConsistencyIndicator) (a : pairConsistencyIndicator → ℕ) {N : ℕ} (h : ∀ l ∈ s, l.1 ^ a l ∣ N) : ∏ l ∈ s, l.1 ^ a l ∣ N :=
  Finset.prod_dvd_of_isRelPrime (fun l _ l' _ d => Nat.coprime_iff_isRelPrime.1
    (Nat.coprime_pow_primes _ _ l.2 l'.2 fun e => d (Subtype.ext e))) h
theorem covering_mono2 {D : Datum2} {Γ} {A A' : Set (Vec2 D.n ℝ)} {d d' : ℕ} (h : absoluteConstsBounded D Γ A d) (s : A' ⊆ A) (l : d ≤ d') : absoluteConstsBounded D Γ A' d' :=
  let ⟨m, U, x, f, a, b, c⟩ := h; ⟨m, U, x, f, a.trans l, b, fun y k => c y (s k)⟩
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s}
theorem prod_pos_and_le (κ : LiftedCellData τ c₁ C C' q₁) : 0 < ∏ l ∈ κ.g.T, κ.g.I l ∧ (∏ l ∈ κ.g.T, κ.g.I l) * τ.N ≤ q₁ ^ C' * ∏ l ∈ κ.g.T, κ.g.J l := by
  refine ⟨prod_pos fun l _ => ?_, ?_⟩
  · obtain ⟨𝒱, a, -, b⟩ := (κ.g.lo l).exists_fourth_roots
    obtain ⟨_, -, m, -⟩ := b 1 (one_mem _)
    exact (card_pos.2 ⟨_, m⟩).trans_le a
  have hSubsetT : τ.𝓛 ⊆ κ.g.T := fun l m => (κ.on l m).1
  rw [← prod_subset hSubsetT fun l _ m => (κ.off l m).2.2.2.1, ← prod_subset hSubsetT fun l _ m => (κ.off l m).2.2.2.2, SeparationBoundData.N,
    ← prod_mul_distrib]
  refine (prod_le_prod' fun l m => (κ.on l m).2.2.2.2.1).trans ?_
  rw [prod_mul_distrib]
  refine Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos κ.b.quarterMin.2.1 _) (prod_pow_dvd _ _ fun l _ => ?_))
  rw [pow_mul']
  exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _

set_option maxHeartbeats 800000 in
theorem levelBound_holds2 : levelBoundFromInputs := by
  intro S exceptionRateNNReal boundedAbelianFrameLift_of_parts hScaleSpec8 liftedCellExists_of_inputs hStepSpec cell_orbit_bound_of_fixed_point set idempotent_bound_holds modularImageFiniteIndex_of_inputs exists_bounded_algebraic_lift divisor_bound_holds D D' cr
  have hWD : W.isIrreducibleDatum D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.chartData2.1
  obtain ⟨a₁, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts D D' hWD
  obtain ⟨a₂, hScaleSpec8⟩ := hScaleSpec8 D D'
  obtain ⟨a₃, idempotent_bound_holds⟩ := idempotent_bound_holds D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  obtain ⟨n, hnSpec, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts c (by omega) (20 * c ^ 6)
  obtain ⟨cBound, hScaleSpec8⟩ := hScaleSpec8 c (by omega)
  obtain ⟨C₃, idempotent_bound_holds⟩ := idempotent_bound_holds c (by omega)
  obtain ⟨c₁, b₁, liftedCellExists_of_inputs⟩ := liftedCellExists_of_inputs D D' c n
  obtain ⟨b₂, modularImageFiniteIndex_of_inputs⟩ := modularImageFiniteIndex_of_inputs C₃ c c₁
  obtain ⟨b₃, exists_bounded_algebraic_lift⟩ := exists_bounded_algebraic_lift c c₁
  obtain ⟨C', liftedCellExists_of_inputs⟩ := liftedCellExists_of_inputs (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, modularImageFiniteIndex_of_inputs⟩ := modularImageFiniteIndex_of_inputs (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, exists_bounded_algebraic_lift⟩ := exists_bounded_algebraic_lift (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨hStepBound, cell_orbit_bound_of_fixed_point⟩ := cell_orbit_bound_of_fixed_point c₁
  obtain ⟨rateBound, r, z, exceptionRateNNReal⟩ := exceptionRateNNReal D cr c₁
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * rateBound + 1 + 1) * hStepBound := ⟨_, rfl⟩
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (hnSpec + (C' + e₄)) * cBound * 3 := ⟨_, rfl⟩
  obtain ⟨cd, divisor_bound_holds⟩ := divisor_bound_holds e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((hnSpec + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  refine ⟨e₆ + hnSpec + hnSpec * cBound + 3, fun y y' U U' t B β e e' ψ P gp ex hHypSpec hHypAux => ?_⟩
  obtain ⟨K, hKProp, hKCond, hKAux, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts P
  refine ⟨K, hKProp, by omega, fun p E x 𝔱 δ pp hP tor hCond => ?_⟩
  obtain ⟨witness, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts y U t E x 𝔱 δ hP tor
  refine ⟨witness.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' tNext δ' N hSpec _ hCond2 hAux hClass ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := boundedAbelianFrameLift_of_parts y' U' B β e e' ψ p p' x' tNext δ' N gp ex hHypSpec hHypAux pp hSpec hCond2 hCond hAux hClass ir hN
  have hNPos : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have hTwoLeW : 2 ≤ W := by omega
  rcases hScaleSpec8 _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((pow_le_pow_mul3 hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := liftedCellExists_of_inputs _ q s τ₀ hKCond
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have hTauNLeN : τ.N ≤ N := Nat.le_of_dvd hNPos (prod_pow_dvd _ _ fun l m => (τ.pl l m).2.2.1)
  have hDivisorsCardPos : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 hNPos.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hqAddWLeU : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ hDivisorsCardPos).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases hundred_le_lam : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ pow_le_pow_mul3 (h.trans (pow_le_pow_mul3 (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) hundred_le_lam)) _)) 3
    have h2 := (divisor_bound_holds (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_mul3 (add_le_pow_succ3 hTwoLeW (hq₁.trans (pow_le_pow_mul3 (add_le_pow_succ3 hTwoLeW hq
      (hTwoLeW.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (divisor_bound_holds N hNPos).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hNPos.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (abs_le_bound hTwoLeW _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace hundred_le_lam := not_le.1 hundred_le_lam
  obtain ⟨lv, hLevelSpec, R, R', r1, r2, hShiftProp, hShiftCond, hShiftSpec, hShiftAux⟩ := hStepSpec _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := modularImageFiniteIndex_of_inputs _ _ _ _ s τ q₁ κ
  obtain ⟨hKappaProp, hKappaCond⟩ := prod_pos_and_le κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have hMLeNCube : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.quarterMin.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (hundred_le_lam.le.trans hTauNLeN)) (Nat.pow_le_pow_left hTauNLeN 2))
  have quarterMin := κ.b.quarterMin.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := exceptionRateNNReal κ.D₁ (height_mul2 ℚ κ.b.ι) (q₁ + 3) 3 κ.b.quarterMin.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := quarterMin.1; ⟨a, a0, by omega, a2⟩,
    quarterMin.2.1, quarterMin.2.2.1, quarterMin.2.2.2.1, quarterMin.2.2.2.2.1.trans (by push_cast; omega), quarterMin.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have huLePowK : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have hLogLeUPow : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    log_le_pow_log_of_le_two_mul_pow (le_trans (by omega) (Nat.le_mul_of_pos_right _ hDivisorsCardPos)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.translateWitt R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.proj2.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, hLevelSpec a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (hLogLeUPow _ (hMLeNCube.trans ((Nat.pow_le_pow_right hNPos (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (hLogLeUPow _ (hShiftProp.trans (Nat.mul_le_mul_left 2 ((pow_le_pow_mul3 hMLeNCube _).trans (Nat.pow_le_pow_right hNPos (by omega)))))), g1 R r2 hShiftCond,
    κ.num.2.2.2.1, hMLeNCube.trans (Nat.pow_le_pow_right hNPos (by omega)), by omega, Nat.lt_succ_self _, covering_mono2
      (cell_orbit_bound_of_fixed_point _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.saturation5.1 _ (quarterMin.2.2.2.1 x s.mem_roots_map_of_eval_eq_zero.1.pt.1.1) κ.saturation5.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    exists_bounded_algebraic_lift _ _ _ _ s τ q₁ κ hKAux E _ _ R R' r1 hShiftSpec ((up (by omega) (by omega)).trans_lt hundred_le_lam) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' hRhoSpec h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.ratMatrixToReal_mul _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have hTwoLeU : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact pow_le_pow_mul3 (add_le_pow_succ3      hTwoLeU (pow_le_pow_mul3 (add_le_pow_succ3 hTwoLeU (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (abs_le_bound hTwoLeU 5)) rateBound)
      (le_trans (by omega) (pow_one u).ge)) hStepBound
  · rw [hShiftAux]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ hundred_le_lam.le).trans hKappaCond)) (pow_pos κ.b.quarterMin.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (succ_le_mul (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ hRhoSpec fun l m ϱ li => idempotent_bound_holds _ q s τ l m G ρ ρ' ϱ ⟨hRhoSpec, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩

end PureShimura2.PadicLevelBounds.LevelBoundAlgebraic
