/- Reading edition
Studies integral units in GLₙ(ℚ_ℓ) and shows that conjugation by boundedly distorting
matrices preserves near-identity integrality, transfers norm bounds, and recovers integer
matrices from integrality at every prime.
-/

import P.PureShimura.P.PadicProjectionsAndRootFields
import P.PureShimura.A.ArithmeticOrbitFixedSpaceCovers

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.IsCheapDecodable
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Finset
open Transfer4 (queryKey Lower2 logT)
open E (toPadicSquareMatrix)
open GeometricPointStabilizers (EntriesBounded2 hHeightAux4 indexMap2 toFamily2)
open PadicLevelBounds (pairConsistencyIndicator FiniteGrowthAlgebra padicGL shiftedCoordEval std_properties)
open PadicLevelBounds.Ab (FinitenessEstimates)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one norm_add_le_of_le4 norm_sub_le_of_le_of_le unitBallSubring integralAuto_iff)
open PrimePowerGaloisDescent (norm_intMatrix_le_one norm_le_of_prime_pow_dvd norm_and_inv_le_one mul_inv_and_inv_mul_of_isUnit)
section
variable {n l : ℕ} [Fact l.Prime] {u x : padicGL n l} {α β : FiniteGrowthAlgebra n} {q M : ℕ}
variable (n l) in
def rangeSubfield2 : Subgroup (padicGL n l) := (unitBallSubring n l).toSubmonoid.units
theorem levelStepCount : x ∈ rangeSubfield2 n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def IsBoundedConjugator (u : padicGL n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem mem_of_norm_sub_one_lt_one (h : ‖x.1 - 1‖ < 1) : x ∈ rangeSubfield2 n l := let ⟨_, a, b, c⟩ := exists_inverse_norm_le_one h; levelStepCount.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem norm_conj_le_of_scaled (h : IsBoundedConjugator u) {X : SquareMatrix n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem conj_mem_variation (h : IsBoundedConjugator u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ rangeSubfield2 n l := mem_of_norm_sub_one_lt_one (by
  have := (norm_conj_le_of_scaled h ((e.trans (norm_le_of_prime_pow_dvd d)).trans_eq (pow_succ _ _))).trans_lt trace_duality_and_real_span
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem ackermann_bound_add_one_le_of_lt {y : padicGL n l} (h : x ∈ rangeSubfield2 n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (norm_mul_le_of_norm_le_one (levelStepCount.1 h).2 _).trans e
theorem norm_left_le_of_mul {y : padicGL n l} (h : x ∈ rangeSubfield2 n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (hProd5 (levelStepCount.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem norm_pair_quad_smul (c : ℕ) (X : SquareMatrix n ℚ) : ‖(toPadicSquareMatrix ((c : ℚ) • X) : SquareMatrix n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(toPadicSquareMatrix X : SquareMatrix n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (ratMatrixCastHom ℚ_[l]) _ _)
theorem pair_quad_conj (α : FiniteGrowthAlgebra n) (X : SquareMatrix n ℚ) : toPadicSquareMatrix (α⁻¹.1 * X * α.1) = (shiftedCoordEval l α)⁻¹.1 * toPadicSquareMatrix X * (shiftedCoordEval l α).1 :=
  (map_mul (ratMatrixCastHom ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (shiftedCoordEval l α).1) (map_mul (ratMatrixCastHom ℚ_[l]) α⁻¹.1 X))
theorem hPolar {A : SquareMatrix n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • queryKey A) (d : ¬ l ∣ q) : ‖(shiftedCoordEval l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := norm_pair_quad_smul (l := l) q (α.1 - 1)
  rw [e, norm_pair_quad_smul, PrimePowerGaloisDescent.norm_natCast_eq_one_of_not_dvd4 d, one_mul] at this
  rw [show (shiftedCoordEval l α).1 - 1 = toPadicSquareMatrix (α.1 - 1) from ((map_sub (ratMatrixCastHom ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_intMatrix_le_one A)
theorem gl_conj_mem_variation (h : Lower2 q α.1) (d : ¬ l ∣ q) : shiftedCoordEval l α ∈ rangeSubfield2 n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := norm_intMatrix_le_one (l := l) A
  have b' := norm_intMatrix_le_one (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, norm_pair_quad_smul, PrimePowerGaloisDescent.norm_natCast_eq_one_of_not_dvd4 d, one_mul] at a' b'
  exact levelStepCount.2 ⟨a', b'⟩
theorem lower_mul2 (h : Lower2 q α.1) (h' : Lower2 M β.1) : Lower2 (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : SquareMatrix n ℤ, queryKey (A * B) = queryKey A * queryKey B := map_mul (domainActionMatrix ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem exists_int_of_padic_norm_le {X : SquareMatrix n ℚ} (h : ∀ l : pairConsistencyIndicator, ‖(toPadicSquareMatrix X : SquareMatrix n ℚ_[l])‖ ≤ 1) : ∃ A, queryKey A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (PadicLevelBounds.AdelicCongruence.coprime_den_of_norm_le_one ((matrix_norm_le_iff zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem projectiveCoords_unique {p : ℕ} {w : ℕ → IntGL n} {W W' : SquareMatrix n ℚ_[l]} (h : HasBoundedProjectiveCoords p w W) (h' : HasBoundedProjectiveCoords p w W') (pp : p.Prime) (hStep16 : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (eventually_norm_pow_mul_lt (l := l) 1 e).exists
    have lv := PrimePowerGaloisDescent.logT_three_mul pp hStep16 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (toPadicSquareMatrix (queryKey (w (3 * l ^ j)).1))]
    exact ((norm_sub_le_of_le_of_le ((hNBoundReal (norm_nonneg _)).1 (h _ lv)) ((hNBoundReal (norm_nonneg _)).1 (h' _ lv))).trans (norm_le_of_prime_pow_dvd (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem wittAdditionPullback {l : pairConsistencyIndicator} {T : Finset pairConsistencyIndicator} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (FiniteGrowthAlgebra n)) (u : ∀ l : pairConsistencyIndicator, padicGL n l) (T : Finset pairConsistencyIndicator)
theorem exists_pow_eval_lower_bound (h : ∀ l ∈ T, IsBoundedConjugator (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * shiftedCoordEval l α ∈ rangeSubfield2 n l ∧
      ∀ l' : pairConsistencyIndicator, l' ≠ l → shiftedCoordEval l' α ∈ rangeSubfield2 n l' ∧ ‖(shiftedCoordEval l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * shiftedCoordEval l g ∈ rangeSubfield2 n l) ∧ (l ∉ T → shiftedCoordEval l g ∈ rangeSubfield2 n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (wittAdditionPullback m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (conj_mem_variation (h a b).1 (dvd_prod_of_mem (fun a : pairConsistencyIndicator => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem exists_element_with_prescribed_unboundedness (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * shiftedCoordEval l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * shiftedCoordEval a s * u a ∈ rangeSubfield2 n a) (J : Finset pairConsistencyIndicator) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * shiftedCoordEval l t * u l ∈ rangeSubfield2 n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * shiftedCoordEval l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, hSpec⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * shiftedCoordEval a (s * t) * u a = (u a)⁻¹ * shiftedCoordEval a s * u a * ((u a)⁻¹ * shiftedCoordEval a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (hSpec a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (norm_left_le_of_mul ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (ackermann_bound_add_one_le_of_lt (hSpec a b fun e => m (e ▸ c)) k)
end PureShimura2.EffectiveLieBound.IsCheapDecodable
