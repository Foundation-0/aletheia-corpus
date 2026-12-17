/- Reading edition
Proves facts about symplectic matrices modulo integers, invariance of centralizer
conditions under powers, and iterates of field automorphisms on algebraic numbers close in
a valuation.
-/

import P.Siegel.A.AlgebraicityAndIntegralityOfThetaValues

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace Siegel2.ValuationGaloisDescent

theorem exists_pow_eq_one_mod_prime {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have hPowZero := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at hPowZero
  exact ⟨m, hm, hPowZero⟩

def depth4 (K : ℕ) (h : MatrixFamily g ℤ) : Prop := CongruentMod K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def PreservesNearInteger (K : ℕ) (v : TensorMatrix g ℤ) (h : MatrixFamily g ℤ) : Prop :=
  ∀ A B, CongruentMod K (h * A) (B * h) → CongruentMod K (h * map_mem2 v A) (map_mem2 v B * h)

theorem gather_invertible {K : ℕ} {h : MatrixFamily g ℤ} (s : depth4 K h) : ∃ h', gatherAt K h' * gatherAt K h = 1 ∧ gatherAt K h * gatherAt K h' = 1 := by
  have : gatherAt K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * gatherAt K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem symplectic_pow {K : ℕ} {h : MatrixFamily g ℤ} (s : depth4 K h) (n : ℕ) : depth4 K (h ^ n) := by
  induction n with
  | zero => simpa [depth4] using matrix_congr_refl K _
  | succ n ih =>
    have := matrix_congr_trans (congrMod_mul (congrMod_mul (matrix_congr_refl K hᵀ) ih) (matrix_congr_refl K h)) s
    rw [depth4, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem centralizer_congr {K : ℕ} {v : TensorMatrix g ℤ} {h h' : MatrixFamily g ℤ} (c : CongruentMod K h h') (m : PreservesNearInteger K v h) : PreservesNearInteger K v h' := by
  simp only [PreservesNearInteger, CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul, map_mul] at *
  rwa [← c]
theorem centralizer_pow {K : ℕ} {v : TensorMatrix g ℤ} {h : MatrixFamily g ℤ} (s : depth4 K h) (m : PreservesNearInteger K v h) (n : ℕ) : PreservesNearInteger K v (h ^ n) := by
  obtain ⟨h', one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := gather_invertible s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact congr_tensor_map v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (gatherAt K h'), one_le_I_two, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, alpha_add_three_le_two_pow_I_two, mul_one]
theorem mapList_add (v : TensorMatrix g ℤ) (A B : MatrixFamily g ℤ) (e : ℤ) : map_mem2 v (A + e • B) = map_mem2 v A + e • map_mem2 v B := by
  ext i j
  simp only [map_mem2, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem map_commutator_eq (x A : MatrixFamily g ℤ) : map_mem2 (adTensor x) A = x * A - A * x := by
  have k : ∀ a b : MatrixFamily g ℤ, map_mem2 (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [map_mem2, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hKXOne := k x 1
  have hKOneX := k 1 x
  rw [transpose_one, mul_one] at hKXOne
  rw [one_mul] at hKOneX
  rw [← hKXOne, ← hKOneX]
  ext i j
  simp only [map_mem2, adTensor, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem ratio_scalar_descends {l : ℕ} (relativeMass : 0 < l) {P Q X Y : MatrixFamily g ℤ} (c : CongruentMod (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : placeDividesInt l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem level_lift_condition {l : ℕ} (relativeMass : 0 < l) {v : TensorMatrix g ℤ} {N : MatrixFamily g ℤ} (s : depth4 (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : PreservesNearInteger (2 * l * l) v (1 + (2 * l : ℤ) • N)) : eventuallyDivisible l v N := by
  refine ⟨ratio_scalar_descends relativeMass s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, dvd_sub_of_tensor_map_congr fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [act_mul6, act_mul6, map_commutator_eq, map_commutator_eq]
    refine ratio_scalar_descends relativeMass this (Y := -(map_mem2 v (N * A - A * N) * N)) ?_
    rw [mapList_add]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem iterate_algebraic_close {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem iterate_eigen_pow {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem pairModel_property {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {l : ℕ} (lp : l.Prime)
    (hValUnit2 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (CayleyParametrization : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (D_one_pos : 0 < D) (hWitness : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd D_one_pos.ne' l lp.ne_one
  have hPowPos : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hPowPos
  have hRNeZero : r ≠ 0 := by rintro rfl; exact t0 (zero_pow hPowPos.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ hRNeZero).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have hMuPow : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have hMuNe : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at hMuPow
  have hValOne : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, hValUnit2, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [hRNeZero]), ← pow_left_inj₀ zero_le' zero_le' hPowPos.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, hWitness, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have one_le_I_two := (iterate_algebraic_close h ((CayleyParametrization.pow s).mul ((ta.of_pow hPowPos).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU one_le_I_two
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, iterate_eigen_pow (aut_fixes_root_of_unity_of_unit h hValOne hMuPow) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at one_le_I_two
  have alpha_add_three_le_two_pow_I_two := root_of_unity_eq_one_of_valuation_sub_lt O.valuation hValOne (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, hMuPow, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) one_le_I_two
  rw [div_eq_one_iff_eq (by simp [hMuNe])] at alpha_add_three_le_two_pow_I_two
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) hMuPow ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ hMuNe, div_eq_one_iff_eq (zpow_ne_zero _ hMuNe), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← alpha_add_three_le_two_pow_I_two]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end Siegel2.FrobeniusInputs
