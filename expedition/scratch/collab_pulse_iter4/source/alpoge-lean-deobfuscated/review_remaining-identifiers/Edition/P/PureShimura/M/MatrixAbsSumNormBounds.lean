/- Reading edition
Defines the entrywise absolute sum of a real matrix, proves submultiplicativity and the
bound ‖Av‖² ≤ (Σ|Aᵢⱼ|)²‖v‖², and constructs plane norms adapted to a positive definite
form.
-/

import P.PureShimura.A.ArithmeticGroupRigidityInputs
import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Finset
variable {n : ℕ}

def absEntrySum (A : SquareMatrix n ℝ) : ℝ := ∑ i, ∑ j, |A i j|
theorem absEntrySum_mul_le (A B : SquareMatrix n ℝ) : absEntrySum (A * B) ≤ absEntrySum A * absEntrySum B := by
  rw [absEntrySum, absEntrySum, sum_mul]
  refine sum_le_sum fun i _ => (sum_le_sum fun j _ => abs_sum_le_sum_abs (fun k => A i k * B k j) univ).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  simp only [abs_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => ∑ j, |B k j|) (fun _ _ => by positivity) (mem_univ k)) (abs_nonneg _)
theorem sq_le_dotProduct_self (v : Vec2 n ℝ) (i : Fin n) : v i ^ 2 ≤ v ⬝ᵥ v :=
  (sq (v i)).trans_le (single_le_sum (f := fun k => v k * v k) (fun _ _ => mul_self_nonneg _) (mem_univ i))
theorem mulVec_dot_le_coeffAbsSum_sq (A : SquareMatrix n ℝ) (v : Vec2 n ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ absEntrySum A ^ 2 * (v ⬝ᵥ v) := by
  have p : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity) p)
  rw [sum_mul]
  refine sum_le_sum fun i _ => (sq ((A *ᵥ v) i)).ge.trans ((sum_mul_sq_le_sq_mul_sq univ (A i) v).trans (mul_le_mul ?_ (by simp [sq, dotProduct]) (by positivity)
    (by positivity)))
  simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |A i j|) fun _ _ => abs_nonneg _
theorem absEntrySum_le_of_entry_bound {A : SquareMatrix n ℝ} {η : ℝ} (h : ∀ i j, |A i j| ≤ η) : absEntrySum A ≤ n ^ 2 * η :=
  (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq (by simp; ring)
def PolynomialAction (Q : SquareMatrix n ℝ) (R : ℝ) (A : SquareMatrix n ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ R ^ 2 * (v ⬝ᵥ Q *ᵥ v)
structure IsPlaneNorm (Q : SquareMatrix n ℝ) (N : SquareMatrix n ℝ → ℝ) : Prop where
  height_bound_of_offdiag : Continuous N
  z : N 0 = 0
  nn : ∀ A, 0 ≤ N A
  sub : ∀ A B, N (A - B) ≤ N A + N B
  mul : ∀ A B, N (A * B) ≤ N A * N B
  op : ∀ A, PolynomialAction Q (N A) A
  cell : ∀ M R : ℕ, 0 < M → ∃ (s : Finset (Fin n → Fin n → ℤ)) (f : SquareMatrix n ℝ → _), s.card = ((2 * (M * R) + 1) ^ n) ^ n ∧
    (∀ A, PolynomialAction Q R A → f A ∈ s ∧ N A ≤ n ^ 2 * R) ∧ ∀ A B, f A = f B → N (A - B) ≤ n ^ 2 * (M : ℝ)⁻¹
theorem exists_planeNorm_of_posDef {Q : SquareMatrix n ℝ} (h : Q.PosDef) : ∃ N, IsPlaneNorm Q N := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : SquareMatrix n ℝ, P' * P = 1 ∧ ∀ v, v ⬝ᵥ Q *ᵥ v = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    obtain ⟨P, P', -, e, rfl, -⟩ := L.exists_simultaneous_diagonalization4 h (T := 1) (by simp)
    exact ⟨P', P, e, fun v => by rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]⟩
  refine ⟨fun A => absEntrySum (P * A * P'), by unfold absEntrySum; fun_prop, by simp [absEntrySum], fun A => by unfold absEntrySum; positivity, fun A B => ?_, fun A B => ?_,
    fun A v => ?_, fun M R M0 => ⟨Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc (-(M * R : ℕ)) (M * R : ℕ),
      fun A i j => ⌊M * (P * A * P') i j⌋, ?_, fun A a => ?_, fun A B e => absEntrySum_le_of_entry_bound fun p q => ?_⟩⟩
  · simp only [absEntrySum, mul_sub, sub_mul, Matrix.sub_apply, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sub _ _
  · exact (congrArg absEntrySum (by simp only [mul_assoc, ← mul_assoc P' P, i, one_mul])).trans_le (absEntrySum_mul_le (P * A * P') (P * B * P'))
  · have := mulVec_dot_le_coeffAbsSum_sq (P * A * P') (P *ᵥ v)
    rwa [mulVec_mulVec, mul_assoc, i, mul_one, ← mulVec_mulVec, ← e, ← e] at this
  · simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2; omega
  · have b : ∀ p q, |(P * A * P') p q| ≤ R := fun p q => abs_le_of_sq_le_sq (by
      have := a (P' *ᵥ Pi.single q 1)
      rw [e, e, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 i] at this
      have := (sq_le_dotProduct_self _ p).trans this
      rw [mulVec_single_one, one_mulVec, single_dotProduct, Pi.single_eq_same, mul_one, mul_one] at this
      exact this) (Nat.cast_nonneg R)
    refine ⟨Fintype.mem_piFinset.2 fun p => Fintype.mem_piFinset.2 fun q => ?_, absEntrySum_le_of_entry_bound b⟩
    have := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul (Nat.abs_cast M).le (b p q) (abs_nonneg _) (Nat.cast_nonneg M)))
    exact mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), Int.floor_le_iff.2 (by push_cast; linarith [this.2])⟩
  · have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun₂ e p q)).le
    rw [← mul_sub, abs_mul, Nat.abs_cast, ← le_div_iff₀' (by positivity), one_div] at this
    simpa only [mul_sub, sub_mul, Matrix.sub_apply] using this
theorem IsPlaneNorm.controlled_approx_of_same_point {Q N} (h : IsPlaneNorm (n := n) Q N) {w x : SquareMatrix n ℝ} {δ : ℝ} (d : δ ≤ 1 / 2) (a : N (x - 1) < δ) (b : N (w * x - 1) < δ) :
    N (w - 1) ≤ 4 * δ := by
  have e := h.sub (w * x - 1 - (x - 1)) ((w - 1) * (x - 1))
  rw [show w * x - 1 - (x - 1) - (w - 1) * (x - 1) = w - 1 by noncomm_ring] at e
  nlinarith [h.sub (w * x - 1) (x - 1), h.mul (w - 1) (x - 1), h.nn (w - 1)]

end PureShimura2.SubdataAndModularForms.M
