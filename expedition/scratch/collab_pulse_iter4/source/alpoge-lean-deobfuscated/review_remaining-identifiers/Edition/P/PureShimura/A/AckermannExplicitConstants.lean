/- Reading edition
Gives explicit Ackermann function bounds for iterated growth constants, polynomial
evaluation, cut-out exponents of subspaces, and entries of adjoint and Killing matrices in
terms of a size parameter.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces
import P.AdditionalResults.E.ExplicitTracePairingExponentBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.HeightBoundedSubspaces
open Matrix PureShimura2.L PureShimura2.Datum2
open ThetaMatrixArithmetic (queryKey)
open PureShimuraBounds2 (A ScaleAtLeast65536)
variable {n R c : ℕ}

theorem e_one_le_ack_bound (x : ℕ) : GrowthBounds.E 1 x ≤ A 1 x := by
  have t : ∀ k, GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  exact (t x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 x).le)
theorem size_bound_mono_ack (b : ScaleAtLeast65536 R) : ScaleAtLeast65536 (A 1 R) := le_trans b (lt_ack_right 6 R).le
theorem iterate_le_ack_nine (b : ScaleAtLeast65536 R) : (PureShimuraBounds2.K.ackScale 0 (size_bound_mono_ack b)).affineLineGrading 99 ≤ A 9 R := by
  have t : ∀ x j, (ack 4)^[j] x ≤ ack 5 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 5 x).le
    | succ j ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 4 ih
  have u : ∀ x, ScaleAtLeast65536 x → ack 5 (x + 99) ≤ ack 6 (ack 6 x) := fun x h => ack_le_ack (by omega)
    (le_trans (by rw [ack_two]; unfold ScaleAtLeast65536 at h; omega) (ack_le_ack (by omega : 2 ≤ 6) (le_refl x)))
  exact ((t _ 99).trans (u _ (size_bound_mono_ack b))).trans
    (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) (by omega : 3 ≤ 9) R)
theorem poly_eval_le_pow (p : Polynomial ℕ) (x : ℕ) : p.eval x + 1 ≤ (x + 2) ^ p.eval 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, pow_add]
    exact le_trans (by nlinarith [Nat.zero_le (p.eval x * q.eval x)]) (Nat.mul_le_mul hp hq)
  | monomial k a =>
    have h : 1 + x ^ k ≤ (x + 2) ^ 2 ^ k := by
      have := Nat.pow_le_pow_left (Nat.le_add_right x 2) k
      have := Nat.pow_pos (n := k) (by omega : 0 < x + 2)
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := k)))
      rw [pow_succ, mul_add]
      omega
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, pow_mul', add_comm]
    exact le_trans (by exact_mod_cast one_add_mul_le_pow (a := ((x ^ k : ℕ) : ℤ)) (by omega) a) (Nat.pow_le_pow_left h a)
def stripRegion (n c : ℕ) : Prop := ∀ (W : RationalSubspace n) X, CutOutInWeight2 W X → SpannedByBounded W ((X + 2) ^ c)
theorem exists_cut_out_exponent_bound (g : ScaleAtLeast65536 R) (l : n ≤ R) : ∃ c ≤ A 1 R, stripRegion n c := by
  obtain ⟨c, lc, H⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc.trans (e_one_le_ack_bound R), fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (matrixCentralizer s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaMatrixArithmetic.traceOrthogonal _ from fun _ => ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (queryKey z) (matrixCentralizer s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem stripRegion.cut2 (H : stripRegion n c) (V : RationalSubspace n) (X : ℕ) (h : SpannedByBounded V X) : CutOutInWeight2 V ((X + 2) ^ c) := by
  have m : ∀ w, w ∈ ⨅ x ∈ V, ofReal_dotProduct x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (indicator2 (W := ofReal_dotProduct w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (matrixCentralizer a ∈ ⨅ x ∈ V, ofReal_dotProduct x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (indicator2 (W := ofReal_dotProduct x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : Datum2} (s : PureShimuraBounds2.Small2 D.L R)
include s
theorem ad_entry_bound (a : Vec2 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * R) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact rowSchedule b fun l => s.2 l i j
theorem killing_matrix_entry_bound (i j) : |killingMatrix2 D.L ℤ i j| ≤ (D.n * (D.n * (R * R) * 1) : ℕ) := by
  have := rowSchedule (f := fun k => ∑ l, D.L.c i k l * D.L.c j l k) (g := fun _ => 1) (b := 1) (fun k => rowSchedule (s.2 i k) fun l => s.2 j l k) fun _ => le_rfl
  simp only [mul_one] at this ⊢
  exact this

end PureShimura2.LinearGroup.HeightBoundedSubspaces
