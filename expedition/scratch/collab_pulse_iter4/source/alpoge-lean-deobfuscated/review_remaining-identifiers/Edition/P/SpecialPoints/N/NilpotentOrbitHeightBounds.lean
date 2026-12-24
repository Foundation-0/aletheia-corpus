/- Reading edition
Develops polynomial-in-X entry bounds for integer and real matrices and vectors, then
propagates diagonal growth bounds step by step along a nilpotent orbit flow using weight
decompositions and exponential rescaling.
-/

import P.SpecialPoints.E.EffectiveZilberPinkFormulations
import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.PureShimura.K.KillingFormDomainInstance
import P.PureShimura.M.MatrixExponentialProperties

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.NilpotentOrbitEstimates
open PureShimura2 PureShimura2.Datum2 PureShimura2.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem tower_add2 (j k x : ℕ) : slotDegree (j + k) x = slotDegree j (slotDegree k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, slotDegree, ih, slotDegree]
theorem tower_mono7 (k : ℕ) {a b : ℕ} (l : a ≤ b) : slotDegree k a ≤ slotDegree k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem exponent_le_slotDegree (k x : ℕ) : x ≤ slotDegree k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem hPowFiveLeEight (b : ScaleAtLeast65536 X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold ScaleAtLeast65536 at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem selectByKeyOrder (b : ScaleAtLeast65536 X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem two_pow_mono (b : ScaleAtLeast65536 X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ slotDegree 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (selectByKeyOrder b (by decide)))) (hPowFiveLeEight b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem tower_le_ack_six (h : k ≤ 7 * X) : slotDegree k X ≤ ack 6 X := by
  have t : ∀ k, slotDegree k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, slotDegree, pow_add]
      have h1 : 2 ^ slotDegree k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem le_pow_card_mul_of_preorder_bound {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem scaleChain {b x : Vec2 n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def Control (X k : ℕ) (M : SquareMatrix n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def commonBound (X k : ℕ) (v : Vec2 n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : SquareMatrix n ℝ} {v v' : Vec2 n ℝ}
theorem two_le_cast (b : ScaleAtLeast65536 X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem prob (b : ScaleAtLeast65536 X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast selectByKeyOrder b h
theorem abs_dot_product_le_pow (l : n ≤ X) (h : commonBound X k v) (h' : commonBound X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (scaleChain h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem abs_add_abs_le_pow_succ (b : ScaleAtLeast65536 X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (two_le_cast b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem Control.mul (l : n ≤ X) (h : Control X k M) (h' : Control X k' M') : Control X (k + k' + 1) (M * M') := fun i j => abs_dot_product_le_pow l (h i) fun r => h' r j
theorem Control.matrix_action (l : n ≤ X) (h : Control X k M) (h' : commonBound X k' v) : commonBound X (k + k' + 1) (M *ᵥ v) := fun i => abs_dot_product_le_pow l (h i) h'
theorem Control.translateWitt (h : Control X k M) : Control X k Mᵀ := fun i j => h j i
theorem Control.add (b : ScaleAtLeast65536 X) (h : Control X k M) (h' : Control X k M') : Control X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (abs_add_abs_le_pow_succ b (h i j) (h' i j))
theorem Control.up {Y : ℕ} (h : Control X k M) (l : (X : ℝ) ^ k ≤ Y) : Control Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem common_bound_of_norm_le (h : ‖v‖ ≤ X) : commonBound X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem Control.inv2 {P : SquareMatrix n ℤ} (b : ScaleAtLeast65536 X) (l : n ≤ X) (d : P.det ≠ 0) (h : Control X k (Siegel2.intMatrixToReal2 P)) : Control X (n + k * n) (Siegel2.intMatrixToReal2 P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(Siegel2.intMatrixToReal2 P).det| := by
    rw [show (Siegel2.intMatrixToReal2 P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (Siegel2.intMatrixToReal2 P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := prob b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem degreeBlock (h : Q.PosSemidef) (u v : Vec2 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem abs_entry_le_of_diag_le (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := degreeBlock h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem sq_coord_le_inv_diag_mul_quad (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := degreeBlock h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def StrictlyRaisesWeights (M : SquareMatrix n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def weightDiagonal (m : Fin a) : SquareMatrix n ℝ := diagonal fun i => l i m
variable {l}
theorem StrictlyRaisesWeights.add (h : StrictlyRaisesWeights l M) (h' : StrictlyRaisesWeights l M') : StrictlyRaisesWeights l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem StrictlyRaisesWeights.sub2 (h : StrictlyRaisesWeights l M) (h' : StrictlyRaisesWeights l M') : StrictlyRaisesWeights l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem StrictlyRaisesWeights.mul (h : StrictlyRaisesWeights l M) (h' : StrictlyRaisesWeights l M') : StrictlyRaisesWeights l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem StrictlyRaisesWeights.prob (h : StrictlyRaisesWeights l M) (h' : StrictlyRaisesWeights l M') (m m') : StrictlyRaisesWeights l ((weightDiagonal l m + M) * (weightDiagonal l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = weightDiagonal l m * M' + M * weightDiagonal l m' + M * M' by rw [← diagonal_mul_diagonal, weightDiagonal, weightDiagonal]; noncomm_ring]
  exact StrictlyRaisesWeights.add (fun r j e => by simp [weightDiagonal, h r j e, h' r j e]) (h.mul h')
theorem StrictlyRaisesWeights.translateWitt (h : StrictlyRaisesWeights l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem abs_le_abs_int_mul {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem common_bound_of_weight_equations (b : ScaleAtLeast65536 X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, StrictlyRaisesWeights l B ∧ Control X 1 B ∧ (weightDiagonal l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : commonBound X (2 * n + k) v := fun i => by
  have k1_2 : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (prob b (by decide))
  refine (le_pow_card_mul_of_preorder_bound l (x := fun i => |v i|) k1_2 (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 k1_2)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, weightDiagonal, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (abs_le_abs_int_mul e).trans ?_
  rw [this, abs_neg]
  refine (scaleChain (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem agreeOff (b : ScaleAtLeast65536 X) (x : n ≤ X) {χ : Vec2 n ℝ} (c0 : ∀ i, 0 < χ i) (hAnalytic2 : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, StrictlyRaisesWeights l B ∧ Control X 1 B ∧ (weightDiagonal l m + B)ᵀ * Q = Q * (weightDiagonal l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have k1_2 : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (prob b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((le_pow_card_mul_of_preorder_bound (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) k1_2 (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 k1_2)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, weightDiagonal, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := scaleChain (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (hAnalytic2 _ _ w.le) (le_trans (by positivity) c))) m0
  have hLift := scaleChain (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (abs_le_abs_int_mul (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add hLift u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact two_le_cast b
end

variable {D : Datum2} {x y w w' : Vec2 D.n ℝ}
theorem domainActionMatrix {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem small_mono33 {Y : ℕ} (s : Small2 D.L X) (u : X ≤ Y) : Small2 D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem matrix_bound_ad (s : Small2 D.L X) (h : commonBound X k w) : Control X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact abs_dot_product_le_pow s.1 h (v' := fun r => D.L.c r i j) fun r => domainActionMatrix (s.2 r i j)
theorem killingMatrix_entry_bound (s : Small2 D.L X) : Control X 4 (killingMatrix2 D.L ℝ) := fun i j => by
  have c : ∀ i, Control X 1 (Siegel2.intMatrixToReal2 (D.L.c i)) := fun i j r => domainActionMatrix (s.2 i j r)
  simpa [killingMatrix2, trace, Siegel2.intMatrixToReal2, dotProduct, mul_apply] using
    abs_dot_product_le_pow s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → Vec2 D.n ℝ) (p p' : SquareMatrix D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : Vec2 D.n ℝ := ∑ j, r j • N j
def ImaginaryOrbitRelation (r : Fin a → ℝ) (x y : Vec2 D.n ℝ) : Prop := D.IsAdjointDomainShift (I • permutationTags (U N r)) x y
def selectCoordinateBlock (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev LaurentPoly (h : Vec2 D.n ℝ) (c : ℤ) (w : Vec2 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := pᵀ * D.twistedKillingForm y * p
def conjugatedAd (w : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := p' * ad D.L ℝ w * p
def expWeightedAd : SquareMatrix D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def Upper (y : Vec2 D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure ExpansionTermIndex : Prop where
  b : ScaleAtLeast65536 X
  sl : Small2 D.L X
  e : p * p' = 1
  hWeight14 : ∀ m i, LaurentPoly (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, LaurentPoly (h k) 2 (N j)
  sz : Control X 1 p ∧ Control X 1 p' ∧ Control X 1 (killingMatrix2 D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, ImaginaryOrbitRelation N r x y) ∧ ∀ y, ImaginaryOrbitRelation N r x y → ∀ r' y', ImaginaryOrbitRelation N r' y y' ↔ ImaginaryOrbitRelation N (r' + r) x y'
  hsCompat : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, Control Y 5 (D.twistedKillingForm x) → ∀ t, 0 ≤ t → ∀ y, ImaginaryOrbitRelation N (t • selectCoordinateBlock k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ slotDegree 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, LaurentPoly (h k) 1 w₁ ∧ LaurentPoly (h k) 2 w₂ ∧ ∀ u y, LaurentPoly (h k) 2 u → D.IsAdjointDomainShift (I • permutationTags u) x y → weightAt D.L y (h k + w₁ + w₂)
def IsPartiallyNormalizedOrbitPoint (k : ℕ) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ Upper X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, StrictlyRaisesWeights l (conjugatedAd p p' w) ∧ Control X 1 (conjugatedAd p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', ImaginaryOrbitRelation N r y y' → weightAt D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem norm_charpoly_root_le (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → LaurentPoly (h m) (b m) w) : expWeightedAd h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (PureShimura2.N.MatrixExponential.exp_properties.1 _ _).1 _ _ (by
    rw [ad_sum, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, ad_zero]
    · rw [ad_smul, smul_mulVec, e m c, smul_smul])
theorem dot_product_q_mul_vec (c : Vec2 D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.twistedKillingForm y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem q_pos_semidef (hy : y ∈ D.X) : (q p y).PosSemidef := (mem_periods_of_mem_domain hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem killingForm_eq_neg_trace (w : Vec2 D.n ℝ) : w ⬝ᵥ D.twistedKillingForm y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (twistMatrix D.L y *ᵥ w)).trace := by
  rw [← killing_eq_trace_ad_mul, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem linear_combination_smul (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem e2_imaginary_zero_eq_one : D.e2 (I • permutationTags (U N 0)) = 1 := by
  rw [show I • permutationTags (U N 0) = 0 from funext fun i => by simp [U, permutationTags]]; simp [e2, ad_zero]
theorem special_sets_and_minimal_closure (hx : x ∈ D.X) : ImaginaryOrbitRelation N 0 x x := ⟨hx, by simp [e2_imaginary_zero_eq_one]⟩
namespace ExpansionTermIndex
variable (s : ExpansionTermIndex X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : ExpansionTermIndex Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := small_mono33 s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, hsCompat := fun Z z => s.hsCompat Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem transpose_mul_transpose_eq_one : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem conjugated_ad_mul : conjugatedAd p p' w * conjugatedAd p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [conjugatedAd, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem trace_ad_mul_eq_trace_conj : (ad D.L ℝ w * ad D.L ℝ w').trace = (conjugatedAd p p' w * conjugatedAd p p' w').trace := by
  rw [s.conjugated_ad_mul, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem conjugated_ad_mul_vec : conjugatedAd p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [conjugatedAd, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem conjugated_ad_add_eq_diagonal_add (m) : conjugatedAd p p' (h m + w) = weightDiagonal l m + conjugatedAd p p' w := by
  have : ad D.L ℝ (h m) * p = p * weightDiagonal l m := Matrix.ext fun r i => (congrFun (s.hWeight14 m i) r).trans (by simp [weightDiagonal, mul_comm])
  rw [conjugatedAd, ad_add, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem conjugated_ad_eq_weight_diagonal (m) : conjugatedAd p p' (h m) = weightDiagonal l m := by simpa [conjugatedAd, ad_zero] using s.conjugated_ad_add_eq_diagonal_add (w := 0) m
theorem wt {m i} {c : ℤ} (e : LaurentPoly (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.conjugated_ad_mul_vec (w := h m) (w' := w)) i
  rw [s.conjugated_ad_eq_weight_diagonal, weightDiagonal, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem strictly_raises_weights_of_pos_eigenvalue {m} {c : ℤ} (e : LaurentPoly (h m) c w) (c0 : 0 < c) : StrictlyRaisesWeights l (conjugatedAd p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [conjugatedAd, this, ad_sum, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [ad_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((ad_bracket_eigen_add (s.hWeight14 m i) (s.hWeight14 m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : weightAt D.L y w) : (conjugatedAd p p' w)ᵀ * q p y = q p y * conjugatedAd p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * ad D.L ℝ w := weightAt.sym (mem_periods_of_mem_domain hy) e
  simp only [conjugatedAd, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.transpose_mul_transpose_eq_one, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.twistedKillingForm y), this, Matrix.mul_assoc]
theorem stabilizer_proj_eq_of_cond_indep (hy : y ∈ D.X) {m m'} (e : weightAt D.L y (h m + w)) (e' : weightAt D.L y (h m' + w')) (u : StrictlyRaisesWeights l (conjugatedAd p p' w)) (u' : StrictlyRaisesWeights l (conjugatedAd p p' w')) :
    (weightDiagonal l m + conjugatedAd p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.conjugated_ad_add_eq_diagonal_add, s.conjugated_ad_mul_vec, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((mem_periods_of_mem_domain hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : StrictlyRaisesWeights l (conjugatedAd p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [conjugatedAd, ad_bracket_eq_commutator, mul_sub, sub_mul, ← s.conjugated_ad_mul, ← s.conjugated_ad_mul, s.conjugated_ad_add_eq_diagonal_add, s.conjugated_ad_add_eq_diagonal_add]
    simpa [mul_comm] using (u.prob u' m m').sub2 (u'.prob u m' m)
  refine (killingForm_eq_neg_trace (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(isAut_involution (mem_periods_of_mem_domain hy).1).monoElt, e, e', ad_neg, neg_mulVec, mulVec_neg, neg_neg, s.trace_ad_mul_eq_trace_conj, (v.mul v).translateWitt, neg_zero]
theorem wiring_construction (u : commonBound X k w) : Control X (k + 6) (conjugatedAd p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (matrix_bound_ad s.sl u)).mul s.sl.1 s.sz.1 i j).trans (prob s.b (by omega))
theorem paired_bounds_of_height_and_growth {m} (e : weightAt D.L y (h m + w)) (u : StrictlyRaisesWeights l (conjugatedAd p p' w)) : (h m + w) ⬝ᵥ D.twistedKillingForm y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : commonBound X 7 fun i => l i m := fun i => by simpa [s.conjugated_ad_eq_weight_diagonal, weightDiagonal] using s.wiring_construction (common_bound_of_norm_le (s.sz.2.2.2 m)) i i
  rw [killingForm_eq_neg_trace, e, ad_neg, mul_neg, trace_neg, neg_neg, s.trace_ad_mul_eq_trace_conj, s.conjugated_ad_add_eq_diagonal_add, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.prob u m m).translateWitt), trace_diagonal]
  exact (le_abs_self _).trans (abs_dot_product_le_pow s.sl.1 v v)
theorem matrix_action (ℓ) (y : Vec2 D.n ℝ) : q p y = diagonal (E l ℓ) * q p (expWeightedAd h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : harm D.L (expWeightedAd h ℓ) := exp_ad_intertwines_ad _
  have i : expWeightedAd h ℓ * _ = 1 := exp_mul_exp_neg _
  have e : expWeightedAd h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (norm_charpoly_root_le (l i) fun m _ => s.hWeight14 m i) r).trans (by simp [E, mul_comm])
  have m : D.twistedKillingForm y = (expWeightedAd h ℓ)ᵀ * D.twistedKillingForm (expWeightedAd h ℓ *ᵥ y) * expWeightedAd h ℓ := by
    show -(_ * twistMatrix D.L y) = _ * -(_ * twistMatrix D.L _) * _
    rw [g.twistMatrix i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.killingMatrix2 i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem hDiagEntry2 (ℓ) (y : Vec2 D.n ℝ) (i) : q p y i i = q p (expWeightedAd h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.matrix_action ℓ y, mul_diagonal, diagonal_mul]; ring
theorem point2 (hy : y ∈ D.X) (u : Upper X p l ℓ y) : Control X 5 (D.twistedKillingForm (expWeightedAd h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (expWeightedAd h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.hDiagEntry2 ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.translateWitt.mul s.sl.1 (fun i j => abs_entry_le_of_diag_le (q_pos_semidef (exp_ad_mem_hermitianDomain _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.transpose_mul_transpose_eq_one, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : Upper X p l ℓ y) (c : Vec2 D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : expWeightedAd h ℓ *ᵥ y ∈ D.X := exp_ad_mem_hermitianDomain _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.point2 hy u)).mul n κ).mul n s.sz.2.1.translateWitt) i i
  have d : IsUnit (killingMatrix2 D.L ℝ).det := (killing_det_ne_zero D.mem).isUnit
  have := sq_coord_le_inv_diag_mul_quad (v := diagonal (E l ℓ) *ᵥ c) (q_pos_semidef (p := p) z) (M := p' * ((killingMatrix2 D.L ℝ)⁻¹ * D.twistedKillingForm (expWeightedAd h ℓ *ᵥ y) * (killingMatrix2 D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * twistMatrix D.L _) * _ * (_ * (_ * -(_ * twistMatrix D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (twistMatrix _ _), involution_mul_self (mem_periods_of_mem_domain z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.transpose_mul_transpose_eq_one]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.matrix_action ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((q_pos_semidef z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem laurent_upper {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : LaurentPoly (h m) 2 (U N r) := by
  rw [LaurentPoly, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem exists_upper_of_nonneg_orbit_step (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : Upper X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : ImaginaryOrbitRelation N (t • selectCoordinateBlock k) x y) : ∃ c ≤ 0, Upper (slotDegree 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.IsAdjointDomainShift (I • permutationTags (expWeightedAd h ℓ *ᵥ _)) (expWeightedAd h ℓ *ᵥ x) (expWeightedAd h ℓ *ᵥ y) := PureShimura2.N.NilpotentOrbitDegeneration.sigma_equivariant _ _ _ _ tr
  rw [linear_combination_smul, mulVec_smul, norm_charpoly_root_le (h := h) (w := U N (selectCoordinateBlock k)) (fun _ => 2) fun m c => s.laurent_upper fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← linear_combination_smul] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.hsCompat X le_rfl k _ (exp_ad_mem_hermitianDomain _ hx) (s.point2 hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.hDiagEntry2 ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem exists_weight_witness_at_step (k : Fin a) (v : IsPartiallyNormalizedOrbitPoint X N h p p' l (k + 1) x) : ∃ w, StrictlyRaisesWeights l (conjugatedAd p p' w) ∧ Control (slotDegree 2 X) 1 (conjugatedAd p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', ImaginaryOrbitRelation N r x y' → weightAt D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have strictly_raises_weights_of_pos_eigenvalue : StrictlyRaisesWeights l (conjugatedAd p p' (w₁ + w₂)) := by
    rw [conjugatedAd, ad_add, mul_add, add_mul]; exact (s.strictly_raises_weights_of_pos_eigenvalue a1 one_pos).add (s.strictly_raises_weights_of_pos_eigenvalue a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at strictly_raises_weights_of_pos_eigenvalue H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : ImaginaryOrbitRelation N r x y') =>
    H _ y' (s.laurent_upper c) t
  have P0 := P 0 (fun _ _ => rfl) x (special_sets_and_minimal_closure hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.matrix_action n (common_bound_of_weight_equations (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.stabilizer_proj_eq_of_cond_indep hx (c 0 (fun _ _ => rfl) x (special_sets_and_minimal_closure hx)) P0 a strictly_raises_weights_of_pos_eigenvalue⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, dot_product_q_mul_vec, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.paired_bounds_of_height_and_growth P0 strictly_raises_weights_of_pos_eigenvalue) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, strictly_raises_weights_of_pos_eigenvalue, (s.wiring_construction (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (two_pow_mono s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (abs_add_abs_le_pow_succ s.b (B i) ((common_bound_of_norm_le (s.sz.2.2.2 k) i).trans (prob s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem intStep (k : Fin a) (v : IsPartiallyNormalizedOrbitPoint X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : ImaginaryOrbitRelation N (t • selectCoordinateBlock k) x y) : IsPartiallyNormalizedOrbitPoint (slotDegree 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, StrictlyRaisesWeights l (conjugatedAd p p' w) ∧ Control (slotDegree 6 X) 1 (conjugatedAd p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.exists_weight_witness_at_step k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, tower_add2 4 2]; exact_mod_cast exponent_le_slotDegree 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast exponent_le_slotDegree 6 _))
  obtain ⟨hx, ⟨ℓ, lie_sub_eq_zero, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.exists_upper_of_nonneg_orbit_step k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos lie_sub_eq_zero (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r hRMem y' t' => P (r + t • selectCoordinateBlock k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [hRMem j (by omega), selectCoordinateBlock, show ¬ j ≤ k by omega]
theorem fin (v : IsPartiallyNormalizedOrbitPoint X N h p p' l 0 y) {Y : ℕ} (c : slotDegree 2 X ≤ Y) : ∃ χ, Siegel2.LaurentPoly (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, lie_sub_eq_zero, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (two_pow_mono s.b e).trans (Nat.cast_le.2 c)
  have hYPos : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (NilpotentOrbitEstimates.two_le_cast s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (q_pos_semidef hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ hYPos]
  · refine (agreeOff s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (lie_sub_eq_zero m))) 2) (fun m => ?_) (fun i j e => abs_entry_le_of_diag_le (q_pos_semidef hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.conjugated_ad_add_eq_diagonal_add m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (special_sets_and_minimal_closure hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((q_pos_semidef hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : Control X 1 (q p x)) {T : ℕ → ℝ} (hAnalytic2 : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, ImaginaryOrbitRelation N (fun i => T (max i k)) x y → IsPartiallyNormalizedOrbitPoint (slotDegree (6 * j) X) N h p p' l k y := by
  have hTNonneg : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (hAnalytic2 (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((domain_automorphism_properties3 D).2.2 x hx).2.2.2 _ x (e2_imaginary_zero_eq_one (N := N) ▸ ⟨by simp, by simp⟩) (special_sets_and_minimal_closure hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, slotDegree] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => hTNonneg _
    rw [mul_add, add_comm, tower_add2]
    refine (s.up (exponent_le_slotDegree _ X)).intStep ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (hAnalytic2 k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [selectCoordinateBlock, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [selectCoordinateBlock, Fin.le_def, c, c.le]
end ExpansionTermIndex


end PureShimuraBounds2.HeightSizeComparisons.NilpotentOrbitEstimates
