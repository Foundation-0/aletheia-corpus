/- Reading edition
Studies a Gram matrix of traces of powers of a cyclic matrix c, its odd power parts and
polynomial evaluations, proving adjointness, commutation, vanishing and integer
approximation bounds for complex structures.
-/

import P.PureShimura.A.AdjointPairsUnderPositiveForms
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SymplecticModel
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def traceGramMatrix (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def CoordPolynomial (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem oddPow_isAdjointPair_neg (a : IsIntertwining G c (-c)) (k : ℕ) : IsIntertwining G (CoordPolynomial c k) (-CoordPolynomial c k) := by
  unfold CoordPolynomial
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [IsIntertwining]]
theorem commute_oddPow (e : Commute u c) (k : ℕ) : Commute u (CoordPolynomial c k) := by
  unfold CoordPolynomial
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def HasCyclicBasis (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem commute_ev (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem ev_isAdjointPair (a : IsIntertwining G c (-c)) (x : Fin d → ℝ) : IsIntertwining G (ev c x) (ev (-c) x) := IsIntertwining.sum2 fun k => (a.pow k).smul _
omit [NeZero d] in
theorem gramForm_eq_trace (x y : Fin d → ℝ) : x ⬝ᵥ traceGramMatrix c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, traceGramMatrix, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : HasCyclicBasis c)
include y
theorem HasCyclicBasis.ev_mulVec_single (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem HasCyclicBasis.eq_zero_of_trace_commute (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (commute_ev (Commute.refl c) _).symm, y.ev_mulVec_single]
variable (h : isChartPlace G) (a : IsIntertwining G c (-c))
include h a
theorem HasCyclicBasis.traceGramMatrix : isChartPlace (traceGramMatrix c) ∧ IsIntertwining (traceGramMatrix c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.eq_zero_of_trace_commute ((Commute.refl c).mul_left (commute_ev (Commute.refl c) x).symm), ← mulVec_mulVec, y.ev_mulVec_single]
  refine ⟨⟨Matrix.ext fun k l => h.trace_adjoint_eq (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.ev_mulVec_single x, h.eq_zero_of_trace_nonpos (ev_isAdjointPair a x) ((gramForm_eq_trace x x).symm.trans_le k), zero_mulVec]
  · rw [partitionEntropy (_ * _), partitionEntropy (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, gramForm_eq_trace, gramForm_eq_trace, e, h.adjoint_unique2 (ev_isAdjointPair a _) ((e _).symm ▸ a.mul (ev_isAdjointPair a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem HasCyclicBasis.eq_zero_of_trace_pow_mul_eq_zero (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.eq_zero_of_trace_nonpos (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := ev_isAdjointPair a (D *ᵥ Pi.single 0 1); rwa [← y.eq_zero_of_trace_commute e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem HasCyclicBasis.exists_nonzero_control_one_of_inv_ht (e : Commute u c) (s : u * u = -1) : IsIntertwining G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • CoordPolynomial c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.eq_zero_of_trace_commute e⟩
  have o := h.exists_nonzero_control_one_of_inv_ht (ev_isAdjointPair a x) (commute_ev e.neg_right x).symm s
  refine ⟨o ▸ ev_isAdjointPair a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold CoordPolynomial
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem bounded_pow9 (k : Fin d) : PolynomialAction G (c ^ k.1) (T ^ d) :=
  (((h.weightedProductSum a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem oddPow_growth_bound (k : Fin d) : PolynomialAction G (CoordPolynomial c k) (T ^ d) := by
  unfold CoordPolynomial
  split_ifs
  exacts [bounded_pow9 h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.q_nonneg x)]
theorem HasCyclicBasis.partitionEntropy {E s : ℝ} (o : PolynomialAction G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := bounded_pow9 h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← SymplecticModel.partitionEntropy, ← SymplecticModel.partitionEntropy] at this
    exact this.trans (by gcongr)
  nlinarith [h.partitionEntropy o i j, this i, this j]
theorem HasCyclicBasis.exists_integer_posDef_combination (hMulLe17 : 2 ≤ T) (hDimLe13 : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    isChartPlace (-(SymplecticModel.traceGramMatrix c * (∑ k, (z k : ℝ) • CoordPolynomial c k) * u)) ∧ ∀ i j, |(SymplecticModel.traceGramMatrix c * ∑ k, (z k : ℝ) • CoordPolynomial c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.traceGramMatrix h a
  obtain ⟨o, x, hx⟩ := y.exists_nonzero_control_one_of_inv_ht h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := oddPow_growth_bound h a T1 t
  have g := fun {M s} o s0 => y.partitionEntropy (M := M) (s := s) h a T1 t o s0 ((by simp [SymplecticModel.traceGramMatrix] : _ = (d : ℝ)).trans_le (hDimLe13.trans l))
  generalize T ^ d = E at l b g
  generalize SymplecticModel.traceGramMatrix c = G at *
  have E2 := hMulLe17.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • CoordPolynomial c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • CoordPolynomial c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have hFractWeightedSumLe : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (hDimLe13.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (IsIntertwining.sum2 fun k : Fin d => (oddPow_isAdjointPair_neg a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (commute_oddPow e k).smul_right _).eq]
    simp
  · have := hFractWeightedSumLe (fun k => v ⬝ᵥ (G * (CoordPolynomial c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.abs_bilinear_le_add_quadratic _ _).trans (by linarith [(b k).mul (isChartPlace.first_joint_of_inputs o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := hFractWeightedSumLe (fun k => (G * CoordPolynomial c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (isChartPlace.first_joint_of_inputs o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end PureShimura2.ModularFunctionBounds.SymplecticModel
