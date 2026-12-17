/- Reading edition
Defines bounded block intertwiners between direct sums of forms and proves that bounded
block pieces with compatible idempotents and complex structures glue into such an
intertwiner with power growth.
-/

import P.PureShimura.S.SymplecticBasisFromCyclicBlocks
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SymplecticModel
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def SegmentOutputs (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, Db W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem outputMatrix (u : IsUnit ψ.det) (u' : IsUnit χ.det) (hPowDiv2 : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (hDominatedA : Db W A) (hDominatedB : Db W B) (hDominatedC : Db W C) (hDominatedD : Db W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (hScaledBound : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (hTraceDLe : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    SegmentOutputs (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, hb0, hb1, hb2⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro hDominatedA (And.intro hDominatedB (And.intro hDominatedC hDominatedD))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((hb2 i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast hPowDiv2
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem trace_mul_eq_of_projections {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem BoundedSplitting.selectByKeyOrder {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : BoundedSplitting W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.hKMulYEq, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.hLeftInv7]; simp

theorem segmentOutputs_of_ad_stable_pair [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (hLayout : HasCyclicBasis (R C)) (hG : isChartPlace G) (b : IsIntertwining G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (hPowDiv2 : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : BoundedSplitting W χ 1 σ σ') (m' : BoundedSplitting W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (hSmallLeT : B * B ≤ T) (T1 : 1 ≤ T) (hTLe23 : T ≤ W) (hDLeW : d ≤ W)
    (overflow_le_bucket_capacity : Fintype.card n' ≤ W) (h : isChartPlace Q) (sj : IsIntertwining (R ψ) j (-j)) (x : IsAdStable ψ a Q j B e) (x' : IsAdStable ψ a Q j B e')
    (ln : ∀ π, IsAdStable ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), BoundedSplitting W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : SegmentOutputs ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, hAck, -, hDecomp, -, hAux, -⟩ := prob h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 hSmallLeT
  obtain ⟨π', s', q0, hBounded, hFormula, hEval, hTensor, -, hDefinable, -, hDiscr⟩ := prob h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 hSmallLeT
  have w : (2 : ℚ) ≤ W := by exact_mod_cast hPowDiv2
  have hWLePow : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have hCubeLePow : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hSqLePow : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans hCubeLePow
  have hSumLePow : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have hDegree := (x'.d.mul x.d).mono (hSmallLeT.trans hTLe23)
  have d0 : ∀ {a b : Type}, Db (W ^ 5) (0 : Matrix a b ℚ) := (denomBounded_one_iff_integral.2 fun _ _ => zero_mem _).mono (by omega)
  have hConj : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have hTraceLe : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (trace_mul_projections_le h (x.selfAdjoint_cast h k sj) (x'.selfAdjoint_cast h k sj) (cast_mul4.symm.trans (congrArg R x.i)) (cast_mul4.symm.trans (congrArg R x'.i))).1
    rw [← cast_mul4, trace_ratReal] at this
    rw [hConj, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have hIdem : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have hCommR : R (e' * e) * j = j * R (e' * e) := by rw [cast_mul4]; exact (Commute.mul_right x'.transpose_conj_eq x.transpose_conj_eq).symm
  have dg : ∀ A A' : Matrix n n ℚ, Db (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      SegmentOutputs ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 hA4 hA5 => outputMatrix u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (one_dominated.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [hA4]) hA5 (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (overflow_le_bucket_capacity.trans hWLePow))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (hDegree.mono hWLePow) (by rw [hDecomp, exists_lift_embedding z, sub_zero]) hIdem hCommR (hTraceLe.trans (Nat.cast_le.2 hWLePow))
  obtain ⟨K, Y, t, y, hOneLeY, y2, hY3, hY4⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', hTrace, hGram, hRatio, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, BoundedSplitting W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.selectByKeyOrder.1]
  have f1 := (f y p1).trans y.selectByKeyOrder.1
  have f2 := (f y hAck).trans (Matrix.zero_mul _)
  have hKerEq := (f y' hBounded).trans y'.selectByKeyOrder.1
  have hMulZero := (f y' hEval).trans (Matrix.zero_mul _)
  have hYMulE : Y * e = Y := by rw [← y.selectByKeyOrder.2, Matrix.mul_assoc, p2]
  have hPiMulZero : π' * (e' * e) = 0 := by rw [← mul_assoc, hFormula, hTensor]
  have hYMulZero : Y' * (e' * e) = 0 := by rw [← y'.selectByKeyOrder.2, Matrix.mul_assoc, hPiMulZero, Matrix.mul_zero]
  have hProjEq : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, hPiMulZero, sub_zero, one_mul, hDecomp]
  have hKZero : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.selectByKeyOrder.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have hAevalComm : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    aeval_mul_eq_mul_aeval (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (hLayout.eq_zero_of_trace_pow_mul_eq_zero hG b (y2.sub_left hGram) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, BoundedSplitting W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.hKMulYEq, cast_mul4, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using hAevalComm c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cast_mul_eq_one y.hLeftInv7, Matrix.one_mul]
      have c := trace_mul_eq_of_projections (z := R a ^ i * j) (cast_mul4.symm.trans (congrArg R hDecomp)) (cast_mul4.symm.trans (congrArg R hDefinable))
        (cast_mul4.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, hAck, sub_zero])))
        (cast_mul4.symm.trans (congrArg R (by rw [sub_mul, hPiMulZero, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (cast_mul4.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans cast_mul4)) i).mul_left hCommR.symm)
      have := ty i
      simp only [cast_mul4, ratReal_sub, cast_pow2, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.transpose_conj_eq, ← x'.transpose_conj_eq, g y hOneLeY hY3, g y' hTrace hRatio] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((hDegree.add (y'.hDomK.mul y.hDomY)).mono hCubeLePow) ?_ ?_ ?_ (.trans ?_ hSumLePow)
    · rw [add_mul, mul_add, mul_add, hProjEq, ← Matrix.mul_assoc _ K', hKZero, Matrix.mul_assoc K, hYMulZero, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.hLeftInv7]
      simp [y.hKMulYEq]
    · rw [mul_add, add_mul, hIdem, ← Matrix.mul_assoc, hKerEq, Matrix.mul_assoc, hYMulE]
    · rw [ratReal_add, add_mul, mul_add, hCommR, cast_mul4 (A := K'), Matrix.mul_assoc, hY4, ← Matrix.mul_assoc, ← hRatio, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, hKerEq, hMulZero, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.trace_transfer_le y'
    rw [hConj] at hTraceLe ⊢
    simpa [c] using add_le_add hTraceLe this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (cast_mul4.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (cast_mul4.symm.trans ((congrArg R b).trans cast_zero6)) i l)) i
  obtain rfl := cancel_left_of_leftInverse (cast_mul_eq_one y.hLeftInv7) (hY3.symm.trans ((g f1 f2 ty).trans (hAevalComm hOneLeY _)))
  obtain rfl := cancel_left_of_leftInverse (cast_mul_eq_one y'.hLeftInv7) (hRatio.symm.trans ((g hKerEq hMulZero ty').trans (hAevalComm hTrace _)))
  have hSumLe : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine outputMatrix u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (hDegree.mono hWLePow) ((y'.hDomK.mul m.hDomY).mono hSqLePow)
    ((m'.hDomK.mul y.hDomY).mono hSqLePow) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨hIdem, by rw [← Matrix.mul_assoc, hKerEq], by rw [Matrix.mul_assoc, hYMulE]⟩ ⟨hCommR, ?_, ?_, by simp⟩
    (hTraceLe.trans (Nat.cast_le.2 hWLePow)) ((m.trace_transfer_le y').trans hSumLe) ((y.trace_transfer_le m').trans hSumLe) (by simp)
  · rw [hProjEq, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.hLeftInv7]; simp [y.hKMulYEq]
  · rw [← Matrix.mul_assoc, hKZero]; simp
  · rw [Matrix.mul_assoc, hYMulZero]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.hLeftInv7]; simp [m.hKMulYEq]
  · simp only [hU, cast_mul4, ← Matrix.mul_assoc, hRatio, Matrix.mul_assoc _ (R σ') (R σ), cast_mul_eq_one m.hLeftInv7, Matrix.mul_one]
  · simp only [hU', cast_mul4, Matrix.mul_assoc, hY4, ← Matrix.mul_assoc (R τ') (R τ), cast_mul_eq_one m'.hLeftInv7, Matrix.one_mul]
end PureShimura2.ModularFunctionBounds.SymplecticModel
